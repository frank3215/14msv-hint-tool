#!/usr/bin/env python3
"""Build the mod from a local Steam copy of the game (Godot PCK v1)."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SUPPORT = Path.home() / "Library/Application Support"
GAME = "14 Minesweeper Variants"
DEFAULT_APP = SUPPORT / f"Steam/steamapps/common/{GAME}/{GAME}.app"
DEFAULT_OUT = SUPPORT / "14MSV Better Hints"
ASSEMBLIES = "res://.mono/assemblies/Release/"
GAME_DLL = "Minesweeper Variants.dll"
MOD_DLL = "BetterHints.dll"
RUNTIME_DLLS = ("mscorlib.dll", "System.dll", "System.Core.dll", "netstandard.dll",
                "GodotSharp.dll", "MinesweeperAnalyzer.dll", "CSPCore.dll", "Newtonsoft.Json.dll", GAME_DLL)


def run(*args, **kwargs):
    return subprocess.check_output([str(arg) for arg in args], **kwargs)


def read_pack(path):
    data = path.read_bytes()
    if struct.unpack_from("<4sIIII", data)[:4] != (b"GDPC", 1, 3, 4):
        raise ValueError("当前游戏的 Godot PCK 格式不兼容。")
    count, = struct.unpack_from("<I", data, 84)
    cursor = 88
    files = {}
    for _ in range(count):
        length, = struct.unpack_from("<I", data, cursor)
        cursor += 4
        name = data[cursor:cursor + length].rstrip(b"\0").decode()
        cursor += length
        offset, size, md5 = struct.unpack_from("<QQ16s", data, cursor)
        cursor += 32
        content = memoryview(data)[offset:offset + size]
        if not name.startswith("res://") or name in files or len(content) != size:
            raise ValueError(f"PCK 索引无效：{name}")
        files[name] = (content, md5)
    return data[:84], files


def write_pack(path, header, files):
    def align(size):
        return (size + 15) & ~15

    entries = []
    for name, (content, md5) in files.items():
        raw = name.encode()
        raw += b"\0" * (-len(raw) % 4)
        entries.append((raw, content, md5))
    offset = align(88 + sum(36 + len(raw) for raw, _, _ in entries))
    with path.open("wb") as f:
        f.write(header + struct.pack("<I", len(entries)))
        for raw, content, md5 in entries:
            f.write(struct.pack("<I", len(raw)) + raw + struct.pack("<QQ16s", offset, len(content), md5))
            offset = align(offset + len(content))
        for _, content, _ in entries:
            f.write(b"\0" * (-f.tell() % 16))
            f.write(content)


def replace(files, name, content):
    files[name] = (content, hashlib.md5(content).digest())


def build(app, output):
    stock = app / f"Contents/Resources/{GAME}.pck"
    executable = app / f"Contents/MacOS/{GAME}"
    if not stock.is_file() or not executable.is_file():
        raise ValueError(f"找不到游戏，请用 --game 指定 .app：{app}")
    if output == app or output.is_relative_to(app):
        raise ValueError("请将模组安装到游戏包外。")
    header, files = read_pack(stock)
    with tempfile.TemporaryDirectory(prefix="14msv-better-hints-") as scratch:
        work = Path(scratch)
        for name in RUNTIME_DLLS:
            path = ASSEMBLIES + name
            if path not in files:
                raise ValueError(f"缺少游戏运行时：{name}")
            (work / name).write_bytes(files[path][0])
        sdk = run("dotnet", "--list-sdks", text=True).splitlines()
        if not sdk:
            raise ValueError("需要 .NET 8 或更新的 SDK。")
        version, base = sdk[-1].split(" ", 1)
        csc = Path(base.strip("[]")) / version / "Roslyn/bincore/csc.dll"
        run("dotnet", csc, "-nologo", "-target:library", "-noconfig", "-nostdlib+", "-optimize+",
            f"-out:{work / MOD_DLL}", *(f"-r:{work / name}" for name in RUNTIME_DLLS), *sorted(HERE.glob("*.cs")),
            stderr=subprocess.STDOUT)
        # Build under the temporary directory; the repository and Steam stay clean.
        patcher = work / "patcher"
        shutil.copytree(HERE / "patcher", patcher, ignore=shutil.ignore_patterns("bin", "obj"))
        run("dotnet", "build", patcher / "Patcher.csproj", "-c", "Release", "-o", work / "patcher-bin",
            "-v", "quiet", "--nologo", stderr=subprocess.STDOUT)
        patched = work / "patched.dll"
        run("dotnet", work / "patcher-bin/Patcher.dll", work / GAME_DLL, work / MOD_DLL, patched,
            stderr=subprocess.STDOUT)

        replace(files, ASSEMBLIES + GAME_DLL, patched.read_bytes())
        replace(files, ASSEMBLIES + MOD_DLL, (work / MOD_DLL).read_bytes())
        files.pop(ASSEMBLIES + "Minesweeper Variants.pdb", None)
        output.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=output, prefix=".build-") as stage:
            stage = Path(stage)
            write_pack(stage / "game.pck", header, files)
            run("xcrun", "swiftc", "-O", HERE / "proof/ProofWorker.swift", "-o", stage / "ProofWorker",
                stderr=subprocess.STDOUT)
            (stage / "proof.js").write_text(make_proof_script(), encoding="utf-8")
            launcher = (HERE / "Launch.command.in").read_text(encoding="utf-8")
            (stage / "更好的提示.command").write_text(launcher.replace("__GAME_EXECUTABLE__", shell_quote(executable))
                                                     .replace("__STOCK_PACK__", shell_quote(stock))
                                                     .replace("__STOCK_SHA__", hashlib.sha256(stock.read_bytes()).hexdigest()),
                                                     encoding="utf-8")
            (stage / "更好的提示.command").chmod(0o755)
            for name in ("game.pck", "ProofWorker", "proof.js", "更好的提示.command"):
                os.replace(stage / name, output / name)


def shell_quote(path):
    import shlex
    return shlex.quote(str(path))


def make_proof_script():
    web = HERE.parent / "hint-tool"
    scripts = ("engine.js", "minisat_js.js", "theory_conn.js", "outside_rules.js", "proof_shortest.js", "proof_composition.js", "proof_cost.js", "proof_state.js", "count_bounds_core.js",
               "weighted_counts.js", "linear_bounds.js", "mine_rules.js", "liar_counts.js",
               "wall_chain.js", "proof_core.js", "wall_position_cases.js", "wall_group_cover.js", "proof_rules.js", "wall_card_plan.js",
               "proof_operators.js", "proof_cases.js", "proof_certificate.js", "count_bounds.js", "proof_search.js",
               "proof_view.js", "proof_algebra_view.js", "proof_liar_view.js", "proof_render.js", "property_search.js", "prover.js")
    paths = [web / name for name in scripts] + [HERE / "proof/pages.js"]
    return "\n;\n".join(path.read_text(encoding="utf-8") for path in paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--game", type=Path, default=DEFAULT_APP, help="path to the Steam game's .app")
    parser.add_argument("--output", type=Path, default=DEFAULT_OUT, help="installation directory")
    args = parser.parse_args()
    try:
        if sys.platform != "darwin":
            raise ValueError("此启动器目前只支持 macOS。")
        output = args.output.expanduser().resolve()
        build(args.game.expanduser().resolve(), output)
        print(f"已安装：{output / '更好的提示.command'}")
    except subprocess.CalledProcessError as e:
        sys.exit((e.output or b"").decode(errors="replace").strip() or str(e))
    except (OSError, ValueError, KeyError, struct.error) as e:
        sys.exit(str(e))


if __name__ == "__main__":
    main()
