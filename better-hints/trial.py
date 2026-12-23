#!/usr/bin/env python3
"""Prepare and open a private macOS copy alongside the Steam game."""

from pathlib import Path
import plistlib
import shutil
import struct
import subprocess
import sys
import tempfile

from build import DEFAULT_APP, DEFAULT_OUT, GAME, SUPPORT, build, read_pack, replace, run, write_pack

TITLE = "14MSV 更好的提示试玩"
SAVE_NAME = "14MSV Better Hints Trial Saves"
TRIAL = DEFAULT_OUT / "trial"
TRIAL_APP = TRIAL / f"{TITLE}.app"
BUNDLE_ID = "local.betterhints.trial"


def variant(value):
    if isinstance(value, bool):
        return struct.pack("<II", 1, value)
    raw = value.encode()
    return struct.pack("<II", 4, len(raw)) + raw + b"\0" * (-len(raw) % 4)


def add_settings(data, settings):
    magic, count = struct.unpack_from("<4sI", data)
    if magic != b"ECFG":
        raise ValueError("不支持当前游戏的项目设置格式。")
    cursor, existing = 8, set()
    for _ in range(count):
        length, = struct.unpack_from("<I", data, cursor)
        cursor += 4
        existing.add(bytes(data[cursor:cursor + length]).decode())
        cursor += length
        length, = struct.unpack_from("<I", data, cursor)
        cursor += 4 + length
    if cursor != len(data) or existing.intersection(settings):
        raise ValueError("无法安全设置独立试玩存档目录。")
    out = bytearray(struct.pack("<4sI", magic, count + len(settings)))
    out.extend(data[8:])
    for key, value in settings.items():
        raw = key.encode()
        encoded = variant(value)
        out.extend(struct.pack("<I", len(raw)) + raw + struct.pack("<I", len(encoded)) + encoded)
    return bytes(out)


def copy_saves():
    dest = SUPPORT / SAVE_NAME
    if dest.exists():
        return
    stock = SUPPORT / "Godot/app_userdata/Minesweeper Variants"
    dest.mkdir()
    for name in ("minevar_v2.save", "minevar_state_v2.save", "multisave.save"):
        if (stock / name).is_file():
            shutil.copyfile(stock / name, dest / name)


def prepare():
    stock_executable = DEFAULT_APP / f"Contents/MacOS/{GAME}"
    if not stock_executable.is_file():
        raise ValueError(f"找不到 Steam 游戏：{DEFAULT_APP}")
    TRIAL.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=TRIAL, prefix=".prepare-") as tmp:
        tmp = Path(tmp)
        build(DEFAULT_APP, tmp / "mod")
        bundle = tmp / TRIAL_APP.name
        run("/usr/bin/ditto", DEFAULT_APP, bundle, stderr=subprocess.STDOUT)
        resources = bundle / "Contents/Resources"
        header, files = read_pack(tmp / "mod/game.pck")
        replace(files, "res://project.binary", add_settings(files["res://project.binary"][0], {
            "application/config/use_custom_user_dir": True,
            "application/config/custom_user_dir_name": SAVE_NAME,
        }))
        write_pack(resources / f"{GAME}.pck", header, files)
        for name in ("ProofWorker", "proof.js"):
            shutil.copy2(tmp / "mod" / name, resources / name)
        info = bundle / "Contents/Info.plist"
        props = plistlib.loads(info.read_bytes())
        props.update(CFBundleIdentifier=BUNDLE_ID, CFBundleName=TITLE, CFBundleDisplayName=TITLE)
        props["LSEnvironment"] = {
            **props.get("LSEnvironment", {}),
            "MSV_PROOF_WORKER": str(TRIAL_APP / "Contents/Resources/ProofWorker"),
        }
        info.write_bytes(plistlib.dumps(props))
        run("/usr/bin/codesign", "--force", "--sign", "-", bundle, stderr=subprocess.STDOUT)
        copy_saves()
        if TRIAL_APP.exists():
            # Only replace a copy owned by this launcher.
            previous = plistlib.loads((TRIAL_APP / "Contents/Info.plist").read_bytes())
            if previous.get("CFBundleIdentifier") != BUNDLE_ID or TRIAL_APP.is_symlink():
                raise ValueError(f"已有同名应用，请移开后重试：{TRIAL_APP}")
            backup = tmp / "previous.app"
            TRIAL_APP.rename(backup)
            try:
                bundle.rename(TRIAL_APP)
            except OSError:
                backup.rename(TRIAL_APP)
                raise
        else:
            bundle.rename(TRIAL_APP)


def main():
    try:
        executable = TRIAL_APP / f"Contents/MacOS/{GAME}"
        active = str(executable) in run("/bin/ps", "-axo", "comm=", text=True).splitlines()
        if not active:
            print("正在准备独立试玩副本…", flush=True)
            prepare()
        (TRIAL / "startup.log").touch(exist_ok=True)
        run("/usr/bin/open", "-a", TRIAL_APP,
            "--env", "SteamAppId=", "--env", "SteamGameId=",
            "--env", f"MSV_PROOF_WORKER={TRIAL_APP / 'Contents/Resources/ProofWorker'}",
            "--stdout", TRIAL / "startup.log", "--stderr", TRIAL / "startup.log",
            stderr=subprocess.STDOUT)
        print(f"已打开试玩副本：{TRIAL_APP}")
    except subprocess.CalledProcessError as e:
        sys.exit((e.output or b"").decode(errors="replace").strip() or str(e))
    except (OSError, ValueError, KeyError, struct.error) as e:
        sys.exit(str(e))


if __name__ == "__main__":
    main()
