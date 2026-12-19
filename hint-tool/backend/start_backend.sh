#!/bin/bash
# Start the local hint backend (uses the original app's native CSP solver via CSPCore/libcsugar).
cd "$(dirname "$0")" || exit 1
dotnet build HintServer.csproj -c Release -v q --nologo || exit 1
output=bin/Release/net8.0
if [ "$(uname -s)" = Darwin ] && { [ ! -x "$output/game-replay" ] || [ GameReplay.swift -nt "$output/game-replay" ]; }; then
  tmp="$(mktemp "$output/game-replay.XXXXXX")" || exit 1
  if xcrun swiftc -O GameReplay.swift -o "$tmp"; then
    mv -f "$tmp" "$output/game-replay" || exit 1
  else
    rm -f "$tmp"
    echo '原生游戏重放组件未构建，提示服务仍可用。' >&2
  fi
fi
exec dotnet "$output/HintServer.dll" "${1:-8765}"
