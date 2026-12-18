#!/bin/bash
# Start the local hint backend (uses the original app's native CSP solver via CSPCore/libcsugar).
cd "$(dirname "$0")"
if [ ! -f bin/Release/net8.0/HintServer.dll ]; then
  dotnet build HintServer.csproj -c Release -v q --nologo || exit 1
fi
exec dotnet bin/Release/net8.0/HintServer.dll "${1:-8765}"
