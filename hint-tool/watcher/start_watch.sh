#!/bin/bash
# Start the live game-window watcher (serves latest frame on http://127.0.0.1:8766).
cd "$(dirname "$0")"
if [ ! -x ./findwin ] || [ findwin.swift -nt findwin ]; then
  swiftc -O findwin.swift -o findwin || exit 1
fi
exec node watch_server.js "${1:-8766}"
