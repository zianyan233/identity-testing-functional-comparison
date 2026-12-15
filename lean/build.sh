#!/bin/sh
set -eu
cd "$(dirname "$0")"
lock=/tmp/math-sprint-lean-build.lock
while ! mkdir "$lock" 2>/dev/null; do sleep 2; done
trap 'rmdir "$lock"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
if [ "$#" -gt 0 ] && [ "$1" = --update ]; then
  lake update
fi
{
  lean --version
  printf '$ lake build\n'
  lake build
} > build.log 2>&1 || { sed -E 's@(/Users/|/home/)[^ ]*@<local-path>@g' build.log; exit 1; }
cat build.log
