#!/bin/bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
: "${PASS118_ROOT:?Set PASS118_ROOT to the extracted pinned Pass118 release}"
: "${PARENT_LEAN_PATH:?Set PARENT_LEAN_PATH to the restored parent dependency view}"
cd "$here"
sha256sum -c MANIFEST.sha256
lean --version | rg -F 'version 4.19.0'
ulimit -s 131072
work=$(mktemp -d -t twin119-replay.XXXXXXXX)
mkdir -p "$work/build/TwinBrunSieve/Pass119"
IFS=: read -r -a parents <<< "$PARENT_LEAN_PATH"
python3 prepare_view.py "$work/view" "${parents[@]}" "$PASS118_ROOT/support" "$PASS118_ROOT/proof" "$here/proof"
export LEAN_PATH="$(lean --print-prefix)/lib/lean:$work/view"
if [ "${TWIN119_BUFFERED:-0}" = 1 ]; then
  cc -shared -fPIC -O2 -o "$work/relocate_olean.so" "$here/relocate_olean.c" -ldl
  unset LEAN_BUFFERED_OLEAN_LIST
  export LD_PRELOAD="$work/relocate_olean.so"
fi
for name in BrunSixteenNineRungs119 BrunPureMV119 MasterAudit119; do
  module="TwinBrunSieve/Pass119/$name"
  ln -sfn "$work/build/$module.olean" "$work/view/$module.olean"
  (cd "$here/proof" && lean -j1 -DElab.async=false -s131072 -o "$work/build/$module.olean" "$module.lean")
done
lean -j1 -DElab.async=false -s131072 -c "$work/ModuleReferences.c" "$here/audit/ModuleReferences.lean"
leanc -O2 -o "$work/module_references" "$work/ModuleReferences.c"
python3 "$here/streaming_audit.py" --extractor "$work/module_references" \
  --modules "$here/audit/modules.txt" --roots "$here/audit/roots.txt" \
  --output "$work/audit" --database "$work/audit.sqlite"
python3 "$here/audit_pure_imports.py" "$work/module_references" "$work/audit/module-hashes.json" "$work/pure-imports.json"
if [ "${TWIN119_FULL_AUDIT:-0}" = 1 ]; then
  lean -j1 -DElab.async=false -s131072 --run "$here/audit/CollectAxioms119.lean" "$here/audit/modules.txt" "$here/audit/roots.txt"
fi
printf 'Replay audit: %s\n' "$work/audit"
