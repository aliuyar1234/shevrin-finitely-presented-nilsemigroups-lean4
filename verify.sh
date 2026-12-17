#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$PWD
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p "$root/verification"
out="$root/verification"
cd "$root/lean"
lean --version > "$out/version.txt"
bin=$(lean --print-prefix)/bin
python3 - <<'PY' > "$out/sources.txt"
from pathlib import Path
import hashlib, re
sources=sorted(p for p in Path('.').rglob('*.lean') if '.lake' not in p.parts)
banned=re.compile(r'sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|@\[extern|lcProof|trustCompiler')
for p in sources:
    b=p.read_bytes()
    if banned.search(b.decode()):
        raise SystemExit(f'Forbidden text in {p}')
    print(hashlib.sha256(b).hexdigest(),p)
assert not re.search(r'^\s*import\s',Path('Interface.lean').read_text(),flags=re.M)
print(len(sources),'files, no forbidden tokens, no imports in Interface.lean')
PY
lake clean
lake build > "$out/build.txt" 2>&1 || { cat "$out/build.txt"; exit 1; }
if grep -Eiq 'warning:|error:' "$out/build.txt"; then cat "$out/build.txt"; exit 1; fi
tail -1 "$out/build.txt"
lake env lean --stdin < "$out/interface-audit.input" > "$out/interface-audit.txt"
if grep -Eiq 'warning:|error:' "$out/interface-audit.txt"; then cat "$out/interface-audit.txt"; exit 1; fi
test "$(grep -c 'no project constants' "$out/interface-audit.txt")" -eq 4
grep 'no project constants' "$out/interface-audit.txt"
printf '%s\n' 'import Proof' '#check squareZero' '#check infiniteSquareZeroSemigroup' \
   '#check unboundedNilIndex' '#check unboundedNilSemigroup' \
   '#print axioms unboundedNilIndex' '#print axioms unboundedNilSemigroup' \
   '#print axioms squareZero' '#print axioms infiniteSquareZeroSemigroup' | lake env lean --stdin > "$out/dependencies.txt"
cat "$out/dependencies.txt"
python3 - <<'PY'
from pathlib import Path
import re
s=Path('../verification/dependencies.txt').read_text()
m=re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]$",s,re.M)
assert {name for name,_ in m} == {'squareZero','infiniteSquareZeroSemigroup','unboundedNilIndex','unboundedNilSemigroup'}
assert all(set(a.split(', ')) == {'propext','Quot.sound','Classical.choice'} for _,a in m)
PY
lake env "$bin/leanexport" Proof -- infiniteSquareZeroSemigroup unboundedNilSemigroup > "$out/square.ndjson"
cd "$out"
"$bin/leanchecker" --from-export square.ndjson > leanchecker-export.txt 2>&1
"$bin/leanchecker-paranoid" --from-export square.ndjson > leanchecker-paranoid-export.txt 2>&1
"$bin/lean4lean" --import square.ndjson > lean4lean-ndjson.txt 2>&1
"$bin/nanoda_bin" nanoda.json < square.ndjson > nanoda.txt 2>&1
"$bin/con-ron" --verified --jobs=3 --progress=1000 square.ndjson > con-ron.txt 2>&1
"$bin/con-leche" --verified --jobs=3 --progress=1000 square.ndjson > con-leche.txt 2>&1
for f in leanchecker-export.txt leanchecker-paranoid-export.txt lean4lean-ndjson.txt nanoda.txt con-ron.txt con-leche.txt; do
    printf '%s  ' "$f"; tail -1 "$f"
done
python3 - <<'PY'
import hashlib,json
from pathlib import Path
p=Path('square.ndjson')
names={0:''}; thms=set(); ax=set()
for line in p.open():
    rec=json.loads(line)
    if 'in' in rec and 'str' in rec:
        m=rec['str']; names[rec['in']]=(names.get(m['pre'],'')+'.'+m['str']).lstrip('.')
    if 'thm' in rec: thms.add(names.get(rec['thm']['name']))
    if 'axiom' in rec: ax.add(names.get(rec['axiom']['name']))
assert {'squareZero','infiniteSquareZeroSemigroup','unboundedNilIndex','unboundedNilSemigroup'} <= thms
assert ax=={'propext','Classical.choice','Quot.sound'},ax
print('Export verified for all four theorems.')
Path('export.sha256').write_text(hashlib.sha256(p.read_bytes()).hexdigest()+'  square.ndjson\n')
PY
