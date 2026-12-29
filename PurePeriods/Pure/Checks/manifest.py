from pathlib import Path
from hashlib import sha256
base=Path(__file__).resolve().parent.parent
seen=set()
for line in (base/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines():
    sha,name=line.split('  ',1)
    path=(base/name).resolve(strict=True)
    if not path.is_relative_to(base) or path in seen or not path.is_file():raise ValueError(name)
    if sha256(path.read_bytes()).hexdigest()!=sha:raise ValueError('changed: '+name)
    seen.add(path)
if not seen:raise ValueError('empty manifest')
print('PASS',len(seen),'files')
