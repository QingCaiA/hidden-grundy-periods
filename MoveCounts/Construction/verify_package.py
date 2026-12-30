"""Offline integrity checks. Run in the extracted archive with Python 3.11+."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
root=Path(__file__).resolve().parent
def verify(ok,msg):
 if not ok:raise ValueError(msg)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 lines=(root/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines()
 checked=set()
 for line in lines:
  h,name=line.split('  ',1)
  f=(root/name).resolve()
  verify(f.is_relative_to(root) and f not in checked and f.is_file(),name)
  verify(digest(f)==h,name)
  checked.add(f)
 n=0
 for md in root.glob('*.md'):
  for text in re.findall(r'\]\(([^)\n]+)\)',md.read_text(encoding='utf8')):
   if text.startswith(('http://','https://')):continue
   fn,_,frag=text.partition('#')
   f=(md.parent/fn).resolve()
   verify(f in checked,text)
   if re.fullmatch(r'L\d+',frag):verify(1<=int(frag[1:])<=len(f.read_text(encoding='utf8').splitlines()),text)
   n+=1
 for name in ['compare','cross']:
  c=subprocess.run([sys.executable,'-B','-X','utf8',str(root/'Checks'/(name+'.py'))],capture_output=True)
  verify(c.returncode==0 and not c.stderr,(name,c.stderr[-500:]))
  verify(json.loads(c.stdout)==json.loads((root/'Evidence'/(name+'.json')).read_bytes()),name)
 print('PASS',len(checked),'files,',n,'links, main and Gate receipts')
if __name__=='__main__':main()
