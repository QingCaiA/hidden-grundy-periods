"""Opt-in local verification of trusted Lean sources. Never called by the web server."""
from pathlib import Path
import re,hashlib,json,subprocess,os,sys,time,shutil
from .store import require,digest
from .audit_436 import ALLOW,parse as parse436

NAME=re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
BAD=re.compile(r'(?i)\b(?:panic|sorryAx|exception|fatal|unreachable|declaration uses|internal error)\b|(?:error|warning):')
BAN=re.compile(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by|trustCompiler|ofReduceBool|ofReduceNat|run_tac|run_cmd|skipKernelTC|initialize|partial|elab|macro)\b')
DRIVERS={'4.19.0':'Replay419.lean','4.36.0':'Replay436.lean'}

def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def file(m,ext='.lean'):
    require(NAME.fullmatch(m) and m not in ('AtlasAudit','AtlasReplay'),'需完整模块名或声明名')
    return Path(*m.split('.')).with_suffix(ext)

def clean(text):
    depth=0
    for line in text.splitlines():
        parts=[]
        for p in re.split('(/-|-/|--)',line):
            if p=='/-':depth+=1
            elif p=='-/' and depth:depth-=1
            elif not depth and p=='--':break
            elif not depth:parts.append(p)
        yield ''.join(parts)
    require(not depth,'注释未闭合')

def closure(root,entry,external=False):
    order={};visiting=set()
    def visit(m):
        if m in order:return
        require(m not in visiting,'循环导入 '+m)
        visiting.add(m)
        path=(root/file(m)).resolve(strict=True)
        require(path.is_relative_to(root),'源码越出工程根目录')
        data=path.read_bytes()
        deps=[];imports=[]
        for line in clean(data.decode('utf-8-sig')):
            require(not BAN.search(line),'禁用语法或占位证明 '+m+' · '+line.strip()[:100])
            match=re.match(r'^\s*(?:(?:public|meta|private)\s+)*import\s+(.+)$',line)
            if not match:continue
            for dep in match[1].split():
                if dep in ('all','public','private','meta'):continue
                location=root/file(dep)
                if location.is_file():
                    require(dep.split('.')[0] not in ('Init','Std','Lean'),'不能遮蔽标准库')
                    visit(dep);deps.append(dep)
                else:
                    require(dep.split('.')[0] in ('Init','Std') or external,'未提供依赖 '+dep)
                    imports.append(dep)
        visiting.remove(m)
        order[m]=dict(sha=digest(data),deps=deps,external=imports)
    visit(entry)
    return order

