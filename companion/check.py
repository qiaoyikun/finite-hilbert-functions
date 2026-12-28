"""Check correspondence of the distribution. This is supplementary to Lean kernel replay."""
import ast
import json
import re
import subprocess
import sys
from pathlib import Path

from pypdf import PdfReader

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
ORDER = ROOT/'topics/finite-orders'
sys.path.insert(0, str(ROOT/'checks'))
from hasse import diagram

def read(path):
    return path.read_text(encoding='utf-8')

def git(path, *args):
    return subprocess.check_output(['git','-C',str(path),*args],text=True).strip()

pin = 'efa7e357e6b6e9725ddb5ba72b6b0ec88ba796db'
url = 'https://github.com/qiaoyikun/hilbert-modality-one.git'
pkg = next(p for p in json.loads(read(LEAN/'lake-manifest.json'))['packages']
           if p['name']=='HilbertModality')
assert pkg['rev']==pkg['inputRev']==pin and pkg['url']==url
for s in (pin,url):
    assert s in read(LEAN/'lakefile.toml')
assert pin in read(ROOT/'paper/refs.bib')
upstream=LEAN/'.lake/packages/HilbertModality'
assert git(upstream,'rev-parse','HEAD')==pin
assert not git(upstream,'status','--porcelain','--untracked-files=no')
assert 'FiniteHilbert' not in read(upstream/'HilbertModality/lakefile.toml')
print('Paper, Lake, manifest and installed companion agree at',pin)

# Check actual numbered destinations. Multiple references may share a page.
build=read(ROOT/'companion/build.py')
replay=read(LEAN/'Checks/Replay.lean')
all_theorems=0
tables=read(LEAN/'FiniteHilbert/OrderTables.lean')
for folder,topic,source,n,numbered in [('finite-orders','Orders','main',5,19),
                                        ('geometry','Geometry','geometry',7,13)]:
    out=ROOT/'output'/folder
    entry=out/(topic+'.lean')
    expected={'main.pdf','guide.pdf',entry.name}
    assert {p.name for p in out.iterdir() if not p.name.startswith('.')}==expected
    assert entry.read_bytes()==(LEAN/'FiniteHilbert'/entry.name).read_bytes()
    assert (out/'main.pdf').read_bytes()==(ROOT/'paper'/(source+'.pdf')).read_bytes()
    assert 'import FiniteHilbert.'+topic+'\n' in read(LEAN/'FiniteHilbert.lean')
    text=read(entry)+(tables if topic=='Orders' else '')
    names=set(re.findall(r'^theorem (\w+)',text,re.M))
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',text)
    for name in names:
        assert re.search(r'`FiniteHilbert\.'+topic+r'\.'+name+r'\b',replay),name
    all_theorems+=len(names)
    targets=dict(re.findall(r'\\newlabel\{[^}]+\}\{\{([\d.]+)\}\{(\d+)\}.*?\{theorem\.',
                            read(ROOT/'paper'/(source+'.aux'))))
    assert len(targets)==numbered
    part=build.split("init('"+folder+"'")[1].split('\nfinish()')[0]
    refs=re.findall(r"^foot\(\w+,'([\d. ]+)','([\w ]+)'\)",part,re.M)
    assert {s for ref,_ in refs for s in ref.split()}==set(targets)
    main=PdfReader(out/'main.pdf',strict=True)
    guide=PdfReader(out/'guide.pdf',strict=True)
    assert len(guide.pages)==len(guide.outline)==len(refs)==n
    for i,(page,(nums,labels)) in enumerate(zip(guide.pages,refs)):
        assert guide.get_destination_page_number(guide.outline[i])==i
        # Some viewers disable cross-document links. Page numbers remain visible.
        links=[item.get_object() for item in page['/Annots']]
        remote=[item['/A'] for item in links if '/A' in item]
        assert all(a['/S']=='/GoToR' and a['/F']=='main.pdf' for a in remote)
        assert [a['/D'][0]+1 for a in remote]==[int(targets[x]) for x in nums.split()]
        for num in nums.split():
            dest=main.named_destinations['theorem.'+num]
            assert main.get_destination_page_number(dest)+1==int(targets[num])
        internal=[item['/Dest'][0].idnum for item in links if '/Dest' in item]
        assert internal==[p.indirect_reference.idnum for p in (guide.pages[1:] if not i
                                                               else [guide.pages[0]])]
        page_text=page.extract_text()
        for label in labels.split():
            assert label in names and label in page_text,(topic,i,label)
    print(topic,len(main.pages),'paper pages,',n,'guide pages,',numbered,
          'numbered destinations,',len(names),'required theorems')
print(all_theorems,'new required theorems')

# Compare the actual TikZ labels and directed edges to the outgoing lists in Lean.
graphs={name:dict(ast.literal_eval(rows)) for name,rows in
        re.findall(r'theorem arrows_(\w+) : outgoing \w+ = (\[.*?\]) := rfl',tables,re.S)}
def edges(g):
    return {(s,t) for s,ts in g.items() for t in ts}

def check(name,v,e):
    assert set(v)==set(graphs[name]),name
    assert len(e)==len(set(e)) and set(e)==edges(graphs[name]),(name,set(e)^edges(graphs[name]))

def figure(filename):
    return read(ORDER/filename).split(r'\begin{tikzpicture}')[1].split(r'\end{tikzpicture}')[0]

def loop(t):
    return [[s.split('/') for s in re.sub(r'\s','',a).split(',')]
            for a in re.findall(r'\\foreach [^\n]+? in \{([^}]*)\}',t)]

for name,file in [('pencils','sec03-basic.tex'),('f7long','f7.tex'),
                  ('f9tail','twos-row9.tex'),('f12','sec06-higher.tex')]:
    fig=figure(file)
    vertices,steps=loop(fig)
    if name=='pencils':
        labels={v[0]:'O'+v[0] for v in vertices}
    elif name=='f7long':
        labels={v[0]:v[1].replace('_','') for v in vertices}
    else:
        labels={v[0]:v[1]+v[2] for v in vertices}
    if name=='f7long':
        check('f7short',[s for s in labels.values() if s!="D'"],
              [(labels[a],labels[b]) for a,b in steps])
        steps.extend(re.findall(r'\\draw\[fseven,dashed\] \((\w)\) -- \((\w)\)',fig))
    check(name,labels.values(),[(labels[a],labels[b]) for a,b in steps])

for name,fig in zip(('body','terminal'),figure('sec05-twos.tex').split(r'\begin{scope}')[1:]):
    labels={a:b.replace('^','') for a,b in re.findall(r'\\node \((\w)\) at .*?\{\$([^$]+)\$\}',fig)}
    check(name,labels.values(),[(labels[a],labels[b]) for a,b in loop(fig)[0]])

for name,h in [('f6',[1,2,3,4,1,1]),('f7short',[1,2,3,2,1,1]),
               ('f7long',[1,2,3,2,1,1,1,1]),('f9tail',[1,3,2,1]),('pencils',[1,3,2]),
               ('pencils',[1,3,4]),('f12',[1,3,6,1,1])]+[
               ('f8_'+str(j),[1,2,3]+[3]*j) for j in range(1,4)]:
    g=diagram(h)[1]
    check(name,g,list(edges(g)))
assert not diagram([1,2,3,2,1,1,1])[1]
assert not diagram([1,2,2,2,1,1])[1]
for k in range(3,31):
    g=diagram([1,3]+[2]*(k-1))[1]
    if k%3==2:
        assert not g
        continue
    assert (len(g),len(edges(g)))==(6*k-2,12*k-11)
    for p in range(2,k+1):
        prefix=str(p)+':'
        check('terminal' if p==k else 'body',
              [v[len(prefix):] for v in g if v.startswith(prefix)],
              [(s[len(prefix):],t[len(prefix):]) for s,t in edges(g)
               if s.startswith(prefix) and t.startswith(prefix)])
    last=ast.literal_eval(tables.split('theorem lastJoin')[1].split('=\n')[1].split(':=')[0].strip())
    assert {(s.split(':')[1],t.split(':')[1]) for s,t in edges(g)
            if s.startswith(str(k-1)+':') and t.startswith(str(k)+':')}==set(last)
print('TikZ figures, finite adjacency lists and sampled layer joins agree.')
