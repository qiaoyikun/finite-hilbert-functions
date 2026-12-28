"""Build a self-contained HTML atlas of Hasse diagrams, using Graphviz dot for layout.

Run python3 -B checks/atlas.py paper/atlas.html beside the compiled main.pdf.
Generation requires Graphviz and a built Lean project. The diagrams and all interactions work offline.
"""
import argparse
import json
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path

from hasse import diagram, dimensions


def samples():
    yield (1,), '3', 'The field', 'There is a single class, the ground field ℂ.'
    yield (1, 3, 6, 10), '3', 'Full truncation', 'All layers have maximal dimension.'
    yield (1, 5, 1, 1), '3', 'One quadratic output', 'Labels give the rank on the complement of the power chain.'
    yield (1, 4, 9), '3', 'One missing quadric', 'The rank of the quadratic relation decreases by one at each step.'
    for a, s in [(4, 0), (2, 1), (5, 1), (2, 2), (3, 4), (4, 6), (6, 10)]:
        note = ('The index is the order of g in y² = g(x), capped at e + 1.' if not s else
                'U and V distinguish the two positions of the line killed in top degree.' if s == 1 else
                'Each cover increases r or k by one in the grid 1 ≤ r ≤ a, 1 ≤ k ≤ r + 1.')
        yield (1,) + (2,)*a + (1,)*s, '4.1', f'One quadratic relation · a = {a}, s = {s}', note
    yield (1, 2, 3, 1), '4.2', 'Binary cubic roots', 'Digits give root multiplicities. A cover merges two roots.'
    yield (1, 2, 3, 1, 1), '4.2', 'Affine polynomials', 'The three labels represent polynomials up to affine substitution and scaling.'
    yield (1, 2, 3, 4, 1, 1), '4.2', 'Quadratic polynomials', 'The two incomparable classes correspond to a double root and a drop in degree.'
    for s in (2, 4):
        yield (1, 2, 3, 2) + (1,)*s, '4.3', f'Cubic pencil · s = {s}', (
            'The two nonzero-quartic cases over D coincide at last degree five.' if s == 2 else
            'The extra class D′ separates from D* for every s ≥ 4.')
    for u in (1, 2, 3):
        yield (1, 2, 3) + (3,)*u, '4.4', f'One cubic relation · u = {u}', (
            'S, D and T indicate a squarefree cubic, a double factor and a triple factor.')
    yield (1, 3, 2), '3', 'Pencil of outputs', 'The pencil is the annihilator of the quadratic kernel. Compare F11.'
    yield (1, 3, 2, 1), '5.1', 'Two maximal classes', 'R₂ and S₁ are maximal. The same order holds for every positive number of trailing ones.'
    for k in (3, 4, 6):
        yield (1, 3) + (2,)*(k-1), '5.2', f'Block of twos · k = {k}', (
            'Each label starts with its layer p. Four labels split into two classes in the last layer.')
    yield (1, 3, 4), '3', 'Pencil of relations', 'Duality identifies this order with that for (1, 3, 2).'
    yield (1, 3, 5, 7), '6.1', 'One relation through degree three', 'Indices give the rank and, where needed, the number of distinct residual cubic factors.'
    yield (1, 3, 6, 1, 1), '6.2', 'Pairs of forms', 'The letter records the cubic type. The subscript distinguishes residual quadratic forms.'


def layout(adj, dims):
    """Assign integer node identifiers and keep only inline SVG elements."""
    labels = list(adj)
    index = {v: i for i, v in enumerate(labels)}
    targets = [[index[t] for t in adj[v]] for v in labels]
    graph = ['digraph atlas {',
             'graph [rankdir=TB, bgcolor=transparent, nodesep=.36, ranksep=.39, pad=.10];',
             'node [shape=box, style="rounded,filled", width=1.24, height=.42,'
             ' fixedsize=true, fontsize=13, fontname="Helvetica"];',
             'edge [arrowsize=.69, penwidth=1.1];']
    for i, label in enumerate(labels):
        graph.append(f'{i} [label={json.dumps(label, ensure_ascii=False)}];')
    for i, nodes in enumerate(targets):
        for j in nodes:
            drop = dims[i][0] - dims[j][0]
            assert drop > 0
            note = f' [label="{drop}",fontname="Helvetica",fontsize=11]' if drop > 1 else ''
            graph.append(f'{i} -> {j}{note};')
    graph.append('}')
    xml = subprocess.run(['dot', '-Tsvg'], input='\n'.join(graph), capture_output=True,
                         check=True, text=True, encoding='utf-8').stdout
    svg = ET.fromstring(xml)
    for el in svg.iter():
        el.tag = el.tag.rsplit('}', 1)[-1]
        el.attrib.pop('id', None)
    coords, edges = {}, []
    for g in svg.iter('g'):
        title = g.find('title')
        if g.get('class') == 'node':
            i = int(title.text)
            g.attrib.update({'data-i': str(i), 'tabindex': '0', 'role': 'button',
                             'aria-label': labels[i]})
            caption = g.find('text')
            x, y = float(caption.get('x')), float(caption.get('y'))
            coords[i] = y
            caption.set('x', str(x-15))
            divider = ET.SubElement(g, 'line', {'x1': str(x+11), 'x2': str(x+11),
                                               'y1': str(y-12), 'y2': str(y+3)})
            divider.set('stroke', 'currentColor')
            divider.set('opacity', '.26')
            metric = ET.SubElement(g, 'text', {'text-anchor': 'middle', 'class': 'number',
                                                'x': str(x+27), 'y': str(y)})
            metric.text = str(dims[i][0])
        elif g.get('class') == 'edge':
            i, j = map(int, title.text.split('->'))
            drop = dims[i][0] - dims[j][0]
            g.attrib.update({'data-i': str(i), 'data-j': str(j), 'data-drop': str(drop)})
            tooltip = ET.Element('title')
            tooltip.text = f'{labels[i]} → {labels[j]} · dimension drop {drop}'
            g.insert(0, tooltip)
            edges.append((i, j))
        if title is not None:
            g.remove(title)
    assert len(coords) == len(labels) and all(coords[i] < coords[j] for i, j in edges)
    assert sorted(edges) == sorted((i, j) for i, ns in enumerate(targets) for j in ns)
    return dict(labels=labels, targets=targets, count=len(edges), dims=dims,
                svg=ET.tostring(svg, encoding='unicode'))


def attach_tables(diagrams):
    """Join by the class label, since vertices may occur in a different order."""
    lean = Path(__file__).resolve().parents[1] / 'lean'
    result = subprocess.run(
        ['lake', 'env', 'lean', '--run', 'Checks/Hasse.lean', '--tables-jsonl'],
        cwd=lean, input=''.join(json.dumps(d['h']) + '\n' for d in diagrams),
        stdout=subprocess.PIPE, check=True, text=True, encoding='utf-8')
    lines = result.stdout.splitlines()
    assert len(lines) == len(diagrams)
    for d, line in zip(diagrams, lines):
        data = json.loads(line)
        assert data['kind'] == 'finite'
        rows = data['vertices']
        index = {v['label']: v for v in rows}
        assert len(rows) == len(index) and index.keys() == set(d['labels'])
        rank = sum(d['h'])-1
        assert all(v['rank'] == rank for v in rows)
        for v in rows:
            keys = set()
            for i, j, k, c in v['entries']:
                assert 0 <= i <= j < rank and 0 <= k < rank and c
                assert (i, j, k) not in keys
                keys.add((i, j, k))
        d['rank'] = rank
        d['tables'] = [index[label]['entries'] for label in d['labels']]


def attach_symmetries(diagrams):
    """Check each Lean generator on labels, edges and all dimensions."""
    lean = Path(__file__).resolve().parents[1] / 'lean'
    result = subprocess.run(
        ['lake', 'env', 'lean', '--run', 'Checks/Hasse.lean', '--symmetries-jsonl'],
        cwd=lean, input=''.join(json.dumps(d['h']) + '\n' for d in diagrams),
        stdout=subprocess.PIPE, check=True, text=True, encoding='utf-8')
    lines = result.stdout.splitlines()
    assert len(lines) == len(diagrams)
    for d, line in zip(diagrams, lines):
        data = json.loads(line)
        groups = data['generators']
        assert data['orderAutomorphisms'] == 2**len(groups)
        seen = set()
        d['symmetries'] = []
        for group in groups:
            pairs = [(d['labels'].index(a), d['labels'].index(b)) for a, b in group]
            perm = list(range(len(d['labels'])))
            for a, b in pairs:
                assert a != b and not {a, b} & seen and d['dims'][a] == d['dims'][b]
                seen.update([a, b])
                perm[a], perm[b] = b, a
            assert all(perm[j] in d['targets'][perm[i]]
                       for i, targets in enumerate(d['targets']) for j in targets)
            d['symmetries'].append(pairs)


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Degeneration atlas · Finite Hilbert functions</title>
<style>
:root{--ink:#172f41;--muted:#536c79;--rule:#d4dedc;--above:#0c706a;--below:#80529b;--focus:#9c421c}
*{box-sizing:border-box}
body{margin:0;background:#f4f5f0;color:var(--ink);font:15px/1.5 system-ui,sans-serif}
main{max-width:1280px;margin:auto;padding:26px 4vw}
header,.row{display:flex;align-items:center;justify-content:space-between;gap:10px}
header{border-bottom:1px solid var(--rule);padding-bottom:15px;margin-bottom:20px}
h1,h2,h3,p{margin:0}
h1,h2{font-family:Georgia,serif;font-weight:400;line-height:1.25}
h1{font-size:clamp(26px,3vw,39px)}h2{font-size:clamp(21px,2.2vw,30px);margin:4px 0}
h3{font-size:16px;line-height:1.4}
a{color:var(--above);text-decoration:underline;text-underline-offset:3px;white-space:nowrap}
small,p,footer{font-size:14px;color:var(--muted)}
.eyebrow,label{display:block;letter-spacing:.11em;text-transform:uppercase;font-size:11px;font-weight:700;color:var(--above)}
.eyebrow{margin-bottom:4px}
.grid{display:grid;grid-template-columns:minmax(0,1fr) 322px;grid-template-rows:auto 1fr;gap:16px}
section,aside{border:1px solid var(--rule);background:#fff;border-radius:12px;padding:20px;min-width:0}
section{grid-column:1;grid-row:1/3}
button,select{font:inherit;color:inherit;background:white;border:1px solid #bacbc9;border-radius:6px;padding:6px 10px;cursor:pointer}
button:hover,select:hover{background:#eef6f3}
button:focus-visible,select:focus-visible,a:focus-visible{outline:3px solid #187f96;outline-offset:2px}
select{display:block;width:100%;font-size:14px;padding:9px;margin:9px 0}
aside p{margin-top:8px}
nav{display:flex;gap:6px}nav button{line-height:1.2}
.mini{font-size:13px;color:var(--muted)}
#dial{border-top:1px solid var(--rule);margin-top:15px;padding-top:14px}
#stage{height:clamp(410px,60vh,700px);width:100%;overflow:auto;display:grid;place-items:safe center;margin-top:12px;
 background:radial-gradient(#dde6e8 .7px,transparent .8px) 0 0/15px 15px}
svg{display:block}
.edge{color:#7b929e}
.edge path{stroke:currentColor;fill:none}.edge polygon{fill:currentColor;stroke:currentColor}
.node{cursor:pointer;outline:none;color:var(--ink)}
.node path{fill:#fff;stroke:#749099;stroke-width:1.05}
.node text{fill:currentColor;font-family:Arial,sans-serif;pointer-events:none;font-weight:500}
.node text.number{fill:var(--above);font-size:12px;font-weight:700;font-variant-numeric:tabular-nums}
.node.selected text.number,.node.selected line{color:#fff;fill:#fff}
.edge text{font-family:Arial,sans-serif;fill:var(--focus);font-weight:700;stroke:white;stroke-width:3px;paint-order:stroke}
.edge[data-drop]:not([data-drop="1"]){color:var(--focus)}
.metric{display:flex;align-items:center;flex-wrap:wrap;gap:10px;margin:12px 0 0}
.metric select{font-size:13px;width:auto;max-width:100%;margin:0;padding:4px 8px;color:var(--above)}
#values{margin:12px 0 0;display:grid;grid-template-columns:1fr auto;font-size:14px;gap:3px}
#values[hidden]{display:none}
#values dt{color:var(--muted)}
#values dd{margin:0;font-weight:600;font-variant-numeric:tabular-nums}
.node:hover path,.node:focus-visible path{stroke:var(--focus);stroke-width:2.5}
.above{color:var(--above)}.below{color:var(--below)}
.above path,.below path,.selected path{stroke:currentColor;stroke-width:1.65}
.node.above path{fill:#d9f1e9}.node.below path{fill:#f1e8fa}
.node.selected path{fill:var(--focus);stroke:var(--focus)}.selected text{fill:white}
.dim{opacity:.31}.node.dim:hover,.node.dim:focus-visible{opacity:1}
#detail{align-self:start}
#name{font-family:Georgia,serif;font-size:22px;color:var(--focus)}
.group{margin-top:17px}
.group strong{font-size:14px}
.chips{display:flex;flex-wrap:wrap;gap:5px;margin-top:6px}
.chips button{padding:2px 7px;font-size:13px;border-color:currentColor}
#products{margin-top:14px;background:#0c706a;color:#fff;border-color:#0c706a;font-size:14px;padding:7px 12px}
#products:hover{background:#0a5b56}
dialog{border:1px solid var(--rule);border-radius:14px;padding:0;color:var(--ink);max-width:min(604px,94vw);width:94vw;
 max-height:88vh;box-shadow:0 12px 60px #11334128}
dialog::backdrop{background:rgb(13 36 48 / .42)}
.dialog-top,.dialog-foot{padding:16px 20px}
.dialog-top{border-bottom:1px solid var(--rule)}
.dialog-top p{margin-top:8px;font-size:14px}
.dialog-top h2{font-size:24px;overflow-wrap:anywhere}
.dialog-foot{border-top:1px solid var(--rule);flex-wrap:wrap;font-size:14px}
#rules{padding:16px 20px;display:grid;grid-template-columns:repeat(auto-fill,minmax(225px,1fr));
 gap:6px 20px;max-height:46vh;overflow:auto;font:19px/1.45 Georgia,serif;font-variant-numeric:tabular-nums}
#rules .rule{display:grid;grid-template-columns:3.7em 1.15em auto;align-items:baseline}
#rules .rule span:first-child{color:var(--above)}#rules .rule span:nth-child(2){color:var(--muted)}
#rules p{grid-column:1/-1;font:15px/1.5 system-ui,sans-serif}
@media(max-width:490px),(max-height:530px){dialog .dialog-top,dialog .dialog-foot{padding:12px 16px}
.dialog-top h2{font-size:20px}#rules{max-height:36vh;padding:12px 16px;font-size:18px}}
#actions{margin-top:14px;border-top:1px solid var(--rule);padding-top:11px}
#symmetryTitle{font-size:14px}
#actions p{margin-top:4px}
#switches{display:flex;flex-wrap:wrap;gap:6px}
#switches button{margin-top:8px;padding:4px 10px;font-size:14px}
#switches button[aria-pressed=true]{background:var(--above);border-color:var(--above);color:#fff}
.node[data-moved=true] path{stroke-dasharray:4 2;stroke-width:2}
#reset{font-size:13px}
footer{padding-top:16px;font-size:13px}
@media(max-width:850px){
main{padding:16px}.grid{grid-template-columns:1fr;grid-template-rows:auto;gap:10px}
section{grid-column:1;grid-row:2}section,aside{padding:14px}
header{margin-bottom:12px}#stage{height:54vh}
#dial{margin-top:9px;padding-top:9px}#dial p{margin-top:3px}}
@media(max-width:490px){header{display:block}header a{font-size:13px}.row{flex-wrap:wrap}h2{font-size:20px}}
@media print{body{background:white}header a,nav,button,select,footer,label{display:none}
main{padding:0}.grid{display:block}#stage{height:58vh;overflow:visible}svg{max-width:100%;max-height:100%}}
</style>
</head>
<body>
<main>
<header><div><span class="eyebrow">Finite Hilbert functions</span><h1>Degeneration atlas</h1></div>
<a href="main.pdf#nameddest=table.1" target="_blank" rel="noopener">Classification table ↗</a></header>
<div class="grid">
<aside>
<div class="row"><label for="pick">Hilbert function</label><small id="counter"></small></div>
<select id="pick"></select>
<div class="row"><nav><button id="prev" aria-label="Previous diagram">←</button><button id="next" aria-label="Next diagram">→</button></nav>
<a id="paper" target="_blank" rel="noopener"></a></div>
<div id="dial"><h3 id="title"></h3><p id="note"></p></div>
</aside>
<section>
<div class="row"><div><div id="row" class="eyebrow"></div><h2 id="heading"></h2>
<p id="stats"></p></div>
<nav><button id="out" aria-label="Zoom out">−</button><button id="fit">Fit</button><button id="in" aria-label="Zoom in">+</button></nav></div>
<div class="metric"><label for="metric">Show dimension</label>
<select id="metric"><option>Presentation orbit</option><option>Law orbit</option><option>Derivations</option></select>
<span id="drops" class="mini"></span></div>
<div id="stage" aria-label="Hasse diagram"></div>
<div id="actions" role="group" aria-labelledby="symmetryTitle">
<strong id="symmetryTitle"></strong>
<div id="switches"></div>
<p class="mini" id="symmetryNote"></p></div>
</section>
<aside id="detail">
<div class="row"><h3 id="name" aria-live="polite">Explore a class</h3><button id="reset" hidden>Clear</button></div>
<dl id="values" hidden aria-live="polite">
<dt>Presentation orbit</dt><dd id="presentation"></dd>
<dt>Law orbit</dt><dd id="law"></dd>
<dt>Derivations</dt><dd id="derivations"></dd></dl>
<p id="how">Select a class for its dimensions, multiplication table and all paths through it. Each arrow is an immediate specialization at fixed H.</p>
<p id="explain" class="mini"></p>
<button id="products" hidden aria-haspopup="dialog" aria-controls="table">Multiplication table</button>
<div id="upper" class="group above"></div>
<div id="lower" class="group below"></div>
</aside>
</div>
<footer>The atlas samples every row in Table 1. Infinite series are illustrated at selected sizes.
Section links open the companion file <i>main.pdf</i>.</footer>
<noscript>Enable JavaScript to explore the local diagrams.</noscript>
<dialog id="table" aria-labelledby="tableTitle" aria-describedby="tableIntro">
<div class="dialog-top">
<div class="row"><span class="eyebrow">Radical multiplication</span><button id="closeTable" autofocus>Close</button></div>
<h2 id="tableTitle"></h2>
<p id="tableIntro"></p>
</div>
<div id="rules" tabindex="0" aria-label="Products of basis vectors"></div>
<div class="row dialog-foot"><small>Integer coefficients verified in Lean 4</small><a id="export">Download JSON</a></div>
</dialog>
</main>
<script>
const diagrams = __DATA__;
const $ = id => document.getElementById(id);
let current, up, active, zoom;
const pick=$('pick'), stage=$('stage');
const tuple = h => '('+h.join(', ')+')';
diagrams.forEach((d,i)=>pick.add(new Option(d.row+'  ·  '+tuple(d.h),i)));
function reached(adj,i){
  const seen=new Set([i]);
  for(const v of seen) adj[v].forEach(w=>seen.add(w));
  return seen;
}
function chips(id,text,ids){
  const root=$(id), title=document.createElement('strong'), list=document.createElement('div');
  title.textContent=text+' · '+ids.length;
  list.className='chips';
  ids.forEach(i=>{
    const b=document.createElement('button');
    b.textContent=current.labels[i];
    b.onclick=()=>{select(i);stage.querySelector('.selected').focus()};
    list.append(b);
  });
  root.replaceChildren(title,list);
}
function select(i){
  active=active===i ? null : i;
  const show=active!==null, high=show?reached(up,active):null, low=show?reached(current.targets,active):null;
  stage.querySelectorAll('.node,.edge').forEach(g=>{
    const a=+g.dataset.i, node=g.classList.contains('node'), b=node?a:+g.dataset.j;
    const state=!show?'':node && a===active?'selected':high.has(a)&&high.has(b)?'above':low.has(a)&&low.has(b)?'below':'dim';
    g.setAttribute('class',(node?'node ':'edge ')+state);
    if(node) g.setAttribute('aria-pressed',String(a===active));
  });
  $('name').textContent=show?'Class '+current.labels[active]:'Explore a class';
  $('products').hidden=!show;
  $('reset').hidden=!show;$('how').hidden=show;$('values').hidden=!show;
  if(show) ['presentation','law','derivations'].forEach((key,j)=>$(key).textContent=current.dims[active][j]);
  const ids=current.labels.map((_,i)=>i);
  chips('upper',show?'Degenerate to this class':'Maximal classes',ids.filter(i=>show?i!==active&&high.has(i):!up[i].length));
  chips('lower',show?'Proper specializations':'Closed classes',ids.filter(i=>show?i!==active&&low.has(i):!current.targets[i].length));
}
const table=$('table');
const basis=i=>'e'+String(i).replace(/[0-9]/g,k=>'₀₁₂₃₄₅₆₇₈₉'[+k]);
function showProducts(){
  if(active===null)return;
  const label=current.labels[active], rank=current.rank, entries=current.tables[active];
  $('tableTitle').textContent=label+'  ·  H = '+tuple(current.h);
  $('tableIntro').textContent=rank?
    'Use the basis '+(rank===1?basis(0):basis(0)+' through '+basis(rank-1))+
    ' of the radical. Products commute and unlisted products vanish. Adjoin 1 to obtain the algebra.':
    'The algebra is ℂ. The radical has dimension zero.';
  const sums=new Map();
  entries.forEach(([i,j,k,c])=>{
    const lhs=basis(i)+(i===j?'²':' '+basis(j));
    const sofar=sums.get(lhs)||'';
    const sign=sofar?(c<0?' − ':' + '):(c<0?'−':'');
    sums.set(lhs,sofar+sign+(Math.abs(c)===1?'':Math.abs(c))+basis(k));
  });
  const rules=$('rules');
  rules.replaceChildren();
  sums.forEach((rhs,lhs)=>{
    const line=document.createElement('div');
    line.className='rule';
    for(const word of [lhs,'=',rhs]){
      const span=document.createElement('span');
      span.textContent=word;
      line.append(span);
    }
    rules.append(line);
  });
  if(!sums.size){
    const p=document.createElement('p');
    p.textContent=rank?'All products in the radical are zero.':'There are no radical basis vectors.';
    rules.append(p);
  }
  const [presentation,law,derivations]=current.dims[active];
  const record={hilbert:current.h,label,rank,entries,presentation,law,derivations,
    convention:'Zero-based [i,j,k,c] adds c times e_k to e_i e_j. Commute the factors and set missing coefficients to zero. Adjoin the unit.'};
  $('export').href='data:application/json;charset=utf-8,'+encodeURIComponent(JSON.stringify(record,null,2));
  $('export').download='product-'+current.h.join('-')+'-'+label.replace(/[^a-z0-9]+/gi,'_')+'.json';
  table.showModal();
  rules.scrollTop=0;
}
$('products').onclick=showProducts;
$('closeTable').onclick=()=>table.close();
table.addEventListener('click',e=>{
  const box=table.getBoundingClientRect();
  if(e.clientX<box.left||e.clientX>box.right||e.clientY<box.top||e.clientY>box.bottom)table.close();
});
function metric(){
  const j=$('metric').selectedIndex;
  stage.querySelectorAll('.node').forEach(g=>{
    const i=+g.dataset.i, ds=current.dims[i];
    g.querySelector('.number').textContent=ds[j];
    g.setAttribute('aria-label',current.labels[i]+', presentation orbit '+ds[0]+', law orbit '+ds[1]+', derivations '+ds[2]);
  });
  const large=stage.querySelectorAll('.edge:not([data-drop="1"])').length;
  $('drops').textContent=!current.count?'':large?'Arrows are labelled for drops above 1.':'All covers have drop 1.';
  $('explain').textContent=j===2?'The derivation dimension increases by the orbit dimension drop.':
    'The two orbit dimensions decrease by the same amount on each arrow.';
}
$('metric').onchange=metric;
function size(){
  const svg=stage.querySelector('svg'), box=svg.viewBox.baseVal;
  const scale=zoom*Math.min((stage.clientWidth-8)/box.width,(stage.clientHeight-8)/box.height,1.75);
  svg.style.width=box.width*scale+'px';svg.style.height=box.height*scale+'px';
}
function exchange(pairs){
  const moved=current.labels.map((_,i)=>i);
  for(const [a,b] of pairs){moved[a]=b;moved[b]=a}
  stage.querySelectorAll('.node,.edge').forEach(g=>{
    const i=moved[+g.dataset.i];
    g.dataset.i=i;
    if(g.classList.contains('node')){
      g.querySelector('text').textContent=current.labels[i];
      g.dataset.moved=String(+g.dataset.home!==i);
    }else{
      const j=moved[+g.dataset.j];
      g.dataset.j=j;
      g.querySelector('title').textContent=current.labels[i]+' → '+current.labels[j]+
        ' · dimension drop '+g.dataset.drop;
    }
  });
  const keep=active;
  active=null;
  metric();select(keep);
}
function drawSymmetries(){
  const n=2**current.symmetries.length, group=$('switches');
  group.replaceChildren();
  $('symmetryTitle').textContent=n===1?'The order is rigid':n+' order automorphisms';
  $('symmetryNote').textContent=n===1?'Every class is fixed by every symmetry of the diagram.':
     'Toggle a button to exchange all its pairs. The arrows and dimensions stay fixed.';
  current.symmetries.forEach(pairs=>{
    const button=document.createElement('button');
    button.type='button';
    button.setAttribute('aria-pressed','false');
    button.textContent=pairs.map(([a,b])=>current.labels[a]+' ↔ '+current.labels[b]).join('   ·   ');
    button.onclick=()=>{
      button.setAttribute('aria-pressed',String(button.getAttribute('aria-pressed')!=='true'));
      exchange(pairs);
    };
    group.append(button);
  });
}
function change(n){
  const i=(n+diagrams.length)%diagrams.length;
  pick.value=i;current=diagrams[i];
  const {row,h,labels,targets,title,note,section,count}=current;
  $('counter').textContent=(i+1)+' / '+diagrams.length;
  $('heading').textContent='H = '+tuple(h);
  $('row').textContent=row+'   /   Length '+h.reduce((a,b)=>a+b,0);
  $('stats').textContent=labels.length+(labels.length===1?' class':' classes')+'   ·   '+count+' covers';
  $('title').textContent=title;$('note').textContent=note;
  $('paper').textContent='Paper §'+section+' ↗';
  $('paper').href='main.pdf#nameddest='+(section.includes('.')?'subsection.':'section.')+section;
  up=labels.map(()=>[]);
  targets.forEach((ns,v)=>ns.forEach(w=>up[w].push(v)));
  stage.innerHTML=current.svg;
  stage.querySelectorAll('.node').forEach(g=>{
    g.dataset.home=g.dataset.i;
    g.onclick=()=>select(+g.dataset.i);
    g.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();g.onclick()}};
  });
  drawSymmetries();metric();zoom=1;size();stage.scrollTo(0,0);select(null);
}
pick.onchange=()=>change(+pick.value);
$('prev').onclick=()=>change(+pick.value-1);$('next').onclick=()=>change(+pick.value+1);
$('reset').onclick=()=>select(null);
$('in').onclick=()=>{zoom=Math.min(zoom*1.24,5);size()};
$('out').onclick=()=>{zoom=Math.max(zoom/1.24,.55);size()};
$('fit').onclick=()=>{zoom=1;size()};
document.addEventListener('keydown',e=>{if(e.key==='Escape'&&!table.open)select(null)});
window.addEventListener('resize',size);
change(diagrams.findIndex(d=>d.row==='F9' && d.h.length>3));
</script>
</body>
</html>"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    diagrams = []
    for h, section, title, note in samples():
        row, adj = diagram(h)
        assert row and adj
        try:
            values = dimensions(h, row, adj)
            drawing = layout(adj, [values[v] for v in adj])
        except FileNotFoundError:
            parser.error('Graphviz dot is needed to generate the atlas.')
        diagrams.append(dict(h=h, title=title, note=note, row=row, section=section, **drawing))
    attach_tables(diagrams)
    attach_symmetries(diagrams)
    data = json.dumps(diagrams, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    args.output.write_text(PAGE.replace('__DATA__', data), encoding='utf-8')
    print(f'{len(diagrams)} diagrams written to {args.output}')


if __name__ == '__main__':
    main()
