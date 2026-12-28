"""Vector statement guide. Run with Python and ReportLab. No TeX engine is used."""
import os
import math
import ast
import re
from pathlib import Path
from functools import lru_cache
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.pagesizes import A4

ROOT = Path(__file__).resolve().parents[1]
# Typography and layout adapted from the modality-one guide (efa7e35, companion/build.py).
# Use installed OpenType/TrueType faces. FONT_DIR may also be a flat folder.
fontdir = Path(os.environ.get('FONT_DIR','/usr/local/texlive/2026/texmf-dist/fonts/truetype'))
for key, base in {
    'T':'CrimsonPro-Medium', 'I':'CrimsonPro-MediumItalic',
    'B':'CrimsonPro-Bold', 'H':'CrimsonPro-SemiBold',
    'S':'OpenSans-Regular','SB':'OpenSans-Bold','SK':'OpenSans-ExtraBold',
    'M':'NotoSansMono-Medium', 'D':'DejaVuSans', 'DS':'DejaVuSerif'
}.items():
    p=next(fontdir.rglob(base+'.ttf'),None)
    if not p: raise FileNotFoundError(base+'.ttf')
    fm.registerFont(TTFont(key, str(p)))
W,H=A4
L,R=42,W-42
U=R-L
mid=W/2
ink='#162543'
body='#23334A'
muted='#495D73'
rule='#CDD9E3'
teal='#006C65'
mint='#78EDC8'
blue='#3045AF'
sky='#A6C0FF'
apricot='#FFB275'
orange='#A83F1E'
purple='#6348A2'
faint='#F1F5F9'
foam='#E5F6EF'
ice='#EEF1FF'
melon='#FFF0E6'
white='#FFFFFF'
errors=[]
def box(x,t,w,h,col):
    c.setFillColor(HexColor(col))
    c.rect(x,H-t-h,w,h,fill=1,stroke=0)
def line(x,t,end,b,col=rule,lw=.65):
    c.setStrokeColor(HexColor(col)); c.setLineWidth(lw)
    c.line(x,H-t,end,H-b)
def width(s,f,z):
    return fm.stringWidth(s,f,z)
def text(x,y,s,f='T',z=13,col=body,align='left',mx=None,track=0):
    w=width(s,f,z)+max(0,len(s)-1)*track
    if align=='right': x-=w
    if align=='center': x-=w*.5
    if mx and w>mx+.1: errors.append((page,y,'excess',round(w-mx,2),s))
    if x<-.1 or x+w>W+.1: errors.append((page,y,'off page',s))
    for ch in s:
        if ord(ch) not in fm.getFont(f).face.charToGlyph:
            raise ValueError((s,f,ch))
    g=c.beginText(x,H-y)
    g.setFillColor(HexColor(col)); g.setFont(f,z)
    if track: g.setCharSpace(track)
    g.textOut(s)
    if track: g.setCharSpace(0)
    c.drawText(g)
    return w
def cap(x,y,s,col=muted,align='left',z=8.2,track=1.15,mx=None):
    return text(x,y,s,'SB',z,col,align,mx,track)
# '$' toggles math italics. Grouped superscripts are used for repeated blocks,
# single powers and angle brackets, with subscripts for indices.
@lru_cache(maxsize=None)
def spans(s,size):
    runs=[]
    def add(v,font,z,dy):
        if runs and (font,z,dy)==runs[-1][1:]: runs[-1]=(runs[-1][0]+v,font,z,dy)
        else: runs.append((v,font,z,dy))
    def parse(part,z,dy=0,math=False):
        i=0
        while i<len(part):
            ch=part[i]
            if ch=='$':
                math=not math; i+=1; continue
            if ch in '^_':
                if part[i+1]=='{':
                    depth,b=1,i+2
                    k=b
                    while depth:
                        depth+=(part[k]=='{')-(part[k]=='}'); k+=1
                    atom=part[b:k-1]; i=k
                else: atom=part[i+1]; i+=2
                parse(atom,.716*z,dy+(-.382*z if ch=='^' else .208*z),True)
                continue
            roman=next((a for a in ('dim','deg','gcd','Der','max','min','mod','Aut','GL','log','odd','and','or','rank','span','Sym','det') if part.startswith(a,i)),None)
            if math and roman:
                add(roman,'T',z,dy); i+=len(roman); continue
            font='I' if math and (ch.isalpha() or ch=='ℓ') else 'T'
            k=1
            if ch=='@':
                ch='m'; font='H'
            if ch in 'ℂℕℙ': font='DS'; k=.85
            elif ch in '≡≢⇔↔→∈≤≥≠≲⊆≔⊕∪∤∣∉∅√∑∩⌊⌋⟨⟩':
                font='D'; k=.78
            elif ch=='β': font='DS';k=.84
            elif ch=='μ': font='I'
            elif ord(ch) not in fm.getFont(font).face.charToGlyph:
                font='D';k=.82
            add(ch,font,z*k,dy)
            i+=1
    parse(s,size)
    return runs
def rich(x,y,s,z=13.6,col=body,align='left',mx=None):
    v=spans(s,z)
    w=sum(width(t,f,a) for t,f,a,_ in v)
    if mx and w>mx+.1: errors.append((page,y,'excess',round(w-mx,2),s))
    if align=='center': x-=w/2
    if align=='right': x-=w
    for t,f,a,d in v: x+=text(x,y+d,t,f,a,col)
    return w
def lines(y,ss,z=13.6,dy=17.2,x=L,mx=U,col=body):
    for i,s in enumerate(ss): rich(x,y+i*dy,s,z,col,mx=mx)
def motif(x,t,accent,base,unit=4.5):
    # The common emblem of the guides.
    for j,h in enumerate([1,3,2,2,1,1]):
        for k in range(h):
            box(x+j*(unit+1.8),t-(k+1)*(unit+1.8),unit,unit,accent if j>=4 else base)
def start(i,category,heading,accent,subtitle=None):
    global page
    page=i
    c.bookmarkPage('p'+str(i))
    c.addOutlineEntry(heading,'p'+str(i))
    if i==1: return
    motif(L,40,orange,accent,3.7)
    cap(L+45,36,category.upper(),accent)
    cap(R,36,'HILBERT FUNCTIONS    /    STATEMENTS',muted,'right',7.8,.85)
    line(L,51,R,51,accent,1.3)
    text(L,92,heading,'H',32.5,ink,mx=U)
    if subtitle: rich(L,117,subtitle,14,muted,mx=U)
def label(y,name,ac,ref=None):
    text(L,y,name,'H',20,ink,mx=U-80)
    if ref: cap(R,y-2,ref,ac,'right',8,.7)
def link(i,x,y,x2,y2):
    c.linkRect('', 'p'+str(i), (x,H-y2,x2,H-y), relative=0,thickness=0)
from reportlab.pdfbase.pdfdoc import PDFDictionary, PDFName, PDFString, PDFArray
import shutil

def init(folder,name,source,total,title):
    global c,topic,dest,refs,pages,main,entry
    pages=total
    dest=ROOT/'output'/folder
    dest.mkdir(parents=True,exist_ok=True)
    topic=name
    main=ROOT/'paper'/(source+'.pdf')
    entry=ROOT/'lean/FiniteHilbert'/(name+'.lean')
    refs=dict(re.findall(r'\\newlabel\{[^}]+\}\{\{([\d.]+)\}\{(\d+)\}.*?\{theorem\.',main.with_suffix('.aux').read_text()))
    c=canvas.Canvas(str(dest/'guide.pdf'),pagesize=A4,pageCompression=1,invariant=1)
    c.setTitle(title+' | Statement guide')
    c.setSubject('Local Artinian algebras over the complex numbers')
    c.setAuthor('Finite Hilbert functions')
    c.setViewerPreference('DisplayDocTitle','true')

def finish():
    c.save()
    shutil.copyfile(main,dest/'main.pdf')
    shutil.copyfile(entry,dest/entry.name)

def foot(ac,ids,names):
    line(L,778,R,778)
    cap(L,796,'PAPER',ac,z=7.8,track=.75)
    x=L+42
    for n in ids.split():
        p=int(refs[n])
        w=text(x,796,n+'  (p. '+str(p)+')','SB',8.35,ac)
        action=PDFDictionary(dict(S=PDFName('GoToR'),F=PDFString('main.pdf'),
                                  D=PDFArray([p-1,PDFName('Fit')])))
        c._addAnnotation(PDFDictionary(dict(Type=PDFName('Annot'),Subtype=PDFName('Link'),
            Rect=PDFArray([x,H-799,x+w,H-784]), Border=PDFArray([0,0,0]), A=action)))
        x+=w+14
    assert x<R-20
    cap(L,813,'LEAN',ac,z=7.8,track=.75)
    tokens=names.split()
    prefix=topic+'.lean   '
    while tokens:
        group=tokens[:]
        while width(prefix+'  '.join(group),'M',7.85)>U-89: group.pop()
        text(L+42,813 if prefix else 826,prefix+'  '.join(group),'M',7.85,body,mx=U-89)
        if not prefix: assert len(group)==len(tokens)
        prefix=''
        tokens=tokens[len(group):]
    text(R,807,str(page)+' / '+str(pages),'SB',10.4,ac,'right')
    if page>1: link(1,L,15,R,50)
    c.showPage()

def front(i,title1,title2):
    start(1,'',title1+' '+title2,ink)
    box(0,0,W,172,ink)
    motif(L,42,mint,sky,4.65)
    cap(L+53,37,'STATEMENT GUIDE     /     '+i,white,z=8.4,track=1.35)
    cap(R,37,'FINITE HILBERT FUNCTIONS     /     LEAN 4',sky,'right',8.4,.8)
    text(L,86,title1,'H',39 if i=='I' else 34,white,mx=U)
    text(L,126,title2,'H',39 if i=='I' else 34,mint,mx=U)
    text(L,153,'Commutative local Artinian algebras over the complex numbers','S',11,white)
    lines(201,[
        'Let $A$ be a finite-dimensional commutative local $ℂ$-algebra with unit and maximal ideal $@$.',
        'We consider all algebra isomorphisms over $ℂ$. A Hilbert function is admissible if it occurs.'
    ])
    rich(mid,252,'$H=(1,h_1,…,h_e)$       $h_i=dim_{ℂ}(@^i/@^{i+1})$       $n=h_1$       $D=dim @=∑_{i≥1} h_i$',16.2,ink,'center',U)
    lines(279,[
        'Stop at the last nonzero entry and set subsequent entries to zero. Write $a^{[s]}$ for $s$ copies of $a$.',
        'The embedding dimension is $n$. The length is $ℓ=1+D$. The field has $H=(1)$ and $n=0$.'
    ])
    label(333,'When does one algebra specialize to another?',blue,'FIXED H')
    lines(356,[
        'Choose a basis of $@$. Its multiplication is a nilpotent associative commutative product on $ℂ^D$.',
        'Use the relative Zariski topology on these laws with function $H$. A class is a $GL_D$-orbit.',
        'Write $A ≥ B$ if the closure of the orbit of $A$ contains the orbit of $B$. An arrow $A → B$ is a strict',
        'specialization with no intervening class. A closed class is a minimal element of this order.'
    ],13.4)
    label(454,'Two spaces, one order',teal)
    lines(477,[
        'Put $T=ℂ[x_1,…,x_n]/(x_1,…,x_n)^{e+1}$. Presentations are ideals $J⊆(x_1,…,x_n)^2$ in $T$ with',
        '$H_{T/J}=H$. Substitutions with invertible linear part give the same order on classes as laws.',
        'For $r=dim Aut(A)=dim Der_{ℂ}(A,A)$ the respective orbit dimensions are'
    ])
    strip(529,'laws     $o=D^2−r$                    presentations     $p=nD−r$',teal,foam)
def strip(y,s,ac,bg,z=16,h=39):
    box(L,y,U,h,bg); box(L,y,3,h,ac)
    rich(mid,y+h/2+z*.3,s,z,ac,'center',U-16)
def nav(y,items):
    step=(U+6)/len(items)
    for j,s in enumerate(items):
        x=L+j*step
        box(x,y,step-6,28,ice if j%2==0 else foam)
        text(x+(step-6)/2,y+18,str(j+2)+'    '+s,'SB',8.75,blue if j%2==0 else teal,'center',step-11)
        link(j+2,x,y,x+step-6,y+28)
    text(L,y+46,'Select a section above or a paper reference below. Lean names use the namespace FiniteHilbert.'+topic+'.','S',8.45,muted,mx=U)

# Each finite graph comes directly from a kernel-checked list of children.
tables=(ROOT/'lean/FiniteHilbert/OrderTables.lean').read_text()
arrows={name:dict(ast.literal_eval(rows)) for name,rows in
        re.findall(r'theorem arrows_(\w+) : outgoing \w+ = (\[.*?\]) := rfl',tables,re.S)}
def graph(name,rows,x,y,dx,dy,color,top=None,omit=()):
    pos={}
    for i,row in enumerate(rows):
        slots=row.split()
        for j,s in enumerate(slots):
            if s!='.': pos[s]=(x+(j-(len(slots)-1)/2)*dx,y+i*dy)
    adj=arrows[name]
    assert set(pos)==set(adj)
    for a,ls in adj.items():
        for b in ls:
            x0,y0=pos[a]; x1,y1=pos[b]
            vx=x1-x0; vy=y1-y0
            assert vy>0
            gap=min(9.5/vy,11/math.hypot(vx,vy))
            xa=x0+vx*gap; xb=x1-vx*gap
            ya=y0+vy*gap; yb=y1-vy*gap
            t=math.atan2(yb-ya,xb-xa)
            col=orange if b in omit or a in omit else color
            line(xa,ya,xb,yb,white,3.3)
            line(xa,ya,xb,yb,col,1.0)
            path=c.beginPath()
            path.moveTo(xb,H-yb)
            for sign in (-1,1):
                path.lineTo(xb-4.9*math.cos(t+sign*.38),H-yb+4.9*math.sin(t+sign*.38))
            path.close()
            c.setFillColor(HexColor(col));c.drawPath(path,fill=1,stroke=0)
    for a,(xx,yy) in pos.items():
        s=a.replace('-','−')
        if s[0].isalpha() and len(s)>1 and s[1]!="'":
            s=s[0]+'_'+s[1:]
        rich(xx,yy+4,'$'+s+'$',14,orange if a in omit else ink,'center')

init('finite-orders','Orders','main',5,'Finite degeneration orders of local Artinian algebras')
front('I','Finite degeneration orders','of local Artinian algebras')
label(606,'What changes when we append a one?',orange,'1.1  /  1.2')
lines(630,[
    'For $(1,3,2)$ there are eight classes and one dense orbit. For $(1,3,2,1^{[s]})$ with $s≥1$ there are',
    'eighteen classes and two components. Both components contain the same closed orbit.',
    'Finite type means $0<c<∞$ classes. This is the only reducible case of finite type.'
])
nav(705,['Finite list','Families','Diagrams','Counting'])
foot(blue,'1.1 1.2 2.1 3.2 5.1','classification  components  closureCriterion  dimensions  tails')

start(2,'Classification','The complete finite list',teal,
      'Write $N_i(n)$ for the binomial coefficient “$n+i−1$ choose $i$”. All parameters are integers.')
lines(147,[
    'Here $c$ counts classes, $b$ counts arrows and $L$ lists the lengths in arrows of all maximal chains.',
    'Write $p_0$ for the presentation dimension of the unique closed class. Each class in the list',
    'has a model over $ℤ$ that is free of finite rank. The field contributes $(c,b,L,p_0)=(1,0,{0},0)$.'
],13.25)
xs=[L+7,L+40,L+186,L+306,L+365,L+419,L+474]
box(L,200,U,25,teal)
for j,s in enumerate(['ROW','HILBERT FUNCTION','RANGE','c','b','L','p₀']):
    text(xs[j],217,s,'SB' if j<3 else 'H',8.1 if j<3 else 12.5,white,'left' if j<3 else 'center')
data=[
['F1','1,N_1(n),…,N_e(n)','n,e≥1','1','0','0','0'],
['F2','1,n,1^{[s]}','n≥2, s≥1','n','n−1','n−1','(n−1)s'],
['F3','1,n,N_2(n)−1','n≥3','n','n−1','n−1','n−1'],
['F4','1,2^{[a]},1^{[s]}','a≥2, s=0','a','a−1','a−1','a−1'],
['','','a≥2, s=1','2a+1','3a−1','a+1','a−1'],
['','','a≥2, s≥2a−2','a(a+3)/2','a^2+a−1','2a−1','s'],
['F5','1,2,3,1^{[s]}','s≥1','3','2','2','s'],
['F6','1,2,3,4,1^{[s]}','s≥2','5','5','3','s'],
['F7','1,2,3,2,1^{[s]}','s=2','13','22','5','2'],
['','','s≥4','14','24','5','s'],
['F8','1,2,3,3^{[u]}','1≤u≤3','3u','4u−2','2u','u'],
['F9','1,3,2,1^{[s]}','s=0','8','9','4,5','3'],
['','','s≥1','18','31','5,6','2(s+1)'],
['F10','1,3,2^{[k−1]}','k≥3, k≢2 mod 3','6k−2','12k−11','k+3','3(k−1)'],
['F11','1,3,4','','8','9','4,5','3'],
['','1,3,5,7','','7','6','6','5'],
['F12','1,3,6,1^{[s]}','s≥2','10','13','6','2s']]
for i,row in enumerate(data):
    y=225+23*i
    if row[0]: bg=foam if row[0] in ('F2','F4','F6','F8','F10','F12') else faint
    box(L,y,U,22.7,bg)
    text(xs[0],y+15,row[0],'SB',9,teal)
    for j,s in enumerate(row[1:],1):
        if s: rich(xs[j],y+15,'$'+('('+s+')' if j==1 else s)+'$',12.2,ink,'left' if j<3 else 'center',[0,141,102,56,56,50,62][j])
label(650,'Orbit dimensions at every vertex',blue,'3.1  /  3.2  /  6.3')
lines(673,[
    'For F2 and F3 read the drops on page 3. For the two pencil orders use the values on page 4.',
    'Elsewhere $p=p_0+ρ$, where $ρ$ counts arrows on any saturated path down to the closed class.',
    'For $(1,3,5,7)$ and F12 add one more to $p$ at each nonminimal vertex. In every diagram the',
    'drops greater than one occur once each and, if present, form an interval starting at two.'
],13.2)
foot(teal,'1.1 3.1 3.2 6.3','classification  table_correct  orbitTable  rankFormula  namedOrder')

start(3,'Reading the order','Chains, grids and layers',blue,
      'The symbols below name individual classes. Follow arrows to obtain all specializations.')
label(155,'The chains and the small fork',teal,'3.1  /  4.2  /  6.1')
lines(178,[
    'The field and F1 each give a point. F2 has the chain $n−1 → ⋯ → 0$ and F3 has $n → ⋯ → 1$.',
    'The successive drops in both orbit dimensions, starting at the top, are $1,2,…,n−1$.',
    'F5 gives $z → 1 → 0$ ($111 → 21 → 3$ at $s=1$ in Lean). The two choices in F6 are incomparable.',
])
strip(227,'F6       $z(z−1) → {z^2, z} → 1 → 0$          ·          $(1,3,5,7)$       $E_3 → E_{2,1} → E_{2,0} → E_{1,3} → E_{1,2} → E_{1,1} → E_{1,0}$',teal,foam,13.35)
label(305,'F4   ·   A block of twos in two generators',blue,'4.1')
lines(328,[
    'Put $e=a+s$. For $s=0$ take the chain $2 → 3 → ⋯ → e+1$. For $s=1$ take two chains',
    '$U_2 → ⋯ → U_e$ and $V_2 → ⋯ → V_{e+1}$. Join them by $U_i → V_i$ for every $2≤i≤e$.',
    'For $s≥2a−2$ take pairs $(r,j)$ with $1≤r≤a$ and $1≤j≤r+1$. Each arrow increases one',
    'coordinate by one, subject to these bounds. In this row $a$ includes the initial two.'
])
label(427,'F8   ·   A single cubic relation',teal,'4.4')
lines(450,[
    'Put $e=u+2$. Take $S → D_4 → ⋯ → D_{e+1}$ and $T_4 → ⋯ → T_{2e−2}$. Add $D_i → T_i$ for',
    '$4≤i≤e+1$. A chain with equal end indices has one vertex.'
])
label(514,'F10   ·   A block of twos in three generators',blue,'5.2')
cap(L+65,545,'LAYERS  2  TO  k − 1'.replace('−','–'),teal,'center',7.6,.32)
cap(L+218,545,'LAST LAYER  k',blue,'center',7.6,.42)
graph('body',['22','21','20 11','10','00'],L+65,570,52,37,teal)
graph('terminal',['22+', '22- 21','20+ 11','20- 10+','10- 00+','00-'],L+218,570,55,34,blue)
lines(575,[
    'Each ordinary layer has six vertices.',
    'From each to the next draw an arrow',
    'between matching labels.',
    '',
    'In the last join, send $21$ and $11$ to',
    'themselves and $22,20,10,00$ to the',
    'corresponding plus labels.',
    '',
    'Here $k$ is the last degree and',
    '$k≢2$ modulo three.'
],13.3,17.4,L+297,U-297)
foot(blue,'3.1 4.1 4.2 4.4 5.2 6.1','rankChains  binary  scalar  cubic  layers  lastJoin  hypersurface')

start(4,'Reading the order','Four finite diagrams',teal,
      'Each downward arrow is one cover. Labels are local to a panel and match the main paper.')
line(mid,139,mid,648)
line(L,363,R,363)
def panel(x,y,title,ac):
    text(x,y,title,'SB',10.4,ac,'center',U/2-8)
x1=L+U/4; x2=R-U/4
panel(x1,155,'F7    /    A pencil of cubics',teal)
graph('f7long',['O*','C* R* O+','D* C+ R+ O0',"D' Dw C0 R0",'Dv','D0'],x1,182,54,28,teal,omit=("D'",))
rich(x1,347,"For $s=2$ omit $D'$ and its two arrows.",12.4,orange,'center')
panel(x2,155,'F9, s = 0    /    F11, (1, 3, 4)',blue)
graph('pencils',['O1','O2','O3 O4','O5 .','O6 O7','O8'],x2,182,74,28,blue)
rich(x2,347,'$p(O_1),…,p(O_8)=8,7,6,6,5,4,4,3$',12.4,blue,'center')
panel(x1,394,'F9, s ≥ 1    /    Two components'.replace('≥','≥'),blue)
graph('f9tail',['R2 . .','R1 A2 . S1','R0 A1 B2 D1 S0','A0 Cg B1 D0','Ch B0 Ct','Ca','C0'],x1,425,52,34,blue)
panel(x2,394,'F12    /    A full quadratic layer',teal)
graph('f12',['S1','S0 D1','D0 T2','T1','T0 O2','O1','O0'],x2,425,72,34,teal)
lines(679,[
    'For F9 with $s≥1$ the closures of $R_2$ and $S_1$ meet in the closure of $B_2$. The unique largest',
    'orbit by dimension is open in every finite case. It is dense except here, where it is $R_2$.',
    'A grading increases by one on each upward step. It exists exactly when every orbit boundary',
    'is equidimensional. Only the two pencil cases at upper right fail this test.'
],13.25)
foot(teal,'1.2 3.2 4.3 5.1 6.2 6.4','pencils  cubicPencil  tails  meeting  pair  boundaries  namedOrder')

start(5,'Counting by length','What does the diagram remember?',blue,
      'Fix a positive length $ℓ$. Put $m=⌊(ℓ+1)/4⌋$ and let $[P]$ equal one if $P$ holds and zero otherwise.')
label(155,'How large are the finite diagrams?',teal,'7.1')
lines(178,[
    'Let $F_ℓ$ count finite-type functions. Write $M_ℓ$ and $E_ℓ$ for their total numbers of classes and',
    'arrows. Set $C(j)=j(j−1)/2$. As $ℓ$ grows the mean number of classes is asymptotic to $ℓ^2/480$.'
])
box(L,210,U,83,foam)
lines(231,[
    '$F_ℓ = 5ℓ/4 + O(log ℓ)$',
    '$M_ℓ = m(m+1)(m+5)/6 + C(ℓ−1) + O(ℓ)   ∼   ℓ^3/384$',
    '$E_ℓ = m(m+1)(m+2)/3 + C(ℓ−2) + O(ℓ)   ∼   ℓ^3/192$'
],15.2,24,L+15,U-30,teal)
lines(319,[
    'Modality is the maximum of $dim U_j−j$ over nonempty strata $U_j$ of laws with orbit dimension $j$.',
    'Among admissible functions the share of modality at most one, hence also the finite-type share,',
    'is $o(ℓ^{−r})$ for every fixed integer $r≥0$. At length six all eight functions are finite, with $25$ classes',
    'and $20$ arrows in total. At length seven $(1,4,2)$ already has infinitely many classes.'
],13.2)
label(412,'Which functions maximize both counts?',blue,'SECTION 7')
lines(435,[
    'A common maximizer exists except at $19,21,86$. The arrow winner then loses two classes',
    'and gains $2,2,32$ arrows, respectively. At $88$ two functions tie at $505$ arrows. For $ℓ>88$',
    'the unique winner in both counts is F4 with $a=m$ and $s=ℓ−1−2m$.'
])
label(515,'Recovering the order and the function',teal,'7.2  /  7.3  /  7.4')
lines(538,[
    'At fixed length $(c,b)$ determines the unlabelled order. Across lengths the only ambiguity is',
    '$(9,11)$, with four or five maximal chains. Let $U_ℓ$ count orders, $R_ℓ$ functions singled out by',
    '$(ℓ,c,b)$ and $g_ℓ$ functions of modality one. Then $R_ℓ/F_ℓ → 1$ and'
],13.25)
for j,(cut,s) in enumerate([('16','$U_ℓ=ℓ+m+[2∣ℓ]+[ℓ$ mod $6∈{2,4}]$'),('17','$U_ℓ−R_ℓ=3+[ℓ$ odd$]+[8ℓ+9$ is a square$]$'),('31','$U_ℓ+g_ℓ=2ℓ+5+[3∣ℓ]$')]):
    y=594+j*24;box(L,y,U,23,ice)
    rich(L+12,y+16,'$ℓ≥'+cut+'$',13.45,blue)
    rich(L+93,y+16,s,13.45,ink)
lines(697,[
    'Measure $o,r,p$ at the closed class. A subset of $ℓ,c,b,o,r,p$ determines every finite-type',
    'function exactly when it contains at least one of $c,b$ and at least two of $ℓ,o,r$.',
    'For example, length, number of classes and closed law-orbit dimension suffice.'
],13.65)
foot(blue,'7.1 7.2 7.3 7.4','counts  smallLengths  maxima  tie88  lateMaxima  orders  ambiguity  orderCount  recoverability  cancellation  recognition')
finish()

init('geometry','Geometry','geometry',7,'Closed orbits and fields of definition of local Artinian algebras')
front('II','Closed orbits and fields of definition','of local Artinian algebras')
label(606,'An infinite diagram with two closed classes',teal,'1.1  /  2.1')
lines(630,[
    'For $H=(1,3,3)$ there are infinitely many classes. At the two closed classes the surviving',
    'quadrics in suitable generators $x,y,z$ are $ {xz,yz,z^2}$ and $ {y^2,yz,z^2}$. All cubics vanish.',
    'For $(1,3,3,1)$ add just $z^3$ to each basis. The two closed classes now have $p=2$ and $p=4$.'
])
nav(705,['Closed','Parameters','Tails','Divisors','Descent','Quartics'])
foot(teal,'1.1 2.1','orbitModels  orbitDimensions  nets  extendedNets  halfLayer')

start(2,'Closed orbits','Which orbits are closed?',teal,
      'Fix admissible $H$. For $n≥1$ let $N_j$ be “$n+j−1$ choose $j$”, the number of degree $j$ monomials.')
label(155,'The shifted standard sets',blue,'2.1')
lines(178,[
    'Choose $h_j$ monomials of each degree $j$, including $1$ in degree zero. The set $S$ must contain',
    'every divisor of each member. It must also contain $x_v t$ whenever $x_i t∈S$ and $i<v≤n$.',
    'Set every omitted monomial equal to zero. The resulting quotients give all closed classes',
    'without repetition. Every class reaches one along a finite path, possibly empty. For $n=2$',
    'there is exactly one closed class. For any monomial quotient with standard set $S$,'
],13.35)
strip(266,'$p$ counts pairs $(i,u)$ with $1≠u∈S$ and some $t∈S$ such that $x_i t∉S$ and $ut∈S$.',blue,ice,13.45)
label(340,'The smallest positive dimension',teal,'2.2')
lines(363,[
    'The field and the full truncations $T$ have $p=0$. Otherwise $p≥n−1$ and at most two classes',
    'attain equality. Use a single row below for all degrees $1≤j≤e$. For $n=2$ use only the first.',
    'Choose integers $0≤c_j≤j$. Take $h_j=N_j$ if $c_j=j$. If $c_j<j<e$, require $c_{j+1}<c_j$.'
],13.35)
box(L,414,U,24,teal)
cap(L+12,430,'KEEP THESE MONOMIALS OF DEGREE j',white,z=8,track=.55)
cap(L+304,430,'VALUE OF h WHEN c IS BELOW j',white,z=8,track=.55)
for i,(test,count) in enumerate([('$x^α$ with $α_1≤c_j$','$h_j=N_j−N_{j−c_j−1}$'),
                                  ('$x^α$ with $j−α_n≤c_j$','$h_j=N_{c_j}$')]):
    y=438+28*i
    box(L,y,U,27,foam if i==0 else faint)
    rich(L+12,y+18,test,14);rich(L+304,y+18,count,14)
rich(L,516,'Each successful row gives one equality class. Every equality class is closed.',13.5)
label(555,'Quadratic layers',blue,'SECTION 2')
lines(579,[
    'For $(1,n,q)$ with $1≤q≤N_2$, closed classes correspond to bit strings $ε_1,…,ε_n$ with',
    '$q=∑_i i ε_i$. At step $i$ insert a first variable with no surviving quadratic products for zero,',
    'or a last variable with all $i$ products surviving for one. If constant runs have lengths $b_u$,'
],13.35)
strip(632,'$p=∑_{u<v} b_u b_v ≤ n(n−1)/2$       with equality exactly for alternating bits.',blue,ice,13.9)
lines(698,[
    'For $n≥2$ exactly one closed class attains this maximum at each of $q=⌊n^2/4⌋$ and',
    '$q=⌊(n+1)^2/4⌋$. For $n≥3$ full growth through degree $n−2$ followed by $N_{n−2}$ in degree',
    '$n−1$ and then zero gives infinitely many classes and exactly two with $p=n−1$.'
],13.35)
foot(teal,'2.1 2.2','closedClasses  quadratic  sharpDimension  halfLayer')

start(3,'Infinite diagrams','How many parameters are needed?',blue,
      'From now on $k⊂ℂ$ is countable. Other subfields $L⊆ℂ$ may have any cardinality.')
lines(146,[
    'An $L$-form is an algebra over $L$ giving the class after extension to $ℂ$. Put $Γ_k=Aut(ℂ/k)$.',
    'Let $d_k(A)$ be the least number of complex parameters one must adjoin to $k$ and then take',
    'algebraic closure in $ℂ$ to obtain a field of definition. Write $j(A)=o(A)$ as in the paper.'
],13.3)
label(228,'A complete invariant',teal,'3.1')
lines(251,[
    'There is a code $c$ with constructible graph and values in a finite-dimensional complex space.',
    'Two laws have equal codes exactly when isomorphic. The code commutes with every field',
    'automorphism of $ℂ$. On a nonempty stratum of $j$-dimensional orbits of total dimension $j+s$,',
    'the code image has dimension $s$. Here $d_k(A)$ is the transcendence degree of $k(c(A))$ over $k$.',
    'It takes all values $0,…,s$. If $s>0$, countably infinitely many classes have value zero and',
    'continuum many have each positive value. The modality $μ=max s$ equals $max d_k$.'
],13.15,16.6)
lines(359,[
    'Some $μ$ rational linear combinations of the code have uniformly finite fibres on classes.',
    'For $r≥0$, $μ=r$ exactly if the classes with $d_k=r$ form a finite nonempty union of $Γ_k$-orbits.'
],13.15,16.6)
label(411,'The boundary of an infinite diagram',blue,'3.2  /  3.3')
lines(433,[
    'Every infinite diagram has continuum many vertices and arrows. For each proper subfield',
    '$L⊊ℂ$, continuum many classes have no $L$-form. Continuum many classes of equal orbit',
    'dimension with $d_k=1$ have the same finite nonempty set of strict specializations. One finite',
    'extension of $k$ defines this whole set. Each maximal member receives continuum many arrows.',
    'Specialization and covers are constructible on laws. Only finitely many pairs of incoming and',
    'outgoing arrow counts occur, each on a constructible locus. Every infinite count is $|ℂ|$.'
],13.0,16.3)
label(553,'Fields of moduli and chains',teal,'3.4')
lines(575,[
    'The fixed field of the class stabilizer in $Γ_k$ is $M_A=k(c(A))$. A form exists over an extension',
    'of $M_A$ of degree bounded in terms of $D$. Its algebraic closure $K_A$ is the least algebraically',
    'closed field of definition containing $k$. For $m$ strict steps from $A$ to $B$, the whole chain needs'
],13.15,16.2)
strip(618,'at most   $j(A)−j(B)−m$   parameters over $K_A$, allowing algebraic extensions.',teal,foam,13.9,33)
lines(673,[
    'In either direction the arrow count at $A$ is finite exactly if every neighbour $C$ in that direction',
    'has $K_C⊆K_A$. Classes defined over the algebraic closure of $k$ give a countable elementary',
    'subdiagram. All first-order statements about order, covers and orbit dimensions with these',
    'parameters agree. One finite extension of $k$ realizes every pattern on any fixed number of',
    'vertices, including the two arrow counts measured in the full diagram.'
],13.0,16.4)
foot(blue,'3.1 3.2 3.3 3.4','parameters  infiniteDiagrams  valencies  fields  chains  elementary')

start(4,'Two generators','When the last layers are lines',teal,
      'Here $n$ denotes a degree bound. Take $2≤d<e$ and set $n=d−2$ and $h=e−d+1$.')
strip(139,'$H=(1,2,…,d,1^{[h]})$          $deg F≤n$          $F(z) ∼ cF(a+bz)$,   $bc≠0$',teal,foam,16.3)
lines(205,[
    'Classes are exactly the polynomials $F$ up to this equivalence, including zero. In generators',
    'with $x^e≠0$ and $x^{d−1}y=0$ read off $F$ from $y^2(x+zy)^n=F(z)x^e$. The modality is $max(0,n−2)$.',
    'Write $O=[0]$, $B_j=[z^j]$ for $0≤j≤n$, and $A$ for any remaining class. If $A$ has degree $r$ and',
    'root multiplicities $m_1,…,m_s$ at its distinct roots, the following table gives every arrow.'
],13.3)
box(L,276,U,24,teal)
for x,s in [(L+12,'SOURCE'),(L+117,'ALL TARGETS'),(L+390,'SOURCE DIMENSION')]: cap(x,292,s,white,z=8,track=.65)
for i,(a,b,p) in enumerate([('$A$','$B_j$ for $j∈{r,m_1,…,m_s}$','$h+3$'),('$B_j$,  $1≤j≤n$','$B_0$','$h+2$'),('$B_0$','$O$','$h+1$'),('$O$','none','$h$')]):
    y=300+26*i
    box(L,y,U,25,foam if i%2==0 else faint)
    rich(L+12,y+17,a,13.5);rich(L+117,y+17,b,13.5);rich(L+390,y+17,'$p=$'+p,13.5)
label(440,'Which vertices cover several powers?',blue,'4.1')
lines(462,[
    'Count parameters by dimension of the code image. For $n≥2$ and $1≤j≤n$ the sources of $B_j$',
    'have $max(0,j−2,n−j−1)$ parameters. There is one source for $n=2$, two for $(n,j)=(3,2)$,',
    'and continuum many otherwise. For a nonempty set $J⊆{1,…,n}$ of target indices, test the',
    'distinct candidate degrees $r∈{n,max J}$. Put $I=J∖{r}$, $w=∑_{i∈I} i$ and $s_r=|I|+r−w$.',
    'Discard $w>r$ or $s_r<2$. If none survive, there are no common sources. Otherwise there are',
    '$max_r s_r−2$ parameters. A positive value gives continuum many classes. Zero gives one',
    'class per surviving degree.'
],13.35,17.1)
label(610,'A representative over the field of moduli',teal,'SECTION 4')
lines(634,[
    'Use $0$ or $1$ for constants. Make a nonconstant polynomial monic, then translate its roots to',
    'mean zero, counting repetitions. Write $c_i$ for the coefficient of $z^{r−i}$ and $I={i>0 ∣ c_i≠0}$.',
    'Use $z^r$ if $I$ is empty. Otherwise fix integers $b_i$ for this index set with $g=gcd I=∑_{i∈I} i b_i$.',
    'Set $u=∏_{i∈I} c_i^{b_i}$. Replace each nonzero $c_i$ with $c_i/u^{i/g}$ for $i∈I$. These canonical coefficients',
    'generate the field of moduli over $k$, and the class has a model over it.'
],13.4,17.6)
foot(teal,'4.1','scalarClassification  scalarCovers  scalarDimensions  scalarIncoming  scalarSources  scalarDescent')

start(5,'Two generators','Divisors on the projective line',blue,
      'Fix $d≥2$. A divisor of degree $d$ consists of points of $ℙ^1$ with positive weights summing to $d$.')
strip(138,'One relation    $(1,2,…,d,d)$                One output    $(1,2,…,d,1)$',blue,ice,15.9)
lines(203,[
    'Each diagram consists of these divisors up to projective equivalence. The binary form gives',
    'the final relation in the first case, the dual of the final multiplication in the second. The two',
    'classes have the same field of moduli. For $s$ support points, $p=min(s,3)$. Each maximal chain',
    'has $min(d,3)$ vertices. The modality is $max(0,d−3)$.'
],13.35)
label(295,'All covers and their common sources',teal,'5.1   I – II')
lines(318,[
    'Write $P$ for one point of weight $d$, and $B_j$ for two of weights $j,d−j$ with $1≤j≤⌊d/2⌋$.',
    'Each $B_j → P$. A class with $s≥3$ covers exactly those $B_j$ for which $j$ or $d−j$ occurs as a weight.',
    'For a nonempty set $J$ of such indices put $w=∑_{j∈J} j$ and $t=|J|+d−w$.'
],13.3)
for i,(test,out) in enumerate([('$w>d$ or $t<3$','No common source'),('$w≤d$ and $t=3$','One common source'),('$w≤d$ and $t>3$','Continuum many common sources with $t−3$ parameters')]):
    y=371+i*25
    box(L,y,U,24,foam if i%2==0 else faint)
    rich(L+12,y+16,test,13.3,teal);rich(L+160,y+16,out,13.15)
label(482,'What can be defined over a subfield?',blue,'5.1   III')
lines(504,[
    'Over any $L⊆ℂ$ the classes with $L$-forms are exactly those represented by forms with coefficients',
    'in $L$. They form an elementary subdiagram with the induced covers. Each weight pattern gives',
    'one vertex for $s≤3$ and $|L|$ for $s≥4$. Restricting to support in $ℙ^1(L)$ gives an isomorphic order.',
    'The order up to isomorphism records precisely $d$ and, for $d≥4$, the cardinality of $L$.'
],13.2)
label(600,'Forgetting the point at infinity',teal,'5.1   IV')
lines(623,[
    'Take any degree bound $0≤n<d$ on page 4. Homogenize a nonzero polynomial to degree $d$,',
    'adding weight $d−deg F$ at infinity, then forget which point was infinity. This is onto exactly',
    'when $d=n+1$. It embeds the order exactly when $d≥2n$ and then preserves fields of moduli',
    'and definition. With zero included, the scalar classes with $L$-forms also give an elementary',
    'subdiagram. Its unlabelled order records precisely $n$ and, for $n≥3$, the cardinality of $L$.',
    'Keeping presentation dimensions records the tail length as well.'
],13.25,17.7)
foot(blue,'5.1','binaryDiagrams  binaryDiagramLaws  binarySources  binaryFields  binarySubdiagram  binaryOrders  forgetMark  scalarOrders')

start(6,'Fields of definition','Choosing a point or defining the class',teal,
      'Use either diagram on page 5. An unmarked model over $L$ is a divisor on the split line $ℙ^1_L$.')
label(154,'The field of a mark',blue,'6.1')
lines(177,[
    'Choose coordinates so the form is $f=∏_i(X+u_iY)$, repeating each factor with its weight.',
    'Let $K$ be the field generated over $k$ by the coefficients of $f$ and $M⊆K$ the field of moduli.',
    'For a support point of weight $m_i$ take the canonical polynomial $v_i$ of $f(1−u_i Z,Z)$ as on',
    'page 4. This mark has degree $d−m_i$. Two points have equal marks exactly when a projective',
    'symmetry carries one to the other. The field $L(v_i)$ adjoins the coefficients of $v_i$ to $L$.'
],13.2)
lines(282,[
    'Let $s_m$ count support points of weight $m$, $N_m$ their distinct marks, and $s=∑_m s_m$. For',
    '$M⊆L⊆K$ the smallest degree $[L(v_i):L]$ is one for $s≤4$ and otherwise at most $min_{s_m>0} s_m$.',
    'Algebraically independent support over $k$ attains the bound. For every pattern some monic',
    'form over $ℚ$ also attains it with $k=L=K=ℚ$.'
],13.4)
label(383,'A polynomial for the marks',teal,'SECTION 6')
lines(406,[
    'Take the least integer $a$ from zero through $d(d−1)^2/2$ maximizing the number of distinct',
    'values $v_i(a)$. These distinguish the marks. Let $Q$ be the monic polynomial having exactly',
    'the distinct values as simple roots. Over every $L⊇M$ its irreducible factors correspond to',
    'the orbits of marks under $Aut(ℂ/L)$ and their degrees give the orbit sizes.'
],13.4)
label(505,'Descent without a mark',blue,'6.2  /  6.3')
lines(528,[
    'For every $M⊆L⊆ℂ$ the two algebra classes have models over a common extension of $L$ of',
    'degree at most two. An odd-degree factor of $Q$ over $L$ suffices for both models over $L$.',
    'In particular this holds if $d$, $s$, any $s_m$ or any $N_m$ is odd.'
],13.4)
box(L,582,U,63,ice)
cap(L+13,602,'EXACT TEST FOR A WEIGHT PATTERN',blue)
rich(L+13,629,'Every divisor descends to its field of moduli for every base iff $s≤4$ or some $s_m$ is odd.',14.0,ink,mx=U-26)
lines(677,[
    'Otherwise, with $k$ a countable subfield of $ℝ$, algebraically independent support over $k$ needs',
    'degree two over $M$. For these patterns the Galois action on the weighted marks alone cannot',
    'decide whether a divisor descends over $ℚ$.'
],13.35)
foot(teal,'6.1 6.2 6.3','markingDegree  rationalMarking  markEquation  unmarkedDescent  sharpDescent  independentMinimum  rationalObstruction')

start(7,'A complete example','The binary quartic',blue,
      'At degree four, one relation and one output give the same order and the same fields.')
label(154,'Representatives without repetitions',teal,'6.4')
lines(177,[
    'For $(1,2,3,4,1)$ choose generators $x,y$ of the maximal ideal and a basis $z$ of its fourth power.',
    'Read the row $(a,b,c,d,e)$ as the multiplication table $(x^4,x^3y,x^2y^2,xy^3,y^4)=(a,b,c,d,e)z$.',
    'For $(1,2,3,4,4)$ use the same row for the single relation in degree four,'
],13.4)
strip(230,'$ax^4 + 4bx^3y + 6cx^2y^2 + 4dxy^3 + ey^4 = 0$.',teal,foam,17)
box(L,290,U,26,blue)
for x,s in [(14,'CLASS'),(129,'COEFFICIENTS'),(303,'DIMENSION  p'),(412,'TARGETS')]:cap(L+x,307,s,white,z=8.15,track=.8)
for i,(a,b,p,targets) in enumerate([
    ('P','1,0,0,0,0',1,'none'),('T','0,0,0,1,0',2,'$P$'),('D','0,0,1,0,0',2,'$P$'),
    ('R_0','1,0,0,1,0',3,'$T$'),('R_∞','0,1,0,1,0',3,'$T$'),('R_t','t,t,0,1,0',3,'$T$ or $T,D$')
]):
    y=316+i*30
    box(L,y,U,29,ice if i%2==0 else faint)
    rich(L+14,y+20,'$'+a+'$',15,blue); rich(L+129,y+20,'$('+b+')$',15,ink)
    rich(L+328,y+20,str(p),15,ink);rich(L+412,y+20,targets,14)
lines(524,[
    'In the last row $t∈ℂ$ is nonzero. Exactly one value gives the extra arrow to $D$. With all',
    'parameters included the covers are'
],13.5)
strip(564,'$R_t → T → P$   for every $t∈ℙ^1$                 $R_{−27/64} → D → P$',orange,melon,16.4)
label(643,'Fields and integral models',blue,'6.4')
lines(669,[
    'Every class descends to its field of moduli. This field is $k(t)$ for finite $t$ and $k$ for all other',
    'classes. A finite free $ℤ$-form is a unital algebra free of finite rank over $ℤ$ whose extension to',
    '$ℂ$ gives the specified class. Exactly $P,T,D,R_∞$ and the $R_t$ with $t∈ℚ$ have such forms.'
],13.65,18.4)
foot(blue,'6.4','quarticDiagrams  quarticFields')
finish()
if errors:
    raise ValueError(errors)
