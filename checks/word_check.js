/* Exact independent check of the selected families over Q(u), with BigInt.
 * Vectors have polynomial entries in ascending powers of u. Work over Q(u)
 * by fraction-free elimination. No specialization or leading-ideal library.
 * Run with 'node word_check.js'. The finite labels are separate inputs.
 */
function wordCheck() {
  "use strict";
  const verify = (condition, msg) => { if (!condition) throw Error(msg); };
  const plus = (a,b) => {
    const c=Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n));
    while (c.length && !c.at(-1)) c.pop();
    return c;
  };
  const mul = (a,b) => {
    if (!a.length || !b.length) return [];
    const c=Array(a.length+b.length-1).fill(0n);
    for (let i=0;i<a.length;i++) for (let j=0;j<b.length;j++) c[i+j]+=a[i]*b[j];
    return c;
  };
  const neg=a=>a.map(v=>-v);
  const add=(v,i,p)=>{
    const c=plus(v.get(i)||[],p);
    if (c.length) v.set(i,c); else v.delete(i);
  };
  function insert(basis,vec) {
    // A basis is a map from the first nonzero row to its pivot column.
    while (vec.size) {
      const i=Math.min(...vec.keys()), ref=basis.get(i);
      if (!ref) {basis.set(i,vec);return;}
      const factor=neg(vec.get(i));
      for(const [j,c] of vec) vec.set(j,mul(c,ref.get(i)));
      for(const [j,c] of ref) add(vec,j,mul(c,factor));
      verify(!vec.has(i),"pivot");
    }
  }
  // Encode x^a y^b z^c by a+64b+4096c. All products used have degree < 64.
  const x=1,y=64,z=4096,degree=w=>(w%64)+((w>>6)%64)+(w>>12);
  const exponent=(word,v)=>Math.floor(word/v)%64;
  const one=[1n], u=[0n,1n];
  const term=(mon,p=one)=>[mon,p];
  const rel=(...terms)=>terms.map(w=>typeof w==="number"?term(Math.abs(w),w<0?[-1n]:one):w);
  const timesU=w=>term(w,neg(u));
  const rep=(n,v)=>Array(n).fill(v);
  let results=[];
  function test(name,H,rows,obstruct) {
    const e=H.length-1, words=[],index=new Map();
    for(let i=0;i<=e;i++) for(let k=0;k<=i;k++) for(let j=0;j<=i-k;j++){
      const w=(i-j-k)*x+j*y+k*z;
      index.set(w,words.length); words.push(w);
    }
    const n=words.length, ideal=new Map();
    for(const row of rows) for(const w of words) {
      const col=new Map();
      for(const [a,p] of row) if (index.has(w+a)) add(col,index.get(w+a),p);
      insert(ideal,col);
    }
    const free=words.filter((w,i)=>!ideal.has(i)), counts=H.map(()=>0);
    for(const a of free) counts[degree(a)]++;
    verify(String(counts)===String(H), name+" power layers "+counts);
    // Work in all copies of the truncated polynomial ring simultaneously.
    // Seed the module with a separate copy of the ideal in each relation row.
    const sub=new Map();
    for(let j=0;j<rows.length;j++) for(const [i,vec] of ideal) {
      sub.set(n*j+i,new Map([...vec].map(([k,p])=>[n*j+k,p])));
    }
    const base=sub.size;
    // Corrections for each generator run over all positive standard words.
    for (const v of [x,y,z]) for (const w of free.slice(1)) {
      const col=new Map();
      rows.forEach((row,j)=>{
        for(const [a,p] of row) if(exponent(a,v)&&index.has(a-v+w))
          add(col,n*j+index.get(a-v+w),mul(p,[BigInt(exponent(a,v))]));
      });
      insert(sub,col);
    }
    const rank=sub.size-base, jet=new Map();
    rows.forEach((row,j)=>{
      for (const [a,p] of row) if(index.has(a))
        add(jet,n*j+index.get(a),p.slice(1).map((t,i)=>t*BigInt(i+1)));
    });
    insert(sub,jet);
    const aug=sub.size-base;
    verify(aug===rank+Number(obstruct),name+" unexpected ranks "+rank+","+aug);
    results.push({name,H,rank,aug});
  }

  function B(t,s,r,v,expect=true) {
    test("B ("+t+","+s+")",[1,...rep(t,2),...rep(s,1)],
      [rel(z),rel(t*x+y),rel(2*y,-r*x-y,timesU(v*x))],expect);
  }
  function D3(k,p,expect) {
    test("D3 ("+k+","+p+")",[1,3,...rep(k-1,2)],
      [rel(2*y,-p*x),rel(x+z),rel(y+z,-k*x),rel(2*z,timesU((k-1)*x+y))],expect);
  }
  function D4(k,s,p) {
    const E=(k+s)*x,R=(k-1)*x+y;
    test("D4 ("+k+","+s+")",[1,3,...rep(k-1,2),...rep(s,1)],
      [rel(k*x+y),rel(x+z),rel(y+z,timesU(E)),
      p?rel(2*y,-p*x):rel(2*y,-R,-E),p?rel(2*z,-R,-E):rel(2*z,-R)],true);
  }
  B(4,5,3,6); B(3,4,2,5,false); D3(8,6,true); D4(4,5);
  test("E2 quartic",[1,3,5,7,9,3,2,1],[
    rel(2*z,-3*x-y,term(2*x+2*y,[1n,1n]),timesU(x+3*y)),
    ...Array.from({length:5},(_,i)=>rel(z+(4-i)*x+i*y)),
    ...Array.from({length:3},(_,i)=>rel((4-i)*x+(i+1)*y,-(3-i)*x-(i+2)*y)),
    rel(5*x+y),rel(7*y)],true);
  B(3,2,2,4); B(3,3,2,4); B(4,4,3,6);
  for (const e of [5,6]) test("C5 "+e,[1,2,...rep(e-1,3)],
    [rel(z),rel(3*y,term(4*x+y,u),6*x)],e===6);
  for (const s of [0,2,3,4]) test("C6 "+s,[1,2,3,2,2,...rep(s,1)],
    [rel(z),rel(4*x+y),s<3?rel(x+2*y,-4*x):rel(x+2*y,-3*x-y,-(3+s)*x),
     rel(3*y,timesU(s<3?3*x+y:(4+s)*x))],true);
  for (const e of [5,6,7]) test("C7 "+e,[1,2,3,2,...rep(e-3,1)],
    [rel(z),rel(3*x,timesU(e*y)),rel(2*x+y,-(e-1)*y),rel(x+3*y)],e===6);
  D3(4,3,false); D3(5,4,true); D3(6,5,false);
  D4(3,1,4); D4(4,1,5); D4(4,2,5); D4(4,3);
  test("D5 extra",[1,3,3,2,2,1,1,1],
    [rel(x+z,-7*y),rel(y+z),rel(2*x,2*z,timesU(7*y)),rel(x+4*y)],true);
  test("E5 frame",[1,3,4,3,3,2,1,1],
    [rel(x+y,-x-z),rel(y+z,-x-y),rel(x+y+z,-7*x,-5*y,timesU(4*z)),rel(6*y),rel(5*z)],true);
  test("F three rays",[1,3,3,3,3,2,1,1],
    [rel(2*z),rel(x+z,-5*y,x+4*y),rel(y+z,-4*x,3*x+y,timesU(6*x+y)),
     rel(2*x+y,-x-2*y),rel(5*x,-4*x-y),rel(6*y,-x-5*y),rel(z+2*x),rel(z+x+y),rel(z+2*y)],true);
  const m=[3*x+y,3*x+z,2*x+y+z,2*x+2*z,x+y+2*z,x+3*z,y+3*z];
  test("G conic",[1,3,5,7,3,3],
    [rel(x+z,-2*y),...m.slice(0,6).map((a,i)=>rel(a,-m[i+1],
      ...([2,3].includes(i)?[term(5*x,neg(i===2?one:u)),term(4*x+y,i===2?one:u)]:[])))],true);
  return results;
}

for (const {name,H,rank,aug} of wordCheck()) {
  console.log("("+name+", {"+H.join(", ")+"}, "+rank+", "+aug+", "+
              (rank===aug?"soluble":"obstructed")+")");
}
console.log("All actual-power and infinitesimal checks passed");
