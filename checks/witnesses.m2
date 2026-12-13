-- Finite-type Hilbert functions, independent checks over QQ(U).
-- M2 --no-threads -q --silent --no-prompts --stop --no-debug \
--   -e 'pilotOnly=false; load "witnesses.m2"; exit 0'
-- Rows of the coefficient matrices are indexed by all words of
-- degree at most e. No mixed-degree ideal basis over QQ(U) is needed.
P0 = QQ[u,x,y,z];
K0 = frac QQ[U];
genericQ = map(K0,P0,{promote(U,K0),0,0,0});
radQ = ideal(x,y,z);
testQ = (label,h,rels,obstructed) -> (
    cutoff := #h;
    byDegree := apply(cutoff,d -> flatten entries gens(radQ^d));
    words := flatten byDegree;
    positive := drop(words,1);
    n := #words;
    assert(first words == 1 and n == binomial(cutoff+2,3));
    coefficientsQ := fs -> (
        pol := matrix {fs};
        (mon,cf) := coefficients(pol,Variables=>{x,y,z},Monomials=>words);
        assert(mon == matrix{words});
        assert((pol-mon*cf) % (radQ^cutoff) == 0);
        map(K0^n,K0^(#fs),entries genericQ(cf))
        );
    -- Multiply every relation by every word in the truncation.
    relMatrix := coefficientsQ flatten apply(rels,f -> apply(words,w -> w*f));
    lens := prepend(0,apply(toList(1..cutoff),j -> (
        dimj := binomial(j+2,3);
        dimj-rank (relMatrix^{0..dimj-1})
        )));
    observed := apply(cutoff,i -> lens#(i+1)-lens#i);
    if not (observed === h) then print(label,h,observed);
    assert(observed === h);
    -- The rows of proj span all functionals vanishing on the ideal.
    proj := transpose gens ker transpose relMatrix;
    assert(proj*relMatrix == 0 and rank proj + rank relMatrix == n);
    -- All positive lifts of every generator. The cutoff relations have
    -- zero variation modulo the cutoff and contribute no extra rows.
    blocks := apply(rels,f -> (
        jac := flatten apply({x,y,z},v -> apply(positive,w -> w*diff(v,f)));
        proj * coefficientsQ append(jac,diff(u,f))
        ));
    aug := fold((a,b) -> a || b,blocks);
    lhs := aug_{0..numcols aug-2};
    rk := rank lhs;
    ark := rank aug;
    print(label,observed,rk,ark,if ark>rk then "obstructed" else "soluble");
    assert(ark == rk + (if obstructed then 1 else 0));
    );
binaryQ = (t,s,r,v) -> testQ("B " | toString(t,s),
    join({1},toList(t:2),toList(s:1)),
    {z,x^t*y,y^2-x^r*y-u*x^v}, s < 2*t-2);
plateauQ = (k,p) -> testQ("D3 " | toString(k,p),
    join({1,3},toList((k-1):2)),
    {y^2-x^p,x*z,y*z-x^k,z^2-u*x^(k-1)*y}, 3*p == 2*k+2);
tailQ = (k,s) -> (
    e := k+s;
    p := if s==1 and k>=4 then 5 else s+3;
    h := join({1,3},toList((k-1):2),toList(s:1));
    top := x^e;
    endY := x^(k-1)*y;
    eqs := if s<k-1 then {y^2-x^p,z^2-endY-top} else {y^2-endY-top,z^2-endY};
    testQ("D4 " | toString(k,s),h,join({x^k*y,x*z,y*z-u*top},eqs),true);
    );
-- The pilot includes the largest variable count, highest cutoff,
-- most relations and both membership outcomes.
binaryQ(4,5,3,6);
binaryQ(3,4,2,5);
plateauQ(8,6);
tailQ(4,5);
cubQ = x*y*(x-y);
testQ("E2 quartic",{1,3,5,7,9,3,2,1},
    {z^2-cubQ*(x-u*y),z*x^4,z*x^3*y,z*x^2*y^2,z*x*y^3,z*y^4,
     cubQ*x^2,cubQ*x*y,cubQ*y^2,x^5*y,y^7},true);
if not pilotOnly then (
    binaryQ(3,2,2,4);
    binaryQ(3,3,2,4);
    binaryQ(4,4,3,6);
    scan({5,6},e -> testQ("C5 " | toString e,join({1,2},toList((e-1):3)),
        {z,y^3+u*x^4*y+x^6},e>=6));
    scan({0,2,3,4},s -> (
        e := 4+s;
        eqs := if s<3 then {x*y^2-x^4,y^3-u*x^3*y}
               else {x*y^2-x^3*y-x^(e-1),y^3-u*x^e};
        testQ("C6 " | toString s,join({1,2,3,2,2},toList(s:1)),
            join({z,x^4*y},eqs),true);
        ));
    scan({5,6,7},e -> testQ("C7 " | toString e,
        join({1,2,3,2},toList((e-3):1)),
        {z,x^3-u*y^e,x^2*y-y^(e-1),x*y^3},e==6));
    plateauQ(4,3);
    plateauQ(5,4);
    plateauQ(6,5);
    tailQ(3,1);
    tailQ(4,1);
    tailQ(4,2);
    tailQ(4,3);
    testQ("D5 extra",{1,3,3,2,2,1,1,1},
        {x*z-y^7,y*z,x^2+z^2-u*y^7,x*y^4},true);
    testQ("E5 frame",{1,3,4,3,3,2,1,1},
        {x*(y-z),y*(z-x),x*y*z-x^7-y^5-u*z^4,y^6,z^5},true);
    testQ("F three rays",{1,3,3,3,3,2,1,1},
        {z^2,z*x-y^4*(y-x),z*y-x^3*(x-y)-u*x^6*y,cubQ,
         x^4*(x-y),y^5*(y-x),z*x^2,z*x*y,z*y^2},true);
    monQ := {x^3*y,x^3*z,x^2*y*z,x^2*z^2,x*y*z^2,x*z^3,y*z^3};
    valsQ := {0,0,1,u,0,0};
    testQ("G conic",{1,3,5,7,3,3},
        prepend(x*z-y^2,apply(6,i -> monQ#i-monQ#(i+1)-valsQ#i*x^4*(x-y))),true);
    );
print "All actual-power and infinitesimal checks passed";
