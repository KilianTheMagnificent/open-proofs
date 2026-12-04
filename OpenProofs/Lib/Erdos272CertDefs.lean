import Mathlib.Data.Nat.Basic

/-! Exact natural-number certificate definitions, Part 8 arithmetic, and tree checker for Erdős 272. -/

section

/- Exact nonnegative fractions and the box geometry for the six interval trees. -/

namespace OpenProofs.Lib.Erdos272CertDefs

/-- A unit common to the dyadic endpoints and the small fixed divisors.
    A fraction that falls between units keeps its denominator. -/
def certUnit272 : Nat := 2^100 * 232792560^3 * 10000^2

structure CertFrac272 where
  tickNumer272 : Nat
  tickDenom272 : Nat
  deriving Inhabited

abbrev CF272 := CertFrac272

def tickRatio272 (n d : Nat) : CF272 :=
  if d == 1 then ⟨n,1⟩
  else if n % d == 0 && 0 < d then ⟨n / d,1⟩ else ⟨n,d⟩

def ratio272 (n d : Nat) := tickRatio272 (n * certUnit272) d

def plus272 (x y : CF272) : CF272 :=
  if x.tickDenom272 == y.tickDenom272 then ⟨x.tickNumer272+y.tickNumer272,x.tickDenom272⟩
  else tickRatio272 (x.tickNumer272*y.tickDenom272+y.tickNumer272*x.tickDenom272)
    (x.tickDenom272*y.tickDenom272)

def diff272 (x y : CF272) : CF272 :=
  if x.tickDenom272 == y.tickDenom272 then ⟨x.tickNumer272-y.tickNumer272,x.tickDenom272⟩
  else tickRatio272 (x.tickNumer272*y.tickDenom272-y.tickNumer272*x.tickDenom272)
    (x.tickDenom272*y.tickDenom272)

def mul272 (x y : CF272) : CF272 :=
  tickRatio272 (x.tickNumer272*y.tickNumer272) (certUnit272*x.tickDenom272*y.tickDenom272)

def div272 (x y : CF272) : CF272 :=
  tickRatio272 (certUnit272*x.tickNumer272*y.tickDenom272) (x.tickDenom272*y.tickNumer272)

def over272 (x : CF272) (d : Nat) : CF272 := tickRatio272 x.tickNumer272 (x.tickDenom272*d)
def scale272 (k : Nat) (x : CF272) : CF272 := ⟨k*x.tickNumer272,x.tickDenom272⟩
def sq272 (x : CF272) := mul272 x x
def le272 (x y : CF272) := Nat.ble (x.tickNumer272*y.tickDenom272) (y.tickNumer272*x.tickDenom272)
def lt272 (x y : CF272) := Nat.blt (x.tickNumer272*y.tickDenom272) (y.tickNumer272*x.tickDenom272)
def min272 (x y : CF272) := if le272 x y then x else y
def max272 (x y : CF272) := if le272 x y then y else x
def zero272 : CF272 := ⟨0,1⟩
def one272 : CF272 := ⟨certUnit272,1⟩
def half272 : CF272 := ratio272 1 2

def cap272 (l m : CF272) :=
  if le272 m l then zero272
  else if le272 m (scale272 2 l) then over272 (sq272 (diff272 m l)) 2
  else over272 (diff272 (sq272 m) (scale272 2 (sq272 l))) 4

def rect272 (x y m : CF272) :=
  let a := min272 x m
  let b := min272 y m
  diff272 (mul272 a b) (over272 (sq272 (diff272 (plus272 a b) m)) 2)

/-- Lower and upper endpoints, in units of the fixed grid. -/
structure CertRange272 where
  lowTick272 : Nat
  highTick272 : Nat
  deriving Inhabited

structure CertBox272 where
  len272 : CertRange272
  theta272 : CertRange272
  xaxis272 : CertRange272
  yaxis272 : CertRange272
  zaxis272 : CertRange272
  lifted272 : Bool
  deriving Inhabited

def rootBox272 (br : Nat) : CertBox272 :=
  let D := certUnit272
  let l := 23*D/256
  let xy := if br%2 == 1 then D else 0
  ⟨⟨l,if br/2 == 1 then 43*D/128 else D/2⟩,
    ⟨0,if br/2 == 2 then D-2*l else D⟩,⟨0,xy⟩,⟨0,xy⟩,⟨0,0⟩,false⟩

def restrict272 (r : CertRange272) (h : Nat) : CertRange272 := ⟨r.lowTick272,min r.highTick272 h⟩

def emptyBox272 (br : Nat) (b : CertBox272) : Bool :=
  let D := certUnit272
  let l := b.len272.lowTick272
  let t := b.theta272.lowTick272
  let x := b.xaxis272.lowTick272
  let y := b.yaxis272.lowTick272
  (br%2 == 1 && (D < t+x+y || D < l+t+x || D < l+t+y)) ||
    (br/2 == 2 && D < 2*l+t) || (b.lifted272 && D < 2*l+t+2*b.zaxis272.lowTick272)

def clipBox272 (br : Nat) (b : CertBox272) : CertBox272 :=
  let D := certUnit272
  let l := b.len272.lowTick272
  let t := b.theta272.lowTick272
  let x := b.xaxis272.lowTick272
  let y := b.yaxis272.lowTick272
  let z := b.zaxis272.lowTick272
  let c := if br%2 == 1 then { b with
    len272 := restrict272 b.len272 (D-t-max x y)
    theta272 := restrict272 b.theta272 (min (D-x-y) (D-l-max x y))
    xaxis272 := restrict272 b.xaxis272 (min (D-t-y) (D-l-t))
    yaxis272 := restrict272 b.yaxis272 (min (D-t-x) (D-l-t)) } else b
  if br/2 == 2 then { c with
    len272 := restrict272 c.len272 ((D-t-2*z+1)/2)
    theta272 := restrict272 c.theta272 (D-2*l-2*z)
    zaxis272 := restrict272 c.zaxis272 ((D-2*l-t+1)/2) } else c

def cutAxis272 (r : CertRange272) (hi : Bool) : CertRange272 :=
  let m := (r.lowTick272+r.highTick272)/2
  if hi then ⟨m,r.highTick272⟩ else ⟨r.lowTick272,m⟩

def cutBox272 (b : CertBox272) (axis : Nat) (hi : Bool) : CertBox272 :=
  match axis with
  | 0 => { b with len272 := cutAxis272 b.len272 hi }
  | 1 => { b with theta272 := cutAxis272 b.theta272 hi }
  | 2 => { b with xaxis272 := cutAxis272 b.xaxis272 hi }
  | 3 => { b with yaxis272 := cutAxis272 b.yaxis272 hi }
  | _ => { b with zaxis272 := cutAxis272 b.zaxis272 hi }

def liftBox272 (b : CertBox272) : CertBox272 :=
  { b with lifted272 := true, zaxis272 := ⟨0,(certUnit272-b.theta272.lowTick272+1)/2-b.len272.lowTick272⟩ }

end OpenProofs.Lib.Erdos272CertDefs

end

section

/- The score tests used by the six trees. Quantities are represented as exact fractions. -/

open OpenProofs.Lib.Erdos272CertDefs

namespace OpenProofs.Lib.Erdos272Part8

structure LeafParam272 where
  lenLo272 : CF272
  lenHi272 : CF272
  tLo272 : CF272
  tHi272 : CF272
  xLo272 : CF272
  xHi272 : CF272
  yLo272 : CF272
  yHi272 : CF272
  zLo272 : CF272
  zHi272 : CF272

def boxParam272 (b : CertBox272) : LeafParam272 :=
  let lo (r : CertRange272) : CF272 := ⟨r.lowTick272,1⟩
  let hi (r : CertRange272) : CF272 := ⟨r.highTick272,1⟩
  ⟨lo b.len272,hi b.len272,lo b.theta272,hi b.theta272,lo b.xaxis272,hi b.xaxis272,
   lo b.yaxis272,hi b.yaxis272,lo b.zaxis272,hi b.zaxis272⟩

def sLo272 (p : LeafParam272) := max272 p.xLo272 (scale272 2 p.zLo272)
def rHi272 (p : LeafParam272) := diff272 one272 p.tLo272
def rLo272 (p : LeafParam272) := diff272 one272 p.tHi272

def firstCap272 (br : Nat) (p : LeafParam272) :=
  if br%2 == 0 then zero272 else
  let R := rHi272 p
  let m := diff272 R p.lenLo272
  let q := rect272 p.xHi272 p.yHi272 m
  if br == 5 && lt272 R (plus272 p.xHi272 p.yHi272) then
    let x := min272 p.xHi272 (max272 (diff272 R p.yHi272) (over272 R 2))
    min272 q (rect272 x (diff272 R x) m)
  else q

def secondCap272 (br : Nat) (lifted : Bool) (p : LeafParam272) :=
  if br/2 == 0 then cap272 p.lenLo272 half272
  else if br/2 == 1 then zero272
  else
    let R := over272 (rHi272 p) 2
    let q := cap272 p.lenLo272 R
    if lifted then min272 q (rect272 p.zHi272 (diff272 R (max272 p.lenLo272 p.zLo272))
                                          (diff272 R p.lenLo272)) else q

def starCap272 (br : Nat) (p : LeafParam272) :=
  let m := diff272 one272 (sLo272 p)
  if br == 5 then
    let u := min272 p.tHi272 (max272 p.tLo272 (over272 m 2))
    mul272 u (diff272 m u)
  else mul272 p.tHi272 (diff272 (rHi272 p) (sLo272 p))

def jointLength272 (p : LeafParam272) (d : Nat) :=
  let m := ratio272 1 d
  let u := over272 (sLo272 p) d
  let joint (v : CF272) := plus272 (cap272 v m) (over272 (sq272 (diff272 v u)) 2)
  max272 (joint p.lenLo272) (joint p.lenHi272)

def lowSteps272 (br : Nat) (p : LeafParam272) (h q q₂ : CF272) :=
  if br != 5 then plus272 (plus272 q q₂) (if br/2 == 0 then h else plus272 h (over272 h 4))
  else
    let s := sLo272 p
    let x := min272 p.xHi272 s
    let m := diff272 (rHi272 p) p.lenLo272
    let u := if le272 p.tLo272 (min272 p.yHi272 m) then
      min272 p.xHi272 (max272 x (diff272 m p.tLo272)) else x
    let coarse := plus272 (plus272 h (rect272 x p.yHi272 m))
      (mul272 (diff272 p.yHi272 p.tLo272) (diff272 p.xHi272 s))
    let fine := diff272 (plus272 h (rect272 u p.yHi272 m)) (mul272 p.tLo272 (diff272 u s))
    let a₁ := min272 (min272 (ratio272 1 4) (plus272 h q)) (min272 coarse fine)
    let a₂ := min272 (ratio272 1 16) (plus272 (over272 h 4) q₂)
    plus272 (min272 a₁ (jointLength272 p 1)) (min272 a₂ (jointLength272 p 2))

def allArea272 (br : Nat) (p : LeafParam272) (q q₂ : CF272) :=
  let h := starCap272 br p
  let R := rHi272 p
  let md := if br/2 == 2 || br%2 == 1 then R else max272 R p.tHi272
  let term (d : Nat) :=
    let c := cap272 p.lenLo272 (ratio272 1 d)
    let a := if br/2 == 0 && d%2 == 0 then c else
      max272 c (plus272 (over272 h (d*d)) (cap272 p.lenLo272 (over272 md d)))
    if br == 5 then min272 (min272 a (jointLength272 p d)) (ratio272 1 (4*d*d)) else a
  let total := (List.range 9).foldl (fun v i => plus272 v (term (i+3))) (lowSteps272 br p h q q₂)
  min272 (ratio272 17841899491456177 43353900793082880)
    (plus272 total (over272 h (if br/2 == 0 then 22 else 11)))

def offArea272 (p : LeafParam272) (q q₂ : CF272) :=
  (List.range 9).foldl (fun v i => plus272 v (cap272 p.lenLo272 (ratio272 1 (i+3)))) (plus272 q q₂)

structure Triple272 where
  leftVal272 : CF272
  rightVal272 : CF272
  crossVal272 : CF272

def single272 (p : LeafParam272) (m : CF272) : Triple272 :=
  ⟨over272 (sq272 p.tLo272) 2,over272 (sq272 m) 2,mul272 p.tLo272 m⟩

def killGeneral272 (br : Nat) (p : LeafParam272) (q : CF272) : Triple272 :=
  let C := br/2 == 1
  let B := br/2 == 2
  let a := if C then ratio272 5 9 else ratio272 3 4
  let b := if C then ratio272 4 9 else ratio272 1 4
  let r := rLo272 p
  let t := p.tLo272
  let xy := plus272 p.xLo272 p.yLo272
  let bw := single272 p (plus272 (over272 r 2) p.zLo272)
  let left := over272 (sq272 t) 2
  let right := plus272 (mul272 a (plus272 q (over272 (plus272 (sq272 p.xLo272) (sq272 p.yLo272)) 2)))
                     (mul272 b (over272 (sq272 r) 2))
  let cross := mul272 t (if B then over272 (plus272 r xy) 2 else plus272 (mul272 b r) (mul272 a xy))
  ⟨if br%2 == 1 || B then left else mul272 b left,
   if B then max272 right bw.rightVal272 else right,
   if B then max272 cross bw.crossVal272 else cross⟩

structure Weights272 where
  bounds272 : Triple272
  valid272 : Bool

def weights272 (br rid : Nat) (p : LeafParam272) : Weights272 :=
  let A := br/2 == 0
  let f := ratio272 (if A then 3992 else 2995) 10000
  let g := ratio272 (if A then 4182 else 3136) 10000
  let b := ratio272 (if A then 8362 else 6271) 10000
  let R := rHi272 p
  let shift := if R.tickNumer272 == 0 then one272 else diff272 one272 (div272 (sLo272 p) R)
  let a := mul272 (ratio272 (if A then 1972 else 4007) 10000) shift
  let t : Triple272 := match rid with
    | 0 =>
      let w := div272 (diff272 (scale272 2 f) a) (plus272 (scale272 2 g) b)
      ⟨w,w,w⟩
    | 1 =>
      let w := div272 (diff272 f (over272 a 2)) g
      ⟨w,w,zero272⟩
    | 2 => ⟨zero272,div272 (diff272 f (div272 (sq272 a) (scale272 4 f))) g,zero272⟩
    | 4 => ⟨half272,half272,div272 (diff272 (scale272 2 f) (plus272 g a)) b⟩
    | _ =>
      let v := if rid == 3 then half272 else if rid == 5 then ratio272 3 5 else ratio272 7 10
      let den := scale272 4 (diff272 f (mul272 v g))
      ⟨div272 (diff272 f (div272 (sq272 a) den)) g,v,zero272⟩
  let u := mul272 t.leftVal272 g
  let v := mul272 t.rightVal272 g
  let ok (x : CF272) := 0 < x.tickDenom272 && le272 x one272
  let valid := rid ≤ 6 && ok t.leftVal272 && ok t.rightVal272 && ok t.crossVal272 &&
    le272 u f && le272 v f && le272 (sq272 (plus272 a (mul272 t.crossVal272 b)))
      (scale272 4 (mul272 (diff272 f u) (diff272 f v)))
  ⟨t,valid⟩

inductive LeafRule272 where
  | shortestDirect272
  | shortestSurplus272
  | allKilled272 (rid : Nat)
  | combined272 (rid selected tauKey : Nat)

/-- In the mixed rules the two lower bounds on killed pairs may overlap. -/
def mixLoss272 (w base sp tau : CF272) :=
  let lo := min272 (over272 tau 2) w
  let hi := min272 (diff272 one272 (over272 tau 2)) w
  plus272 (mul272 lo (diff272 base sp)) (mul272 hi sp)

structure ScoreTerms272 where
  sideCondition272 : Bool
  areaTerm272 : CF272
  lossTerm272 : CF272

def scoreTerms272 (br : Nat) (box : CertBox272) (rule : LeafRule272) : ScoreTerms272 :=
  let p := boxParam272 box
  let q := firstCap272 br p
  let q₂ := secondCap272 br box.lifted272 p
  let shortest := over272 (sq272 (diff272 one272 p.lenHi272)) 2
  match rule with
  | .shortestDirect272 => ScoreTerms272.mk true (allArea272 br p q q₂) shortest
  | .shortestSurplus272 =>
    let w := weights272 br 0 p
    ScoreTerms272.mk w.valid272 (offArea272 p q q₂) (mul272 w.bounds272.leftVal272 shortest)
  | .allKilled272 rid =>
    let w := weights272 br rid p
    let k := killGeneral272 br p q
    let loss (u e : CF272) := mul272 (min272 half272 u) e
    ScoreTerms272.mk w.valid272 (offArea272 p q q₂)
      (plus272 (plus272 (loss w.bounds272.leftVal272 k.leftVal272) (loss w.bounds272.rightVal272 k.rightVal272))
        (loss w.bounds272.crossVal272 k.crossVal272))
  | .combined272 rid selected tauKey =>
    let w := weights272 br rid p
    let k := killGeneral272 br p q
    let B := br/2 == 2
    let sp := if B && selected == 0 then single272 p (plus272 (over272 (rLo272 p) 2) p.zLo272)
              else single272 p (max272 p.xLo272 p.yLo272)
    let tau := if tauKey == 0 then zero272 else if tauKey == 1 then half272 else ratio272 17 20
    let loss (u e s : CF272) := mixLoss272 u e s tau
    let legal := (B && selected == 0) || (br%2 == 1 && selected == (if B then 1 else 0))
    ScoreTerms272.mk (legal && tauKey ≤ 2 && w.valid272) (offArea272 p q q₂)
      (plus272 (plus272 (loss w.bounds272.leftVal272 k.leftVal272 sp.leftVal272)
        (loss w.bounds272.rightVal272 k.rightVal272 sp.rightVal272))
        (loss w.bounds272.crossVal272 k.crossVal272 sp.crossVal272))

def leafOK272 (br : Nat) (box : CertBox272) (rule : LeafRule272) : Bool :=
  let s := scoreTerms272 br box rule
  let target := ratio272 (if br == 5 then 499 else 498) 1000
  s.sideCondition272 && 0 < s.areaTerm272.tickDenom272 && 0 < s.lossTerm272.tickDenom272 &&
    lt272 (plus272 half272 s.areaTerm272) (plus272 target s.lossTerm272)

end OpenProofs.Lib.Erdos272Part8

end

section

/- Certificate trees use the computed child boxes on both sides of every cut. -/

open OpenProofs.Lib.Erdos272CertDefs OpenProofs.Lib.Erdos272Part8

namespace OpenProofs.Lib.Erdos272CertTrees

inductive CertTree272 where
  | endLeaf272 (rule : LeafRule272)
  | voidLeaf272
  | splitNode272 (axis : Nat) (hi lo : CertTree272)
  | liftNode272 (child : CertTree272)

noncomputable def checkTree272 (br : Nat) (tree : CertTree272) : CertBox272 → Bool :=
  CertTree272.rec
    (fun rule b => leafOK272 br (clipBox272 br b) rule)
    (fun b => emptyBox272 br b)
    (fun axis _ _ hi lo b =>
      let c := clipBox272 br b
      axis < (if b.lifted272 then 5 else 4) &&
      hi (cutBox272 c axis true) && lo (cutBox272 c axis false))
    (fun _ child b =>
      br/2 == 2 && !b.lifted272 && child (liftBox272 (clipBox272 br b)))
    tree

inductive Covered272 (br : Nat) : CertBox272 → Prop where
  | byTree272 (b : CertBox272) (t : CertTree272) (h : checkTree272 br t b = true) :
      Covered272 br b
  | bySplit272 (b : CertBox272) (axis : Nat) (valid : axis < (if b.lifted272 then 5 else 4))
      (hi : Covered272 br (cutBox272 (clipBox272 br b) axis true))
      (lo : Covered272 br (cutBox272 (clipBox272 br b) axis false)) : Covered272 br b
  | byLift272 (b : CertBox272) (valid : br/2 = 2 ∧ b.lifted272 = false)
      (child : Covered272 br (liftBox272 (clipBox272 br b))) : Covered272 br b

end OpenProofs.Lib.Erdos272CertTrees

end
