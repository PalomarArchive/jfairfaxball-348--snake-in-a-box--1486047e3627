module

public import Lean

public section

/- S013: finite arithmetic component ONLY. No claim about geometry. -/
namespace Snake240

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def choose2 (n : Int) : Int := n * (n-1) / 2
def multisets : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | r+1, lo => (List.range (10-lo)).flatMap fun i =>
      let k := lo+i
      (multisets r k).map (fun ks => k :: ks)

def edge (r k : Nat) : Int :=
  let a := min r k
  let b := max r k
  let w : Int := match a,b with
    | 1,2 => 38 | 1,3 => -234 | 1,4 => -476 | 1,5 => 672 | 1,7 => 1578
    | 2,3 => -272 | 2,4 => -544 | 2,5 => -506
    | 3,4 => -272 | 3,5 => -544 | 3,6 => -506 | 3,7 => -468 | 3,8 => -800
    | 4,5 => -272 | 4,6 => -544 | 4,7 => -136 | 4,8 => -408
    | _,_ => 0
  if r < k then w else if k < r then -w else 0

def flag (b : Bool) : Int := if b then 1 else 0
def count (K : List Nat) (k : Nat) : Int := Int.ofNat (K.filter (· == k)).length
def lo (r k : Nat) : Int := max 0 (Int.ofNat r + Int.ofNat k - 10)
def hi (h : Int) (k : Nat) : Int := if k == 1 then 0 else min (h-1) (Int.ofNat k-1)
def ks (K : List Nat) : Int := (K.map Int.ofNat).sum
def localOK (r : Nat) (K : List Nat) (e q t : Int) : Bool :=
  let R := Int.ofNat r
  let h := R-count K 1
  let u := r == 2 && e == 0 && q == 1 && t == 1
  let z := r == 2 && e == 1 && q == 0 && t == 1
  !(r == 1 && K == [1]) &&
  decide (0 ≤ t ∧ t ≤ choose2 h) &&
  K.all (fun k => decide (lo r k ≤ hi h k)) &&
  decide ((K.map (lo r)).sum ≤ 2*t ∧ 2*t ≤ (K.map (hi h)).sum) &&
  (2*q == 2*(9-R)-e-R*(10-R)+ks K-2*t) &&
  !(r == 2 && e == 0 && q == 0) &&
  !(r == 2 && e == 1 && q == 0 && t == 0) &&
  (!u || K == [2,4] || K == [3,3]) &&
  (!z || K == [2,3])

def lower (r k : Nat) (K : List Nat) (t : Int) : Int :=
  let n := count K k
  let h := Int.ofNat r-count K 1
  let o := h-n
  if n == 0 || k == 1 then 0 else
    max (max 0 (t-choose2 o)) (max (2*t-o*(h-1)) (n*lo r k))

def upper (r k : Nat) (K : List Nat) (t : Int) : Int :=
  let n := count K k
  let h := Int.ofNat r-count K 1
  if n == 0 || k == 1 then 0 else
    min (min (2*t) (n*(h-1))) (min (n*(Int.ofNat k-1)) (t+choose2 n))

def cut (r a b : Nat) (K : List Nat) (t : Int) : Int :=
  (if r == a then lower r b K t else 0) -
  (if r == b then upper r a K t else 0)

def gap (r : Nat) (K : List Nat) (e q t : Int) : Int :=
  let R := Int.ofNat r
  let A := flag (r == 2 && e == 0 && q == 1 && t == 0)
  let u := flag (r == 2 && e == 0 && q == 1 && t == 1)
  let z := flag (r == 2 && e == 1 && q == 0 && t == 1)
  let b := u * flag (K == [3,3])
  let n2 := count K 2
  let n3 := count K 3
  let n4 := count K 4
  let G1 := b - (if r ≥ 7 then min t (n3/2) else 0)
  let G2 := z - (if r ≥ 8 then min t (min n2 (2*n3)) else 0)
  let G3 := 2*u+z - (if r ≥ 7 then min (2*t) (n2+n3+n4) else 0)
  let G4 := 4*b+z - (if r ≥ 7 then 2*n3 else 0)
  let G5 := (u+z)*flag (decide (n2 > 0)) - flag (r == 2 && t == 1 && decide (n2 > 0) && K.any (fun k => decide (k ≥ 7)))
  let m := if q == 0 then 9-R else max 0 (8-R-q)
  let cap : Int := if decide (r ≥ 4) && decide (r ≤ 6) then
    if m == 3 then 1 else if m == 4 then 2 else if m == 5 then 5 else 0
    else 0
  let pure := flag (r == 3 && e == 0 && q == 0 && t == 0)
  220*(pure-cap) - (6628-2136*R-1178*e-906*q+136*((R-2)*(R-3)-t)
    +(K.map (edge r)).sum-280*G1-272*G2-265*G3-70*G4-1450*A-323*G5
    -408*cut r 2 6 K t-160*cut r 3 2 K t-86*cut r 3 9 K t
    -33*cut r 7 5 K t-370*cut r 8 3 K t)

def checks (r : Nat) (K : List Nat) : List Int :=
  [0,1].flatMap fun e =>
    (List.range (9-r+ (if r == 9 then 1 else 0))).filterMap fun qn =>
      let q := Int.ofNat qn
      let R := Int.ofNat r
      let tt := 2*(9-R)-e-R*(10-R)+ks K-2*q
      let t := tt/2
      if tt % 2 == 0 && localOK r K e q t then some (gap r K e q t) else none

def rows (r : Nat) : List Int := (multisets r 1).flatMap (checks r)
def result (r : Nat) (expected : Nat) (minimum : Int) : Bool :=
  let xs := rows r
  xs.length == expected && xs.all (fun g => decide (minimum ≤ g)) && xs.contains minimum

-- Separate closed finite computations; no native_decide or added axioms.
theorem degree1 : result 1 7 0 = true := by decide +kernel
theorem degree2 : result 2 67 0 = true := by decide +kernel
theorem degree3 : result 3 334 0 = true := by decide +kernel
theorem degree4 : result 4 978 0 = true := by decide +kernel
theorem degree5 : result 5 2229 620 = true := by decide +kernel
theorem degree6 : result 6 4370 1300 = true := by decide +kernel
theorem degree7 : result 7 7300 0 = true := by decide +kernel
theorem degree8 : result 8 8383 0 = true := by decide +kernel
theorem degree9 : result 9 7786 1795 = true := by decide +kernel

theorem globalContradiction (closure score : Int)
    (hClosure : closure ≤ 2) (hScore : 5940 ≤ score)
    (hCertificate : score ≤ 220*closure) : False := by omega

#print axioms degree1
#print axioms degree2
#print axioms degree3
#print axioms degree4
#print axioms degree5
#print axioms degree6
#print axioms degree7
#print axioms degree8
#print axioms degree9
#print axioms globalContradiction
end Snake240
