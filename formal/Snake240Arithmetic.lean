module

public import Lean

@[expose] public section

/- S014: unchanged S013 formulae and finite enumeration; bounded proof bridges. No geometry claim. -/
namespace Snake240

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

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


/-- The recursively sorted list predicate used at the geometry interface. -/
def SortedFrom : Nat → List Nat → Prop
  | _, [] => True
  | low, k :: ks => low ≤ k ∧ k ≤ 9 ∧ SortedFrom k ks

theorem multisets_complete (low : Nat) (K : List Nat)
    (h : SortedFrom low K) : K ∈ multisets K.length low := by
  induction K generalizing low with
  | nil => simp [multisets]
  | cons k ks ih =>
    change low ≤ k ∧ k ≤ 9 ∧ SortedFrom k ks at h
    rcases h with ⟨hl, h9, hs⟩
    simp only [List.length_cons, multisets]
    apply List.mem_flatMap.mpr
    refine ⟨k-low, List.mem_range.mpr (by omega), ?_⟩
    have hk : low + (k-low) = k := by omega
    rw [hk]
    exact List.mem_map.mpr ⟨ks, ih k hs, rfl⟩

/-- Split the computation by an already selected sorted pre. -/
def batchOK (r : Nat) (pre : List Nat) (remaining low : Nat) : Bool :=
  (multisets remaining low).all (fun K =>
    (checks r (pre ++ K)).all (fun g => decide (0 ≤ g)))

theorem batchStep (r : Nat) (pre : List Nat) (remaining low : Nat)
    (h : ∀ i ∈ List.range (10-low),
      batchOK r (pre ++ [low+i]) remaining (low+i) = true) :
    batchOK r pre (remaining+1) low = true := by
  unfold batchOK
  apply List.all_eq_true.mpr
  intro K hK
  rw [multisets] at hK
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hK
  obtain ⟨ks, hks, hEq⟩ := List.mem_map.mp hm
  subst K
  have hb := h i hi
  unfold batchOK at hb
  have hval := List.all_eq_true.mp hb ks hks
  simpa only [List.append_assoc, List.singleton_append] using hval

/-- The enumeration includes every admissible integer tuple once its q
    is represented as a Nat and its sorted multiset is supplied. -/
theorem gap_mem_checks (r : Nat) (K : List Nat) (e t : Int) (qn : Nat)
    (he : e = 0 ∨ e = 1)
    (hq : qn < 9-r+(if r == 9 then 1 else 0))
    (hOK : localOK r K e (Int.ofNat qn) t = true)
    (ht : 2*t = 2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn) :
    gap r K e (Int.ofNat qn) t ∈ checks r K := by
  unfold checks
  apply List.mem_flatMap.mpr
  refine ⟨e, ?_, ?_⟩
  · rcases he with rfl | rfl <;> simp
  · apply List.mem_filterMap.mpr
    refine ⟨qn, List.mem_range.mpr hq, ?_⟩
    have hdiv : (2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)/2 = t := by omega
    have hmod : (2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)%2 = 0 := by omega
    change (if ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)%2 == 0) &&
        localOK r K e (Int.ofNat qn)
          ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
            +ks K-2*Int.ofNat qn)/2)
      then some (gap r K e (Int.ofNat qn)
          ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
            +ks K-2*Int.ofNat qn)/2)) else none) =
        some (gap r K e (Int.ofNat qn) t)
    rw [hdiv, hmod, hOK]
    rfl

/-- Semantic bridge: a successful root batch proves the local inequality
    for every sorted admissible profile, not just the Boolean result. -/
theorem gap_of_root_batch (r : Nat) (K : List Nat) (e t : Int) (qn : Nat)
    (hb : batchOK r [] r 1 = true)
    (hlen : K.length = r) (hs : SortedFrom 1 K)
    (he : e = 0 ∨ e = 1)
    (hq : qn < 9-r+(if r == 9 then 1 else 0))
    (hOK : localOK r K e (Int.ofNat qn) t = true)
    (ht : 2*t = 2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn) :
    0 ≤ gap r K e (Int.ofNat qn) t := by
  have hk := multisets_complete 1 K hs
  rw [hlen] at hk
  unfold batchOK at hb
  have ha := List.all_eq_true.mp hb K hk
  simp only [List.nil_append] at ha
  exact of_decide_eq_true (List.all_eq_true.mp ha _
    (gap_mem_checks r K e t qn he hq hOK ht))

theorem edge_antisymmetric (r k : Nat) : edge r k + edge k r = 0 := by
  have hm : min k r = min r k := Nat.min_comm k r
  have hx : max k r = max r k := Nat.max_comm k r
  by_cases h : r < k
  · have hn : ¬ k < r := by omega
    simp only [edge, ite_eq_left h, ite_eq_right hn]
    rw [hm, hx]
    omega
  · by_cases h' : k < r
    · simp only [edge, ite_eq_right h, ite_eq_left h']
      rw [hm, hx]
      omega
    · simp [edge, h, h']

theorem globalContradiction (closure score : Int)
    (hClosure : closure ≤ 2) (hScore : 5940 ≤ score)
    (hCertificate : score ≤ 220*closure) : False := by omega

#print axioms multisets_complete
#print axioms batchStep
#print axioms gap_mem_checks
#print axioms gap_of_root_batch
#print axioms edge_antisymmetric
#print axioms globalContradiction
end Snake240
