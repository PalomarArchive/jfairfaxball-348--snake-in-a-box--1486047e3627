module

public import Snake240Pilot
public import Snake240Degree3
public import Snake240Degree4
public import Snake240Degree5
public import Snake240Degree6
public import Snake240Degree7
public import Snake240Degree8
public import Snake240Degree9

public section
namespace Snake240

theorem rootBatch (r : Nat) (hr1 : 1 ≤ r) (hr9 : r ≤ 9) :
    batchOK r [] r 1 = true := by
  have hc : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pilotDegree1
  · exact pilotDegree2
  · exact degree3_b_root
  · exact degree4_b_root
  · exact degree5_b_root
  · exact degree6_b_root
  · exact degree7_b_root
  · exact degree8_b_root
  · exact degree9_b_root

theorem universal_gap (r : Nat) (K : List Nat) (e t : Int) (qn : Nat)
    (hr1 : 1 ≤ r) (hr9 : r ≤ 9)
    (hlen : K.length = r) (hs : SortedFrom 1 K)
    (he : e = 0 ∨ e = 1)
    (hq : qn < 9-r+(if r == 9 then 1 else 0))
    (hOK : localOK r K e (Int.ofNat qn) t = true)
    (ht : 2*t = 2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn) :
    0 ≤ gap r K e (Int.ofNat qn) t :=
  gap_of_root_batch r K e t qn (rootBatch r hr1 hr9) hlen hs he hq hOK ht

#print axioms rootBatch
#print axioms universal_gap
end Snake240
