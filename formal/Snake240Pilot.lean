module

public import Snake240Arithmetic

public section
namespace Snake240

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/- Pilot only: benchmark small prefix batches before the full proof tree. -/
theorem pilotDegree1 : batchOK 1 [] 1 1 = true := by decide +kernel
#print axioms pilotDegree1

theorem pilot2_1 : batchOK 2 [1] 1 1 = true := by decide +kernel
#print axioms pilot2_1
theorem pilot2_2 : batchOK 2 [2] 1 2 = true := by decide +kernel
#print axioms pilot2_2
theorem pilot2_3 : batchOK 2 [3] 1 3 = true := by decide +kernel
#print axioms pilot2_3
theorem pilot2_4 : batchOK 2 [4] 1 4 = true := by decide +kernel
#print axioms pilot2_4
theorem pilot2_5 : batchOK 2 [5] 1 5 = true := by decide +kernel
#print axioms pilot2_5
theorem pilot2_6 : batchOK 2 [6] 1 6 = true := by decide +kernel
#print axioms pilot2_6
theorem pilot2_7 : batchOK 2 [7] 1 7 = true := by decide +kernel
#print axioms pilot2_7
theorem pilot2_8 : batchOK 2 [8] 1 8 = true := by decide +kernel
#print axioms pilot2_8
theorem pilot2_9 : batchOK 2 [9] 1 9 = true := by decide +kernel
#print axioms pilot2_9

theorem pilotDegree2 : batchOK 2 [] 2 1 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pilot2_1
  · exact pilot2_2
  · exact pilot2_3
  · exact pilot2_4
  · exact pilot2_5
  · exact pilot2_6
  · exact pilot2_7
  · exact pilot2_8
  · exact pilot2_9
#print axioms pilotDegree2

-- High-degree pilot with a small suffix space, not all of degree nine.
theorem pilotDegree9Tail : batchOK 9 [7,7,7,7,7,7,7] 2 7 = true := by decide +kernel
#print axioms pilotDegree9Tail

end Snake240
