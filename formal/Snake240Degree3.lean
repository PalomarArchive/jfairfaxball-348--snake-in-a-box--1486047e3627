module

public import Snake240Arithmetic

public section
namespace Snake240

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem degree3_b_1 : batchOK 3 [1] 2 1 = true := by decide +kernel

theorem degree3_b_2 : batchOK 3 [2] 2 2 = true := by decide +kernel

theorem degree3_b_3 : batchOK 3 [3] 2 3 = true := by decide +kernel

theorem degree3_b_4 : batchOK 3 [4] 2 4 = true := by decide +kernel

theorem degree3_b_5 : batchOK 3 [5] 2 5 = true := by decide +kernel

theorem degree3_b_6 : batchOK 3 [6] 2 6 = true := by decide +kernel

theorem degree3_b_7 : batchOK 3 [7] 2 7 = true := by decide +kernel

theorem degree3_b_8 : batchOK 3 [8] 2 8 = true := by decide +kernel

theorem degree3_b_9 : batchOK 3 [9] 2 9 = true := by decide +kernel

theorem degree3_b_root : batchOK 3 [] 3 1 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree3_b_1
  · exact degree3_b_2
  · exact degree3_b_3
  · exact degree3_b_4
  · exact degree3_b_5
  · exact degree3_b_6
  · exact degree3_b_7
  · exact degree3_b_8
  · exact degree3_b_9

#print axioms degree3_b_root

end Snake240
