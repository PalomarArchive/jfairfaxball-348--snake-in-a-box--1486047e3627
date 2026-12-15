module

public import Snake240Arithmetic

public section
namespace Snake240

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem degree5_b_1_1_1 : batchOK 5 [1,1,1] 2 1 = true := by decide +kernel

theorem degree5_b_1_1_2 : batchOK 5 [1,1,2] 2 2 = true := by decide +kernel

theorem degree5_b_1_1_3 : batchOK 5 [1,1,3] 2 3 = true := by decide +kernel

theorem degree5_b_1_1_4 : batchOK 5 [1,1,4] 2 4 = true := by decide +kernel

theorem degree5_b_1_1_5 : batchOK 5 [1,1,5] 2 5 = true := by decide +kernel

theorem degree5_b_1_1_6 : batchOK 5 [1,1,6] 2 6 = true := by decide +kernel

theorem degree5_b_1_1_7 : batchOK 5 [1,1,7] 2 7 = true := by decide +kernel

theorem degree5_b_1_1_8 : batchOK 5 [1,1,8] 2 8 = true := by decide +kernel

theorem degree5_b_1_1_9 : batchOK 5 [1,1,9] 2 9 = true := by decide +kernel

theorem degree5_b_1_1 : batchOK 5 [1,1] 3 1 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_1_1_1
  · exact degree5_b_1_1_2
  · exact degree5_b_1_1_3
  · exact degree5_b_1_1_4
  · exact degree5_b_1_1_5
  · exact degree5_b_1_1_6
  · exact degree5_b_1_1_7
  · exact degree5_b_1_1_8
  · exact degree5_b_1_1_9

theorem degree5_b_1_2_2 : batchOK 5 [1,2,2] 2 2 = true := by decide +kernel

theorem degree5_b_1_2_3 : batchOK 5 [1,2,3] 2 3 = true := by decide +kernel

theorem degree5_b_1_2_4 : batchOK 5 [1,2,4] 2 4 = true := by decide +kernel

theorem degree5_b_1_2_5 : batchOK 5 [1,2,5] 2 5 = true := by decide +kernel

theorem degree5_b_1_2_6 : batchOK 5 [1,2,6] 2 6 = true := by decide +kernel

theorem degree5_b_1_2_7 : batchOK 5 [1,2,7] 2 7 = true := by decide +kernel

theorem degree5_b_1_2_8 : batchOK 5 [1,2,8] 2 8 = true := by decide +kernel

theorem degree5_b_1_2_9 : batchOK 5 [1,2,9] 2 9 = true := by decide +kernel

theorem degree5_b_1_2 : batchOK 5 [1,2] 3 2 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_1_2_2
  · exact degree5_b_1_2_3
  · exact degree5_b_1_2_4
  · exact degree5_b_1_2_5
  · exact degree5_b_1_2_6
  · exact degree5_b_1_2_7
  · exact degree5_b_1_2_8
  · exact degree5_b_1_2_9

theorem degree5_b_1_3_3 : batchOK 5 [1,3,3] 2 3 = true := by decide +kernel

theorem degree5_b_1_3_4 : batchOK 5 [1,3,4] 2 4 = true := by decide +kernel

theorem degree5_b_1_3_5 : batchOK 5 [1,3,5] 2 5 = true := by decide +kernel

theorem degree5_b_1_3_6 : batchOK 5 [1,3,6] 2 6 = true := by decide +kernel

theorem degree5_b_1_3_7 : batchOK 5 [1,3,7] 2 7 = true := by decide +kernel

theorem degree5_b_1_3_8 : batchOK 5 [1,3,8] 2 8 = true := by decide +kernel

theorem degree5_b_1_3_9 : batchOK 5 [1,3,9] 2 9 = true := by decide +kernel

theorem degree5_b_1_3 : batchOK 5 [1,3] 3 3 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_1_3_3
  · exact degree5_b_1_3_4
  · exact degree5_b_1_3_5
  · exact degree5_b_1_3_6
  · exact degree5_b_1_3_7
  · exact degree5_b_1_3_8
  · exact degree5_b_1_3_9

theorem degree5_b_1_4 : batchOK 5 [1,4] 3 4 = true := by decide +kernel

theorem degree5_b_1_5 : batchOK 5 [1,5] 3 5 = true := by decide +kernel

theorem degree5_b_1_6 : batchOK 5 [1,6] 3 6 = true := by decide +kernel

theorem degree5_b_1_7 : batchOK 5 [1,7] 3 7 = true := by decide +kernel

theorem degree5_b_1_8 : batchOK 5 [1,8] 3 8 = true := by decide +kernel

theorem degree5_b_1_9 : batchOK 5 [1,9] 3 9 = true := by decide +kernel

theorem degree5_b_1 : batchOK 5 [1] 4 1 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_1_1
  · exact degree5_b_1_2
  · exact degree5_b_1_3
  · exact degree5_b_1_4
  · exact degree5_b_1_5
  · exact degree5_b_1_6
  · exact degree5_b_1_7
  · exact degree5_b_1_8
  · exact degree5_b_1_9

theorem degree5_b_2_2_2 : batchOK 5 [2,2,2] 2 2 = true := by decide +kernel

theorem degree5_b_2_2_3 : batchOK 5 [2,2,3] 2 3 = true := by decide +kernel

theorem degree5_b_2_2_4 : batchOK 5 [2,2,4] 2 4 = true := by decide +kernel

theorem degree5_b_2_2_5 : batchOK 5 [2,2,5] 2 5 = true := by decide +kernel

theorem degree5_b_2_2_6 : batchOK 5 [2,2,6] 2 6 = true := by decide +kernel

theorem degree5_b_2_2_7 : batchOK 5 [2,2,7] 2 7 = true := by decide +kernel

theorem degree5_b_2_2_8 : batchOK 5 [2,2,8] 2 8 = true := by decide +kernel

theorem degree5_b_2_2_9 : batchOK 5 [2,2,9] 2 9 = true := by decide +kernel

theorem degree5_b_2_2 : batchOK 5 [2,2] 3 2 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_2_2_2
  · exact degree5_b_2_2_3
  · exact degree5_b_2_2_4
  · exact degree5_b_2_2_5
  · exact degree5_b_2_2_6
  · exact degree5_b_2_2_7
  · exact degree5_b_2_2_8
  · exact degree5_b_2_2_9

theorem degree5_b_2_3_3 : batchOK 5 [2,3,3] 2 3 = true := by decide +kernel

theorem degree5_b_2_3_4 : batchOK 5 [2,3,4] 2 4 = true := by decide +kernel

theorem degree5_b_2_3_5 : batchOK 5 [2,3,5] 2 5 = true := by decide +kernel

theorem degree5_b_2_3_6 : batchOK 5 [2,3,6] 2 6 = true := by decide +kernel

theorem degree5_b_2_3_7 : batchOK 5 [2,3,7] 2 7 = true := by decide +kernel

theorem degree5_b_2_3_8 : batchOK 5 [2,3,8] 2 8 = true := by decide +kernel

theorem degree5_b_2_3_9 : batchOK 5 [2,3,9] 2 9 = true := by decide +kernel

theorem degree5_b_2_3 : batchOK 5 [2,3] 3 3 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_2_3_3
  · exact degree5_b_2_3_4
  · exact degree5_b_2_3_5
  · exact degree5_b_2_3_6
  · exact degree5_b_2_3_7
  · exact degree5_b_2_3_8
  · exact degree5_b_2_3_9

theorem degree5_b_2_4 : batchOK 5 [2,4] 3 4 = true := by decide +kernel

theorem degree5_b_2_5 : batchOK 5 [2,5] 3 5 = true := by decide +kernel

theorem degree5_b_2_6 : batchOK 5 [2,6] 3 6 = true := by decide +kernel

theorem degree5_b_2_7 : batchOK 5 [2,7] 3 7 = true := by decide +kernel

theorem degree5_b_2_8 : batchOK 5 [2,8] 3 8 = true := by decide +kernel

theorem degree5_b_2_9 : batchOK 5 [2,9] 3 9 = true := by decide +kernel

theorem degree5_b_2 : batchOK 5 [2] 4 2 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_2_2
  · exact degree5_b_2_3
  · exact degree5_b_2_4
  · exact degree5_b_2_5
  · exact degree5_b_2_6
  · exact degree5_b_2_7
  · exact degree5_b_2_8
  · exact degree5_b_2_9

theorem degree5_b_3_3_3 : batchOK 5 [3,3,3] 2 3 = true := by decide +kernel

theorem degree5_b_3_3_4 : batchOK 5 [3,3,4] 2 4 = true := by decide +kernel

theorem degree5_b_3_3_5 : batchOK 5 [3,3,5] 2 5 = true := by decide +kernel

theorem degree5_b_3_3_6 : batchOK 5 [3,3,6] 2 6 = true := by decide +kernel

theorem degree5_b_3_3_7 : batchOK 5 [3,3,7] 2 7 = true := by decide +kernel

theorem degree5_b_3_3_8 : batchOK 5 [3,3,8] 2 8 = true := by decide +kernel

theorem degree5_b_3_3_9 : batchOK 5 [3,3,9] 2 9 = true := by decide +kernel

theorem degree5_b_3_3 : batchOK 5 [3,3] 3 3 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_3_3_3
  · exact degree5_b_3_3_4
  · exact degree5_b_3_3_5
  · exact degree5_b_3_3_6
  · exact degree5_b_3_3_7
  · exact degree5_b_3_3_8
  · exact degree5_b_3_3_9

theorem degree5_b_3_4 : batchOK 5 [3,4] 3 4 = true := by decide +kernel

theorem degree5_b_3_5 : batchOK 5 [3,5] 3 5 = true := by decide +kernel

theorem degree5_b_3_6 : batchOK 5 [3,6] 3 6 = true := by decide +kernel

theorem degree5_b_3_7 : batchOK 5 [3,7] 3 7 = true := by decide +kernel

theorem degree5_b_3_8 : batchOK 5 [3,8] 3 8 = true := by decide +kernel

theorem degree5_b_3_9 : batchOK 5 [3,9] 3 9 = true := by decide +kernel

theorem degree5_b_3 : batchOK 5 [3] 4 3 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_3_3
  · exact degree5_b_3_4
  · exact degree5_b_3_5
  · exact degree5_b_3_6
  · exact degree5_b_3_7
  · exact degree5_b_3_8
  · exact degree5_b_3_9

theorem degree5_b_4_4 : batchOK 5 [4,4] 3 4 = true := by decide +kernel

theorem degree5_b_4_5 : batchOK 5 [4,5] 3 5 = true := by decide +kernel

theorem degree5_b_4_6 : batchOK 5 [4,6] 3 6 = true := by decide +kernel

theorem degree5_b_4_7 : batchOK 5 [4,7] 3 7 = true := by decide +kernel

theorem degree5_b_4_8 : batchOK 5 [4,8] 3 8 = true := by decide +kernel

theorem degree5_b_4_9 : batchOK 5 [4,9] 3 9 = true := by decide +kernel

theorem degree5_b_4 : batchOK 5 [4] 4 4 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_4_4
  · exact degree5_b_4_5
  · exact degree5_b_4_6
  · exact degree5_b_4_7
  · exact degree5_b_4_8
  · exact degree5_b_4_9

theorem degree5_b_5_5 : batchOK 5 [5,5] 3 5 = true := by decide +kernel

theorem degree5_b_5_6 : batchOK 5 [5,6] 3 6 = true := by decide +kernel

theorem degree5_b_5_7 : batchOK 5 [5,7] 3 7 = true := by decide +kernel

theorem degree5_b_5_8 : batchOK 5 [5,8] 3 8 = true := by decide +kernel

theorem degree5_b_5_9 : batchOK 5 [5,9] 3 9 = true := by decide +kernel

theorem degree5_b_5 : batchOK 5 [5] 4 5 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_5_5
  · exact degree5_b_5_6
  · exact degree5_b_5_7
  · exact degree5_b_5_8
  · exact degree5_b_5_9

theorem degree5_b_6 : batchOK 5 [6] 4 6 = true := by decide +kernel

theorem degree5_b_7 : batchOK 5 [7] 4 7 = true := by decide +kernel

theorem degree5_b_8 : batchOK 5 [8] 4 8 = true := by decide +kernel

theorem degree5_b_9 : batchOK 5 [9] 4 9 = true := by decide +kernel

theorem degree5_b_root : batchOK 5 [] 5 1 = true := by
  apply batchStep
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree5_b_1
  · exact degree5_b_2
  · exact degree5_b_3
  · exact degree5_b_4
  · exact degree5_b_5
  · exact degree5_b_6
  · exact degree5_b_7
  · exact degree5_b_8
  · exact degree5_b_9

#print axioms degree5_b_root

end Snake240
