import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedLower3
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileLower3 : Box :=
  ⟨8400, 10500, 15750, 16800, 14000, 913475097600000, ![lower3_0, lower3_1, lower3_2, lower3_3]⟩
theorem tileLower3_row0 : tileLower3.line 2 3 0 = true := by decide +kernel
theorem tileLower3_row1 : tileLower3.line 2 3 1 = true := by decide +kernel
theorem tileLower3_row2 : tileLower3.line 2 3 2 = true := by decide +kernel
theorem tileLower3_row3 : tileLower3.line 2 3 3 = true := by decide +kernel
theorem tileLower3_row4 : tileLower3.line 2 3 4 = true := by decide +kernel
theorem tileLower3_row5 : tileLower3.line 2 3 5 = true := by decide +kernel
theorem tileLower3_row6 : tileLower3.line 2 3 6 = true := by decide +kernel
theorem tileLower3_row7 : tileLower3.line 2 3 7 = true := by decide +kernel
theorem tileLower3_row8 : tileLower3.line 2 3 8 = true := by decide +kernel
theorem tileLower3_row9 : tileLower3.line 2 3 9 = true := by decide +kernel
theorem tileLower3_row10 : tileLower3.line 2 3 10 = true := by decide +kernel
theorem tileLower3_row11 : tileLower3.line 2 3 11 = true := by decide +kernel
theorem tileLower3_row12 : tileLower3.line 2 3 12 = true := by decide +kernel
theorem tileLower3_row13 : tileLower3.line 2 3 13 = true := by decide +kernel
theorem tileLower3_row14 : tileLower3.line 2 3 14 = true := by decide +kernel
theorem tileLower3_row15 : tileLower3.line 2 3 15 = true := by decide +kernel
theorem tileLower3_row16 : tileLower3.line 2 3 16 = true := by decide +kernel
theorem tileLower3_row17 : tileLower3.line 2 3 17 = true := by decide +kernel
theorem tileLower3_row18 : tileLower3.line 2 3 18 = true := by decide +kernel
theorem tileLower3_row19 : tileLower3.line 2 3 19 = true := by decide +kernel
theorem tileLower3_row20 : tileLower3.line 2 3 20 = true := by decide +kernel
theorem tileLower3_row21 : tileLower3.line 2 3 21 = true := by decide +kernel
theorem tileLower3_row22 : tileLower3.line 2 3 22 = true := by decide +kernel
theorem tileLower3_row23 : tileLower3.line 2 3 23 = true := by decide +kernel
theorem tileLower3_row24 : tileLower3.line 2 3 24 = true := by decide +kernel
theorem tileLower3_row25 : tileLower3.line 2 3 25 = true := by decide +kernel
theorem tileLower3_row26 : tileLower3.line 2 3 26 = true := by decide +kernel

theorem tileLower3_checked : tileLower3.checked 2 3 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 27 at hx
  interval_cases x
  · exact tileLower3_row0
  · exact tileLower3_row1
  · exact tileLower3_row2
  · exact tileLower3_row3
  · exact tileLower3_row4
  · exact tileLower3_row5
  · exact tileLower3_row6
  · exact tileLower3_row7
  · exact tileLower3_row8
  · exact tileLower3_row9
  · exact tileLower3_row10
  · exact tileLower3_row11
  · exact tileLower3_row12
  · exact tileLower3_row13
  · exact tileLower3_row14
  · exact tileLower3_row15
  · exact tileLower3_row16
  · exact tileLower3_row17
  · exact tileLower3_row18
  · exact tileLower3_row19
  · exact tileLower3_row20
  · exact tileLower3_row21
  · exact tileLower3_row22
  · exact tileLower3_row23
  · exact tileLower3_row24
  · exact tileLower3_row25
  · exact tileLower3_row26
end WeaklyModularCurvature.Triples
