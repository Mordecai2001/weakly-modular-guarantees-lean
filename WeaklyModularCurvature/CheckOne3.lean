import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedBox3
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileOne3 : Box :=
  ⟨8400, 8400, 17346, 17346, 14000, 309750, ![one3, one3, one3, one3]⟩
theorem tileOne3_row0 : tileOne3.line 1 3 0 = true := by decide +kernel
theorem tileOne3_row1 : tileOne3.line 1 3 1 = true := by decide +kernel
theorem tileOne3_row2 : tileOne3.line 1 3 2 = true := by decide +kernel
theorem tileOne3_row3 : tileOne3.line 1 3 3 = true := by decide +kernel
theorem tileOne3_row4 : tileOne3.line 1 3 4 = true := by decide +kernel
theorem tileOne3_row5 : tileOne3.line 1 3 5 = true := by decide +kernel
theorem tileOne3_row6 : tileOne3.line 1 3 6 = true := by decide +kernel
theorem tileOne3_row7 : tileOne3.line 1 3 7 = true := by decide +kernel

theorem tileOne3_checked : tileOne3.checked 1 3 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 8 at hx
  interval_cases x
  · exact tileOne3_row0
  · exact tileOne3_row1
  · exact tileOne3_row2
  · exact tileOne3_row3
  · exact tileOne3_row4
  · exact tileOne3_row5
  · exact tileOne3_row6
  · exact tileOne3_row7

def tileOne3B : Box :=
  ⟨8400, 8400, 17400, 17400, 13650, 5454900, ![one3b, one3b, one3b, one3b]⟩
theorem tileOne3B_row0 : tileOne3B.line 1 3 0 = true := by decide +kernel
theorem tileOne3B_row1 : tileOne3B.line 1 3 1 = true := by decide +kernel
theorem tileOne3B_row2 : tileOne3B.line 1 3 2 = true := by decide +kernel
theorem tileOne3B_row3 : tileOne3B.line 1 3 3 = true := by decide +kernel
theorem tileOne3B_row4 : tileOne3B.line 1 3 4 = true := by decide +kernel
theorem tileOne3B_row5 : tileOne3B.line 1 3 5 = true := by decide +kernel
theorem tileOne3B_row6 : tileOne3B.line 1 3 6 = true := by decide +kernel
theorem tileOne3B_row7 : tileOne3B.line 1 3 7 = true := by decide +kernel

theorem tileOne3B_checked : tileOne3B.checked 1 3 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 8 at hx
  interval_cases x
  · exact tileOne3B_row0
  · exact tileOne3B_row1
  · exact tileOne3B_row2
  · exact tileOne3B_row3
  · exact tileOne3B_row4
  · exact tileOne3B_row5
  · exact tileOne3B_row6
  · exact tileOne3B_row7
end WeaklyModularCurvature.Triples
