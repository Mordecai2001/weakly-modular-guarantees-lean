import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedBox3
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileBox3 : Box :=
  ⟨8400, 12600, 16800, 17400, 14000, 2499147076974912000, ![box3_0, box3_1, box3_2, box3_3]⟩
theorem tileBox3_row0 : tileBox3.line 2 3 0 = true := by decide +kernel
theorem tileBox3_row1 : tileBox3.line 2 3 1 = true := by decide +kernel
theorem tileBox3_row2 : tileBox3.line 2 3 2 = true := by decide +kernel
theorem tileBox3_row3 : tileBox3.line 2 3 3 = true := by decide +kernel
theorem tileBox3_row4 : tileBox3.line 2 3 4 = true := by decide +kernel
theorem tileBox3_row5 : tileBox3.line 2 3 5 = true := by decide +kernel
theorem tileBox3_row6 : tileBox3.line 2 3 6 = true := by decide +kernel
theorem tileBox3_row7 : tileBox3.line 2 3 7 = true := by decide +kernel
theorem tileBox3_row8 : tileBox3.line 2 3 8 = true := by decide +kernel
theorem tileBox3_row9 : tileBox3.line 2 3 9 = true := by decide +kernel
theorem tileBox3_row10 : tileBox3.line 2 3 10 = true := by decide +kernel
theorem tileBox3_row11 : tileBox3.line 2 3 11 = true := by decide +kernel
theorem tileBox3_row12 : tileBox3.line 2 3 12 = true := by decide +kernel
theorem tileBox3_row13 : tileBox3.line 2 3 13 = true := by decide +kernel
theorem tileBox3_row14 : tileBox3.line 2 3 14 = true := by decide +kernel
theorem tileBox3_row15 : tileBox3.line 2 3 15 = true := by decide +kernel
theorem tileBox3_row16 : tileBox3.line 2 3 16 = true := by decide +kernel
theorem tileBox3_row17 : tileBox3.line 2 3 17 = true := by decide +kernel
theorem tileBox3_row18 : tileBox3.line 2 3 18 = true := by decide +kernel
theorem tileBox3_row19 : tileBox3.line 2 3 19 = true := by decide +kernel
theorem tileBox3_row20 : tileBox3.line 2 3 20 = true := by decide +kernel
theorem tileBox3_row21 : tileBox3.line 2 3 21 = true := by decide +kernel
theorem tileBox3_row22 : tileBox3.line 2 3 22 = true := by decide +kernel
theorem tileBox3_row23 : tileBox3.line 2 3 23 = true := by decide +kernel
theorem tileBox3_row24 : tileBox3.line 2 3 24 = true := by decide +kernel
theorem tileBox3_row25 : tileBox3.line 2 3 25 = true := by decide +kernel
theorem tileBox3_row26 : tileBox3.line 2 3 26 = true := by decide +kernel

theorem tileBox3_checked : tileBox3.checked 2 3 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 27 at hx
  interval_cases x
  · exact tileBox3_row0
  · exact tileBox3_row1
  · exact tileBox3_row2
  · exact tileBox3_row3
  · exact tileBox3_row4
  · exact tileBox3_row5
  · exact tileBox3_row6
  · exact tileBox3_row7
  · exact tileBox3_row8
  · exact tileBox3_row9
  · exact tileBox3_row10
  · exact tileBox3_row11
  · exact tileBox3_row12
  · exact tileBox3_row13
  · exact tileBox3_row14
  · exact tileBox3_row15
  · exact tileBox3_row16
  · exact tileBox3_row17
  · exact tileBox3_row18
  · exact tileBox3_row19
  · exact tileBox3_row20
  · exact tileBox3_row21
  · exact tileBox3_row22
  · exact tileBox3_row23
  · exact tileBox3_row24
  · exact tileBox3_row25
  · exact tileBox3_row26
end WeaklyModularCurvature.Triples
