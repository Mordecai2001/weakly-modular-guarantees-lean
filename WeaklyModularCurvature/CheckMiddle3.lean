import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedMiddle3
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileMiddle3 : Box :=
  ⟨10500, 11550, 16275, 16800, 14000, 4117521796553088000, ![middle3_0, middle3_1, middle3_2, middle3_3]⟩
theorem tileMiddle3_row0 : tileMiddle3.line 2 3 0 = true := by decide +kernel
theorem tileMiddle3_row1 : tileMiddle3.line 2 3 1 = true := by decide +kernel
theorem tileMiddle3_row2 : tileMiddle3.line 2 3 2 = true := by decide +kernel
theorem tileMiddle3_row3 : tileMiddle3.line 2 3 3 = true := by decide +kernel
theorem tileMiddle3_row4 : tileMiddle3.line 2 3 4 = true := by decide +kernel
theorem tileMiddle3_row5 : tileMiddle3.line 2 3 5 = true := by decide +kernel
theorem tileMiddle3_row6 : tileMiddle3.line 2 3 6 = true := by decide +kernel
theorem tileMiddle3_row7 : tileMiddle3.line 2 3 7 = true := by decide +kernel
theorem tileMiddle3_row8 : tileMiddle3.line 2 3 8 = true := by decide +kernel
theorem tileMiddle3_row9 : tileMiddle3.line 2 3 9 = true := by decide +kernel
theorem tileMiddle3_row10 : tileMiddle3.line 2 3 10 = true := by decide +kernel
theorem tileMiddle3_row11 : tileMiddle3.line 2 3 11 = true := by decide +kernel
theorem tileMiddle3_row12 : tileMiddle3.line 2 3 12 = true := by decide +kernel
theorem tileMiddle3_row13 : tileMiddle3.line 2 3 13 = true := by decide +kernel
theorem tileMiddle3_row14 : tileMiddle3.line 2 3 14 = true := by decide +kernel
theorem tileMiddle3_row15 : tileMiddle3.line 2 3 15 = true := by decide +kernel
theorem tileMiddle3_row16 : tileMiddle3.line 2 3 16 = true := by decide +kernel
theorem tileMiddle3_row17 : tileMiddle3.line 2 3 17 = true := by decide +kernel
theorem tileMiddle3_row18 : tileMiddle3.line 2 3 18 = true := by decide +kernel
theorem tileMiddle3_row19 : tileMiddle3.line 2 3 19 = true := by decide +kernel
theorem tileMiddle3_row20 : tileMiddle3.line 2 3 20 = true := by decide +kernel
theorem tileMiddle3_row21 : tileMiddle3.line 2 3 21 = true := by decide +kernel
theorem tileMiddle3_row22 : tileMiddle3.line 2 3 22 = true := by decide +kernel
theorem tileMiddle3_row23 : tileMiddle3.line 2 3 23 = true := by decide +kernel
theorem tileMiddle3_row24 : tileMiddle3.line 2 3 24 = true := by decide +kernel
theorem tileMiddle3_row25 : tileMiddle3.line 2 3 25 = true := by decide +kernel
theorem tileMiddle3_row26 : tileMiddle3.line 2 3 26 = true := by decide +kernel

theorem tileMiddle3_checked : tileMiddle3.checked 2 3 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 27 at hx
  interval_cases x
  · exact tileMiddle3_row0
  · exact tileMiddle3_row1
  · exact tileMiddle3_row2
  · exact tileMiddle3_row3
  · exact tileMiddle3_row4
  · exact tileMiddle3_row5
  · exact tileMiddle3_row6
  · exact tileMiddle3_row7
  · exact tileMiddle3_row8
  · exact tileMiddle3_row9
  · exact tileMiddle3_row10
  · exact tileMiddle3_row11
  · exact tileMiddle3_row12
  · exact tileMiddle3_row13
  · exact tileMiddle3_row14
  · exact tileMiddle3_row15
  · exact tileMiddle3_row16
  · exact tileMiddle3_row17
  · exact tileMiddle3_row18
  · exact tileMiddle3_row19
  · exact tileMiddle3_row20
  · exact tileMiddle3_row21
  · exact tileMiddle3_row22
  · exact tileMiddle3_row23
  · exact tileMiddle3_row24
  · exact tileMiddle3_row25
  · exact tileMiddle3_row26
end WeaklyModularCurvature.Triples
