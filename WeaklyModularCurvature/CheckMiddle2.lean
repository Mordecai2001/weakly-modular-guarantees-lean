import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedMiddle2
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileMiddle2 : Box :=
  ⟨10500, 11550, 16275, 16800, 14000, 2400, ![middle2_0, middle2_1, middle2_2, middle2_3]⟩
theorem tileMiddle2_row0 : tileMiddle2.line 2 2 0 = true := by decide +kernel
theorem tileMiddle2_row1 : tileMiddle2.line 2 2 1 = true := by decide +kernel
theorem tileMiddle2_row2 : tileMiddle2.line 2 2 2 = true := by decide +kernel
theorem tileMiddle2_row3 : tileMiddle2.line 2 2 3 = true := by decide +kernel
theorem tileMiddle2_row4 : tileMiddle2.line 2 2 4 = true := by decide +kernel
theorem tileMiddle2_row5 : tileMiddle2.line 2 2 5 = true := by decide +kernel
theorem tileMiddle2_row6 : tileMiddle2.line 2 2 6 = true := by decide +kernel
theorem tileMiddle2_row7 : tileMiddle2.line 2 2 7 = true := by decide +kernel
theorem tileMiddle2_row8 : tileMiddle2.line 2 2 8 = true := by decide +kernel

theorem tileMiddle2_checked : tileMiddle2.checked 2 2 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 9 at hx
  interval_cases x
  · exact tileMiddle2_row0
  · exact tileMiddle2_row1
  · exact tileMiddle2_row2
  · exact tileMiddle2_row3
  · exact tileMiddle2_row4
  · exact tileMiddle2_row5
  · exact tileMiddle2_row6
  · exact tileMiddle2_row7
  · exact tileMiddle2_row8
end WeaklyModularCurvature.Triples
