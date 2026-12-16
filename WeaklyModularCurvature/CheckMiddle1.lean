import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedMiddle1
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileMiddle1 : Box :=
  ⟨10500, 11550, 16275, 16800, 14000, 20, ![middle1_0, middle1_1, middle1_2, middle1_3]⟩
theorem tileMiddle1_row0 : tileMiddle1.line 2 1 0 = true := by decide +kernel
theorem tileMiddle1_row1 : tileMiddle1.line 2 1 1 = true := by decide +kernel
theorem tileMiddle1_row2 : tileMiddle1.line 2 1 2 = true := by decide +kernel

theorem tileMiddle1_checked : tileMiddle1.checked 2 1 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact tileMiddle1_row0
  · exact tileMiddle1_row1
  · exact tileMiddle1_row2
end WeaklyModularCurvature.Triples
