import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedBox2
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileBox2 : Box :=
  ⟨8400, 12600, 16800, 17400, 14000, 1050, ![box2_0, box2_1, box2_2, box2_3]⟩
theorem tileBox2_row0 : tileBox2.line 2 2 0 = true := by decide +kernel
theorem tileBox2_row1 : tileBox2.line 2 2 1 = true := by decide +kernel
theorem tileBox2_row2 : tileBox2.line 2 2 2 = true := by decide +kernel
theorem tileBox2_row3 : tileBox2.line 2 2 3 = true := by decide +kernel
theorem tileBox2_row4 : tileBox2.line 2 2 4 = true := by decide +kernel
theorem tileBox2_row5 : tileBox2.line 2 2 5 = true := by decide +kernel
theorem tileBox2_row6 : tileBox2.line 2 2 6 = true := by decide +kernel
theorem tileBox2_row7 : tileBox2.line 2 2 7 = true := by decide +kernel
theorem tileBox2_row8 : tileBox2.line 2 2 8 = true := by decide +kernel

theorem tileBox2_checked : tileBox2.checked 2 2 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 9 at hx
  interval_cases x
  · exact tileBox2_row0
  · exact tileBox2_row1
  · exact tileBox2_row2
  · exact tileBox2_row3
  · exact tileBox2_row4
  · exact tileBox2_row5
  · exact tileBox2_row6
  · exact tileBox2_row7
  · exact tileBox2_row8
end WeaklyModularCurvature.Triples
