import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedLower2
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileLower2 : Box :=
  ⟨8400, 10500, 15750, 16800, 14000, 600, ![lower2_0, lower2_1, lower2_2, lower2_3]⟩
theorem tileLower2_row0 : tileLower2.line 2 2 0 = true := by decide +kernel
theorem tileLower2_row1 : tileLower2.line 2 2 1 = true := by decide +kernel
theorem tileLower2_row2 : tileLower2.line 2 2 2 = true := by decide +kernel
theorem tileLower2_row3 : tileLower2.line 2 2 3 = true := by decide +kernel
theorem tileLower2_row4 : tileLower2.line 2 2 4 = true := by decide +kernel
theorem tileLower2_row5 : tileLower2.line 2 2 5 = true := by decide +kernel
theorem tileLower2_row6 : tileLower2.line 2 2 6 = true := by decide +kernel
theorem tileLower2_row7 : tileLower2.line 2 2 7 = true := by decide +kernel
theorem tileLower2_row8 : tileLower2.line 2 2 8 = true := by decide +kernel

theorem tileLower2_checked : tileLower2.checked 2 2 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 9 at hx
  interval_cases x
  · exact tileLower2_row0
  · exact tileLower2_row1
  · exact tileLower2_row2
  · exact tileLower2_row3
  · exact tileLower2_row4
  · exact tileLower2_row5
  · exact tileLower2_row6
  · exact tileLower2_row7
  · exact tileLower2_row8
end WeaklyModularCurvature.Triples
