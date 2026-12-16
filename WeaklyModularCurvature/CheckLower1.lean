import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedLower1
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileLower1 : Box :=
  ⟨8400, 10500, 15750, 16800, 14000, 10, ![lower1_0, lower1_1, lower1_2, lower1_3]⟩
theorem tileLower1_row0 : tileLower1.line 2 1 0 = true := by decide +kernel
theorem tileLower1_row1 : tileLower1.line 2 1 1 = true := by decide +kernel
theorem tileLower1_row2 : tileLower1.line 2 1 2 = true := by decide +kernel

theorem tileLower1_checked : tileLower1.checked 2 1 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact tileLower1_row0
  · exact tileLower1_row1
  · exact tileLower1_row2
end WeaklyModularCurvature.Triples
