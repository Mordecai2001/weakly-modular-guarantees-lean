import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedBox2
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileOne2 : Box :=
  ⟨8400, 8400, 17400, 17400, 14000, 2020, ![one2, one2, one2, one2]⟩
theorem tileOne2_row0 : tileOne2.line 1 2 0 = true := by decide +kernel
theorem tileOne2_row1 : tileOne2.line 1 2 1 = true := by decide +kernel
theorem tileOne2_row2 : tileOne2.line 1 2 2 = true := by decide +kernel
theorem tileOne2_row3 : tileOne2.line 1 2 3 = true := by decide +kernel

theorem tileOne2_checked : tileOne2.checked 1 2 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 4 at hx
  interval_cases x
  · exact tileOne2_row0
  · exact tileOne2_row1
  · exact tileOne2_row2
  · exact tileOne2_row3
end WeaklyModularCurvature.Triples
