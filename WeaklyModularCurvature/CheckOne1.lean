import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedBox1
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileOne1 : Box :=
  ⟨8400, 8400, 17400, 17400, 14000, 10, ![one1, one1, one1, one1]⟩
theorem tileOne1_row0 : tileOne1.line 1 1 0 = true := by decide +kernel
theorem tileOne1_row1 : tileOne1.line 1 1 1 = true := by decide +kernel

theorem tileOne1_checked : tileOne1.checked 1 1 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 2 at hx
  interval_cases x
  · exact tileOne1_row0
  · exact tileOne1_row1
end WeaklyModularCurvature.Triples
