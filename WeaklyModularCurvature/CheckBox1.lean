import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.SeedBox1
namespace WeaklyModularCurvature.Triples
open Seeds
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def tileBox1 : Box :=
  ⟨8400, 12600, 16800, 17400, 14000, 35, ![box1_0, box1_1, box1_2, box1_3]⟩
theorem tileBox1_row0 : tileBox1.line 2 1 0 = true := by decide +kernel
theorem tileBox1_row1 : tileBox1.line 2 1 1 = true := by decide +kernel
theorem tileBox1_row2 : tileBox1.line 2 1 2 = true := by decide +kernel

theorem tileBox1_checked : tileBox1.checked 2 1 := by
  refine ⟨by decide +kernel,?_⟩
  intro x hx
  change x < 3 at hx
  interval_cases x
  · exact tileBox1_row0
  · exact tileBox1_row1
  · exact tileBox1_row2
end WeaklyModularCurvature.Triples
