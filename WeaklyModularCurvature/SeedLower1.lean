import WeaklyModularCurvature.Seeds

namespace WeaklyModularCurvature.Seeds

set_option maxRecDepth 8000

set_option maxHeartbeats 3000000

set_option linter.style.longLine false

def lower1_0 : Seed :=
  ⟨2, 1, 10, 50, 840, 336, 630, 560,
    [0, 10, 15],
    [0, 6, 7]⟩

def lower1_1 : Seed :=
  ⟨2, 1, 10, 50, 840, 336, 672, 560,
    [0, 10, 16],
    [0, 6, 8]⟩

def lower1_2 : Seed :=
  ⟨2, 1, 10, 50, 840, 420, 630, 560,
    [0, 10, 15],
    [0, 5, 5]⟩

def lower1_3 : Seed :=
  ⟨2, 1, 10, 50, 840, 420, 672, 560,
    [0, 10, 16],
    [0, 5, 6]⟩

end WeaklyModularCurvature.Seeds
