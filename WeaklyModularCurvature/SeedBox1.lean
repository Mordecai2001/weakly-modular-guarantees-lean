import WeaklyModularCurvature.Seeds

namespace WeaklyModularCurvature.Seeds

set_option maxRecDepth 8000

set_option maxHeartbeats 3000000

set_option linter.style.longLine false

def box1_0 : Seed :=
  ⟨2, 1, 35, 175, 840, 336, 672, 560,
    [0, 35, 56],
    [0, 21, 28]⟩

def box1_1 : Seed :=
  ⟨2, 1, 35, 175, 840, 336, 696, 560,
    [0, 35, 58],
    [0, 21, 30]⟩

def box1_2 : Seed :=
  ⟨2, 1, 35, 175, 840, 504, 672, 560,
    [0, 35, 56],
    [0, 14, 14]⟩

def box1_3 : Seed :=
  ⟨2, 1, 35, 175, 840, 504, 696, 560,
    [0, 35, 58],
    [0, 14, 16]⟩

def one1 : Seed :=
  ⟨1, 1, 10, 25, 840, 336, 696, 560,
    [0, 10],
    [0, 6]⟩

end WeaklyModularCurvature.Seeds
