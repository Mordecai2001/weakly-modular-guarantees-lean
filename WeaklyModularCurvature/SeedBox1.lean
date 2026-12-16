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

theorem boxPaths1 :
    (pathTest box1_0 &&
     pathTest box1_1 &&
     pathTest box1_2 &&
     pathTest box1_3 &&
     pathTest one1) = true := by decide +kernel

theorem boxSlice1_0 :
    (row box1_0 0 &&
     row box1_1 0 &&
     row box1_2 0 &&
     row box1_3 0 &&
     row one1 0 &&
     edges box1_0 box1_1 box1_2 box1_3 0) = true := by decide +kernel

theorem boxSlice1_1 :
    (row box1_0 1 &&
     row box1_1 1 &&
     row box1_2 1 &&
     row box1_3 1 &&
     row one1 1 &&
     edges box1_0 box1_1 box1_2 box1_3 1) = true := by decide +kernel

theorem boxSlice1_2 :
    (row box1_0 2 &&
     row box1_1 2 &&
     row box1_2 2 &&
     row box1_3 2 &&
     edges box1_0 box1_1 box1_2 box1_3 2) = true := by decide +kernel

end WeaklyModularCurvature.Seeds
