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

theorem lowerPaths1 :
    (pathTest lower1_0 &&
     pathTest lower1_1 &&
     pathTest lower1_2 &&
     pathTest lower1_3) = true := by decide +kernel

theorem lowerSlice1_0 :
    (row lower1_0 0 &&
     row lower1_1 0 &&
     row lower1_2 0 &&
     row lower1_3 0 &&
     edges lower1_0 lower1_1 lower1_2 lower1_3 0) = true := by decide +kernel

theorem lowerSlice1_1 :
    (row lower1_0 1 &&
     row lower1_1 1 &&
     row lower1_2 1 &&
     row lower1_3 1 &&
     edges lower1_0 lower1_1 lower1_2 lower1_3 1) = true := by decide +kernel

theorem lowerSlice1_2 :
    (row lower1_0 2 &&
     row lower1_1 2 &&
     row lower1_2 2 &&
     row lower1_3 2 &&
     edges lower1_0 lower1_1 lower1_2 lower1_3 2) = true := by decide +kernel

end WeaklyModularCurvature.Seeds
