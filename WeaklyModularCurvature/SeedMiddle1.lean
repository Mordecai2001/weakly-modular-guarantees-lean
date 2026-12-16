import WeaklyModularCurvature.Seeds

namespace WeaklyModularCurvature.Seeds

set_option maxRecDepth 8000

set_option maxHeartbeats 3000000

set_option linter.style.longLine false

def middle1_0 : Seed :=
  ⟨2, 1, 20, 100, 840, 420, 651, 560,
    [0, 20, 31],
    [0, 10, 11]⟩

def middle1_1 : Seed :=
  ⟨2, 1, 20, 100, 840, 420, 672, 560,
    [0, 20, 32],
    [0, 10, 12]⟩

def middle1_2 : Seed :=
  ⟨2, 1, 20, 100, 840, 462, 651, 560,
    [0, 20, 31],
    [0, 9, 9]⟩

def middle1_3 : Seed :=
  ⟨2, 1, 20, 100, 840, 462, 672, 560,
    [0, 20, 32],
    [0, 9, 10]⟩

theorem middlePaths1 :
    (pathTest middle1_0 &&
     pathTest middle1_1 &&
     pathTest middle1_2 &&
     pathTest middle1_3) = true := by decide +kernel

theorem middleSlice1_0 :
    (row middle1_0 0 &&
     row middle1_1 0 &&
     row middle1_2 0 &&
     row middle1_3 0 &&
     edges middle1_0 middle1_1 middle1_2 middle1_3 0) = true := by decide +kernel

theorem middleSlice1_1 :
    (row middle1_0 1 &&
     row middle1_1 1 &&
     row middle1_2 1 &&
     row middle1_3 1 &&
     edges middle1_0 middle1_1 middle1_2 middle1_3 1) = true := by decide +kernel

theorem middleSlice1_2 :
    (row middle1_0 2 &&
     row middle1_1 2 &&
     row middle1_2 2 &&
     row middle1_3 2 &&
     edges middle1_0 middle1_1 middle1_2 middle1_3 2) = true := by decide +kernel

end WeaklyModularCurvature.Seeds
