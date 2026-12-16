import WeaklyModularCurvature.Seeds

namespace WeaklyModularCurvature.Seeds

set_option maxRecDepth 8000

set_option maxHeartbeats 3000000

set_option linter.style.longLine false

def middle2_0 : Seed :=
  ⟨2, 2, 2400, 16880, 840, 420, 651, 560,
    [0, 1600, 2480, 2400, 4140, 5460, 3720, 6120, 7440],
    [0, 580, 660, 1200, 1810, 2150, 1320, 2520, 2640]⟩

def middle2_1 : Seed :=
  ⟨2, 2, 2400, 16960, 840, 420, 672, 560,
    [0, 1600, 2560, 2400, 4080, 5520, 3840, 6240, 7680],
    [0, 568, 728, 1200, 1720, 2204, 1440, 2640, 2880]⟩

def middle2_2 : Seed :=
  ⟨2, 2, 2400, 16720, 840, 462, 651, 560,
    [0, 1600, 2480, 2400, 4180, 5460, 3720, 6120, 7440],
    [0, 478, 478, 1080, 1639, 1819, 1080, 2160, 2160]⟩

def middle2_3 : Seed :=
  ⟨2, 2, 2400, 16800, 840, 462, 672, 560,
    [0, 1600, 2640, 2400, 4080, 5520, 3840, 6240, 7680],
    [0, 368, 528, 1080, 1484, 1824, 1200, 2280, 2400]⟩

theorem middlePaths2 :
    (pathTest middle2_0 &&
     pathTest middle2_1 &&
     pathTest middle2_2 &&
     pathTest middle2_3) = true := by decide +kernel

theorem middleSlice2_0 :
    (row middle2_0 0 &&
     row middle2_1 0 &&
     row middle2_2 0 &&
     row middle2_3 0 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 0) = true := by decide +kernel

theorem middleSlice2_1 :
    (row middle2_0 1 &&
     row middle2_1 1 &&
     row middle2_2 1 &&
     row middle2_3 1 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 1) = true := by decide +kernel

theorem middleSlice2_2 :
    (row middle2_0 2 &&
     row middle2_1 2 &&
     row middle2_2 2 &&
     row middle2_3 2 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 2) = true := by decide +kernel

theorem middleSlice2_3 :
    (row middle2_0 3 &&
     row middle2_1 3 &&
     row middle2_2 3 &&
     row middle2_3 3 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 3) = true := by decide +kernel

theorem middleSlice2_4 :
    (row middle2_0 4 &&
     row middle2_1 4 &&
     row middle2_2 4 &&
     row middle2_3 4 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 4) = true := by decide +kernel

theorem middleSlice2_5 :
    (row middle2_0 5 &&
     row middle2_1 5 &&
     row middle2_2 5 &&
     row middle2_3 5 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 5) = true := by decide +kernel

theorem middleSlice2_6 :
    (row middle2_0 6 &&
     row middle2_1 6 &&
     row middle2_2 6 &&
     row middle2_3 6 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 6) = true := by decide +kernel

theorem middleSlice2_7 :
    (row middle2_0 7 &&
     row middle2_1 7 &&
     row middle2_2 7 &&
     row middle2_3 7 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 7) = true := by decide +kernel

theorem middleSlice2_8 :
    (row middle2_0 8 &&
     row middle2_1 8 &&
     row middle2_2 8 &&
     row middle2_3 8 &&
     edges middle2_0 middle2_1 middle2_2 middle2_3 8) = true := by decide +kernel

end WeaklyModularCurvature.Seeds
