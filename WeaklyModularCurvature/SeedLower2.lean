import WeaklyModularCurvature.Seeds

namespace WeaklyModularCurvature.Seeds

set_option maxRecDepth 8000

set_option maxHeartbeats 3000000

set_option linter.style.longLine false

def lower2_0 : Seed :=
  ⟨2, 2, 600, 4280, 840, 336, 630, 560,
    [0, 400, 600, 600, 1050, 1350, 900, 1500, 1800],
    [0, 200, 240, 360, 590, 690, 420, 780, 840]⟩

def lower2_1 : Seed :=
  ⟨2, 2, 600, 4320, 840, 336, 672, 560,
    [0, 400, 640, 600, 1040, 1380, 960, 1560, 1920],
    [0, 192, 272, 360, 576, 716, 480, 840, 960]⟩

def lower2_2 : Seed :=
  ⟨2, 2, 600, 4200, 840, 420, 630, 560,
    [0, 400, 600, 600, 1050, 1350, 900, 1500, 1800],
    [0, 150, 150, 300, 475, 525, 300, 600, 600]⟩

def lower2_3 : Seed :=
  ⟨2, 2, 600, 4240, 840, 420, 672, 560,
    [0, 400, 640, 600, 1040, 1380, 960, 1560, 1920],
    [0, 140, 180, 300, 460, 550, 360, 660, 720]⟩

theorem lowerPaths2 :
    (pathTest lower2_0 &&
     pathTest lower2_1 &&
     pathTest lower2_2 &&
     pathTest lower2_3) = true := by decide +kernel

theorem lowerSlice2_0 :
    (row lower2_0 0 &&
     row lower2_1 0 &&
     row lower2_2 0 &&
     row lower2_3 0 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 0) = true := by decide +kernel

theorem lowerSlice2_1 :
    (row lower2_0 1 &&
     row lower2_1 1 &&
     row lower2_2 1 &&
     row lower2_3 1 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 1) = true := by decide +kernel

theorem lowerSlice2_2 :
    (row lower2_0 2 &&
     row lower2_1 2 &&
     row lower2_2 2 &&
     row lower2_3 2 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 2) = true := by decide +kernel

theorem lowerSlice2_3 :
    (row lower2_0 3 &&
     row lower2_1 3 &&
     row lower2_2 3 &&
     row lower2_3 3 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 3) = true := by decide +kernel

theorem lowerSlice2_4 :
    (row lower2_0 4 &&
     row lower2_1 4 &&
     row lower2_2 4 &&
     row lower2_3 4 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 4) = true := by decide +kernel

theorem lowerSlice2_5 :
    (row lower2_0 5 &&
     row lower2_1 5 &&
     row lower2_2 5 &&
     row lower2_3 5 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 5) = true := by decide +kernel

theorem lowerSlice2_6 :
    (row lower2_0 6 &&
     row lower2_1 6 &&
     row lower2_2 6 &&
     row lower2_3 6 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 6) = true := by decide +kernel

theorem lowerSlice2_7 :
    (row lower2_0 7 &&
     row lower2_1 7 &&
     row lower2_2 7 &&
     row lower2_3 7 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 7) = true := by decide +kernel

theorem lowerSlice2_8 :
    (row lower2_0 8 &&
     row lower2_1 8 &&
     row lower2_2 8 &&
     row lower2_3 8 &&
     edges lower2_0 lower2_1 lower2_2 lower2_3 8) = true := by decide +kernel

end WeaklyModularCurvature.Seeds
