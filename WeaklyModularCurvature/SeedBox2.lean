import WeaklyModularCurvature.Seeds

namespace WeaklyModularCurvature.Seeds

set_option maxRecDepth 8000

set_option maxHeartbeats 3000000

set_option linter.style.longLine false

def box2_0 : Seed :=
  ⟨2, 2, 1050, 7560, 840, 336, 672, 560,
    [0, 700, 1190, 1050, 1785, 2415, 1680, 2730, 3360],
    [0, 308, 518, 630, 959, 1253, 840, 1470, 1680]⟩

def box2_1 : Seed :=
  ⟨2, 2, 1050, 7600, 840, 336, 696, 560,
    [0, 705, 1395, 1050, 1755, 2445, 1740, 2790, 3480],
    [0, 285, 555, 630, 915, 1185, 900, 1530, 1800]⟩

def box2_2 : Seed :=
  ⟨2, 2, 1050, 7280, 840, 504, 672, 560,
    [0, 700, 1330, 1050, 1785, 2415, 1680, 2730, 3360],
    [0, 112, 140, 420, 546, 546, 420, 840, 840]⟩

def box2_3 : Seed :=
  ⟨2, 2, 1050, 7320, 840, 504, 696, 560,
    [0, 705, 1395, 1050, 1755, 2445, 1740, 2790, 3480],
    [0, 75, 135, 420, 495, 555, 480, 900, 960]⟩

def one2 : Seed :=
  ⟨1, 2, 2020, 7345, 840, 336, 696, 560,
    [0, 1450, 2020, 4040],
    [0, 870, 1212, 2424]⟩

theorem boxPaths2 :
    (pathTest box2_0 &&
     pathTest box2_1 &&
     pathTest box2_2 &&
     pathTest box2_3 &&
     pathTest one2) = true := by decide +kernel

theorem boxSlice2_0 :
    (row box2_0 0 &&
     row box2_1 0 &&
     row box2_2 0 &&
     row box2_3 0 &&
     row one2 0 &&
     edges box2_0 box2_1 box2_2 box2_3 0) = true := by decide +kernel

theorem boxSlice2_1 :
    (row box2_0 1 &&
     row box2_1 1 &&
     row box2_2 1 &&
     row box2_3 1 &&
     row one2 1 &&
     edges box2_0 box2_1 box2_2 box2_3 1) = true := by decide +kernel

theorem boxSlice2_2 :
    (row box2_0 2 &&
     row box2_1 2 &&
     row box2_2 2 &&
     row box2_3 2 &&
     row one2 2 &&
     edges box2_0 box2_1 box2_2 box2_3 2) = true := by decide +kernel

theorem boxSlice2_3 :
    (row box2_0 3 &&
     row box2_1 3 &&
     row box2_2 3 &&
     row box2_3 3 &&
     row one2 3 &&
     edges box2_0 box2_1 box2_2 box2_3 3) = true := by decide +kernel

theorem boxSlice2_4 :
    (row box2_0 4 &&
     row box2_1 4 &&
     row box2_2 4 &&
     row box2_3 4 &&
     edges box2_0 box2_1 box2_2 box2_3 4) = true := by decide +kernel

theorem boxSlice2_5 :
    (row box2_0 5 &&
     row box2_1 5 &&
     row box2_2 5 &&
     row box2_3 5 &&
     edges box2_0 box2_1 box2_2 box2_3 5) = true := by decide +kernel

theorem boxSlice2_6 :
    (row box2_0 6 &&
     row box2_1 6 &&
     row box2_2 6 &&
     row box2_3 6 &&
     edges box2_0 box2_1 box2_2 box2_3 6) = true := by decide +kernel

theorem boxSlice2_7 :
    (row box2_0 7 &&
     row box2_1 7 &&
     row box2_2 7 &&
     row box2_3 7 &&
     edges box2_0 box2_1 box2_2 box2_3 7) = true := by decide +kernel

theorem boxSlice2_8 :
    (row box2_0 8 &&
     row box2_1 8 &&
     row box2_2 8 &&
     row box2_3 8 &&
     edges box2_0 box2_1 box2_2 box2_3 8) = true := by decide +kernel

end WeaklyModularCurvature.Seeds
