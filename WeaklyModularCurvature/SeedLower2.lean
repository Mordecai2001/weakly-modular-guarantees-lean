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

end WeaklyModularCurvature.Seeds
