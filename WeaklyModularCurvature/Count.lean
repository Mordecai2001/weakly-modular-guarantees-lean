import WeaklyModularCurvature.Interaction

/-! The singleton-prefix count system at α = 19/20, β = 1/2, γ = 4/5,
η = 17/20. A column is t * 2^m + mask, with t ∈ [0,m+1].
Coordinate zero is the comparator. The other coordinates are binary. -/
namespace WeaklyModularCurvature.Interaction
open Finset
set_option maxHeartbeats 1000000

def width (m : ℕ) := (m+2)*2^m
def step (m i : ℕ) := 2^(m-i)
def digit (m x i : ℕ) := if i = 0 then x / 2^m else x / step m i % 2
def axes (m : ℕ) := List.range (m+1)
def room (m y i : ℕ) := decide (digit m y i < if i = 0 then m+1 else 1)
def nested (m x y : ℕ) := (axes m).all fun i => decide (digit m x i ≤ digit m y i)
def diffCount (m x y i : ℕ) : ℤ := (digit m y i : ℤ)-digit m x i
def compact (r : Row) : Row := r.filter fun p => p.1 != 0 && p.2 != 0

/-- The singleton comparisons at every prefix. -/
def choices (m : ℕ) : List Row :=
  (List.range m).flatMap fun i =>
    let x := 2^m - 2^(m-i)
    ((axes m).filter fun j => j == 0 || i+1 < j).map fun j =>
      [(x+step m (i+1),1),(x+step m j,-1)]

/-- One row for each available direction at x. For each nested x,y
include both ratios and both marginal comparisons at every unused item. -/
def pairRows (m x y : ℕ) : List Row :=
  if x == y then
    ((axes m).filter (room m x)).map fun i => compact [(x+step m i,1),(x,-1)]
  else if nested m x y then
    let ds := diffCount m x y
    let n := ((axes m).map ds).sum
    let start := fun (a : ℤ) => (axes m).map fun i => (x+step m i,a*ds i)
    [compact ([(y,-4),(x,4-5*n)] ++ start 5),
     compact ([(y,20),(x,17*n-20)] ++ start (-17))] ++
    ((axes m).filter (room m y)).flatMap fun i =>
      let s := step m i
      [compact [(y+s,20),(y,-20),(x+s,-1),(x,1)],
       compact [(x+s,2),(x,-2),(y+s,-1),(y,1)]]
  else []

/-- Passing through the zero bit changes sign. A base index t*2^m
remains fixed for the whole mixed difference. -/
def alt : ℕ → ℕ → ℤ → Row
  | 0,x,a => [(x,a)]
  | m+1,x,a => alt m x (-a) ++ alt m (x+2^m) a

def mixedRows (m : ℕ) :=
  (List.range (m+2)).flatMap fun t =>
    [compact (alt m (t*2^m) 1), compact (alt m (t*2^m) (-1))]

def blockRows (m x y : ℕ) (limit : Bool) : List Row :=
  if x < width m ∧ y < width m then pairRows m x y
  else if x == width m then choices m else if limit then mixedRows m else []

def checks (m : ℕ) (limit : Bool) (f : ℕ → ℝ) : Prop :=
  ∀ x y, ∀ r ∈ blockRows m x y limit, 0 ≤ evalRow f r

def feasible (m : ℕ) (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ f ((m+1)*2^m) = 1 ∧ checks m false f

def scaleRow (a : ℕ) (r : Row) : Row := r.map fun p => (p.1,(a:ℤ)*p.2)

structure Index where
  x : ℕ
  y : ℕ
  i : ℕ
  weight : ℕ

def readRow (m : ℕ) (limit : Bool) (d : Index) : Row :=
  scaleRow d.weight (((blockRows m d.x d.y limit)[d.i]?).getD [])

theorem referenced (m : ℕ) (limit : Bool) (f) (ok : checks m limit f)
    (ids : List Index) (rs : List Row) (h : ids.map (readRow m limit) = rs.map (scaleRow 2)) :
    ∀ r ∈ rs, 0 ≤ evalRow f r := by
  intro r hr
  have hit : scaleRow 2 r ∈ ids.map (readRow m limit) := by rw [h]; exact List.mem_map_of_mem hr
  obtain ⟨d,_,de⟩ := List.mem_map.mp hit
  have mul (a : ℕ) (u : Row) : evalRow f (scaleRow a u) = a*evalRow f u := by
    induction u with
    | nil => simp [scaleRow,evalRow]
    | cons p u ih =>
      rcases p with ⟨j,b⟩
      simp only [scaleRow,List.map_cons,evalRow,Int.cast_mul,Int.cast_natCast,mul_add,mul_assoc]
      simp only [scaleRow] at ih
      rw [ih]
  suffices 0 ≤ evalRow f (readRow m limit d) by
    rw [de,mul] at this; norm_num at this; linarith
  unfold readRow
  rw [mul]
  apply mul_nonneg (Nat.cast_nonneg _)
  cases e : (blockRows m d.x d.y limit)[d.i]? with
  | none => simp [evalRow]
  | some r => exact ok d.x d.y r (List.mem_of_getElem? e)

def integer (z : ℕ → ℤ) : Row → ℤ
  | [] => 0
  | (j,a)::r => a*z j + integer z r

def pass (z : ℕ → ℤ) (rs : List Row) : Bool :=
  rs.all fun r => decide (0 ≤ integer z r)

def slice (m : ℕ) (z : ℕ → ℤ) (x : ℕ) : Bool :=
  (List.range (width m)).all fun y => pass z (pairRows m x y)

noncomputable def normalize (z : ℕ → ℤ) (d : ℤ) (j : ℕ) : ℝ := (z j:ℝ)/d

theorem primal (m : ℕ) (z : ℕ → ℤ) (d : ℤ) (hd : 0 < d)
    (a : z 0 = 0) (b : z ((m+1)*2^m) = d) (c : pass z (choices m) = true)
    (s : ∀ x < width m, slice m z x = true) : feasible m (normalize z d) := by
  have pos : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨by simp [normalize,a], by simp [normalize,b,pos.ne'],?_⟩
  intro x y r hr
  have eval : evalRow (normalize z d) r = (integer z r:ℝ)/d := by
    clear hr
    induction r with
    | nil => simp [evalRow,integer]
    | cons p r ih =>
      obtain ⟨j,w⟩ := p
      rw [evalRow,integer,ih]; push_cast; unfold normalize; ring
  rw [eval]
  apply div_nonneg _ pos.le
  suffices 0 ≤ integer z r by exact_mod_cast this
  have u : pass z (blockRows m x y false) = true := by
    unfold blockRows
    split
    next h => exact List.all_eq_true.mp (s x h.1) y (List.mem_range.mpr h.2)
    split
    · exact c
    · rfl
  exact of_decide_eq_true (List.all_eq_true.mp u r hr)

end WeaklyModularCurvature.Interaction
