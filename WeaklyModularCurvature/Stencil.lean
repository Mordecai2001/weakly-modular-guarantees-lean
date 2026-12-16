import WeaklyModularCurvature.Tile
import WeaklyModularCurvature.Seeds
namespace WeaklyModularCurvature.Triples
open Seeds
abbrev Vec := Fin 4 → ℤ
structure Box where
  a : ℤ
  b : ℤ
  e : ℤ
  f : ℤ
  k : ℤ
  den : ℤ
  raw : Fin 4 → Seed

namespace Box
variable (m : Box)
def B (x : ℕ) : Vec := fun i => (m.raw i).B x
def D (x : ℕ) : Vec := fun i => (m.raw i).D x
def U : Vec := fun i => (m.raw i).U
def test (p : Fin 4 → Bool) := p 0 && p 1 && p 2 && p 3
def lin (a b : ℤ) (x y : Vec) := test fun i => decide (a*x i ≤ b*y i)
def quad (a b : ℤ) (x y : Vec) (i j : Fin 4) :=
  decide (a*x i ≤ 21000*y i) && decide (b*x j ≤ 21000*y j) &&
  decide (b*x i+a*x j ≤ 21000*(y i+y j))
def left (x y : Vec) := quad m.a m.b x y 0 2 && quad m.a m.b x y 1 3
def right (x y : Vec) := quad m.e m.f x y 0 1 && quad m.e m.f x y 2 3
def slopeTest (x y : Vec) := lin 0 1 x x && m.left x y && lin m.k 21000 y x
def ratioTest (x y : Vec) := lin 4 5 x y && m.right y x
def diff (d n x i : ℕ) (v : ℕ → Vec) := v (x+stride d n i)-v x
def tot (d n x y : ℕ) (v : ℕ → Vec) : Vec := fun j =>
  ((List.range n).map fun i => ((coord d n y i:ℤ)-coord d n x i)*diff d n x i v j).sum
def cell (d n x y : ℕ) : Bool :=
  let b := m.B y-m.B x
  let u := tot d n x y m.B
  let X := m.B x-m.D x
  let Y := m.B y-m.D y
  lin 1 1 X Y && m.left m.U (m.U-X) &&
    m.ratioTest b u && m.ratioTest (m.D y-m.D x) (tot d n x y m.D) &&
    m.right (u+m.U-X) (b+m.U-Y) &&
    (List.range n).all fun i => !(decide (coord d n y i < d)) ||
      (m.slopeTest (diff d n x i m.B) (diff d n y i m.B) &&
       m.slopeTest (diff d n x i m.D) (diff d n y i m.D) &&
       m.slopeTest (diff d n x i m.B) (diff d n y i m.D))
def line (d n x : ℕ) : Bool :=
  (List.range (radix d n)).all fun y =>
    !((List.range n).all fun i => decide (coord d n x i ≤ coord d n y i)) || m.cell d n x y

def route (d n : ℕ) : Bool :=
  (List.range (n+1)).all fun t =>
    let x := stop d n t
    test (fun j =>
      21000*m.B x j == t*d*(if d = 1 then 21000 else if j = 0 ∨ j = 2 then m.e else m.f)*m.den &&
      21000*m.D x j == t*d*(if j = 0 ∨ j = 1 then m.a else m.b)*m.den) &&
    (List.range n).all fun i => !(decide (t ≤ i)) || test fun j =>
      decide (diff d n x i m.B j ≤ m.den) && (t != i || diff d n x i m.B j == m.den)

def checked (d n : ℕ) := m.route d n = true ∧ ∀ x < radix d n, m.line d n x = true
end Box
end WeaklyModularCurvature.Triples
