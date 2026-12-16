import Mathlib

/-! # Exact integer tests for the one-, two- and three-block seeds

The arrays store B,C in lexicographic order with a common positive scale.
Slopes, differences and all comparisons use signed integers. The parameters
c, h and the retained fraction k = 1-β are scaled by P.
-/
namespace WeaklyModularCurvature.Seeds

structure Seed where
  d : Nat
  n : Nat
  scale : Int
  U : Int
  P : Int
  c : Int
  h : Int
  k : Int
  b : List Int
  a : List Int

def Seed.axes (s : Seed) := (List.range s.n).map fun i => (s.d+1)^i
def Seed.digit (s : Seed) (x j : Nat) := x/j % (s.d+1)
def Seed.B (s : Seed) (x : Nat) := s.b[x]?.getD 0
def Seed.C (s : Seed) (x : Nat) := s.a[x]?.getD 0
def Seed.D (s : Seed) (x : Nat) := s.B x - s.C x

def pathTest (s : Seed) : Bool :=
  let r := if s.d == 1 then s.P else s.h
  (decide (s.scale > 0) && decide (s.P > 0) && decide (s.U > 0) && s.b.length == (s.d+1)^s.n &&
    s.a.length == s.b.length) &&
  (List.range (s.n+1)).all fun i =>
    let x := (s.d+1)^s.n - (s.d+1)^(s.n-i)
    let m := (i*s.d : Nat)
    s.P*s.B x == m*r*s.scale && s.P*s.C x == m*(r-s.c)*s.scale &&
    (List.range (s.n-i)).all fun j =>
      let u := s.B (x+(s.d+1)^j) - s.B x
      (decide (u ≤ s.scale) && (j+1 != s.n-i || u == s.scale))

def start (s : Seed) (f : Nat → Int) (x y : Nat) : Int :=
  (s.axes.map fun j => ((s.digit y j - s.digit x j : Nat) : Int)*(f (x+j)-f x)).sum

def direct (s : Seed) (x y : Nat) : Bool :=
  let b := s.B y - s.B x
  let d := s.D y - s.D x
  let u := start s s.B x y
  let v := start s s.D x y
  decide (0 ≤ s.C x) && decide (s.C x ≤ s.C y) &&
  decide (s.P*s.C x ≤ (s.P-s.c)*s.U) &&
  decide (4*b ≤ 5*u) && decide (4*d ≤ 5*v) &&
  decide (s.h*u ≤ s.P*b) && decide (s.h*v ≤ s.P*d) &&
  decide (s.h*(u+s.U-s.C x) ≤ s.P*(b+s.U-s.C y)) &&
  s.axes.all fun j =>
    if s.digit y j == s.d then true else
    let bx := s.B (x+j)-s.B x
    let by' := s.B (y+j)-s.B y
    let dx := s.D (x+j)-s.D x
    let dy := s.D (y+j)-s.D y
    let cmp := fun (a b : Int) => decide (0 ≤ a) && decide (s.c*a ≤ s.P*b) &&
      decide (s.k*b ≤ s.P*a)
    cmp bx by' && cmp dx dy && cmp bx dy

/-- Crossed coefficients for a pair with the same η. -/
def crossC (s t : Seed) (x y : Nat) : Bool :=
  decide (s.P*(s.C x+t.C x) ≤ (s.P-t.c)*s.U+(s.P-s.c)*t.U) &&
  s.axes.all fun j =>
    if s.digit y j == s.d then true else
    let b := t.c*(s.B (x+j)-s.B x)+s.c*(t.B (x+j)-t.B x)
    let d := t.c*(s.D (x+j)-s.D x)+s.c*(t.D (x+j)-t.D x)
    let by' := s.P*(s.B (y+j)-s.B y+t.B (y+j)-t.B y)
    let dy := s.P*(s.D (y+j)-s.D y+t.D (y+j)-t.D y)
    decide (b ≤ by') && decide (b ≤ dy) && decide (d ≤ dy)

/-- Crossed coefficients for a pair with the same c. -/
def crossH (s t : Seed) (x y : Nat) : Bool :=
  let b := s.P*(s.B y-s.B x+t.B y-t.B x)
  let d := s.P*(s.D y-s.D x+t.D y-t.D x)
  let u := t.h*start s s.B x y+s.h*start t t.B x y
  let v := t.h*start s s.D x y+s.h*start t t.D x y
  decide (u ≤ b) && decide (v ≤ d) &&
  decide (u+t.h*(s.U-s.C x)+s.h*(t.U-t.C x) ≤ b+s.P*(s.U-s.C y+t.U-t.C y))

def nested (s : Seed) (x y : Nat) : Bool :=
  s.axes.all fun j => decide (s.digit x j ≤ s.digit y j)

def row (s : Seed) (x : Nat) : Bool :=
  (List.range s.b.length).all fun y => !nested s x y || direct s x y

def edges (a b c d : Seed) (x : Nat) : Bool :=
  (List.range a.b.length).all fun y => !nested a x y ||
    (crossC a c x y && crossC b d x y && crossH a b x y && crossH c d x y)

end WeaklyModularCurvature.Seeds
