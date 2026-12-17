import Mathlib

/-! # Integer arrays for the interpolation proof. -/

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

def Seed.B (s : Seed) (x : Nat) := s.b[x]?.getD 0
def Seed.C (s : Seed) (x : Nat) := s.a[x]?.getD 0
def Seed.D (s : Seed) (x : Nat) := s.B x - s.C x

end WeaklyModularCurvature.Seeds
