import Mathlib

theorem example1 (a b c : ℝ) : a * (b * c) = b * (a * c) := by
  rw [<- mul_assoc a b c]
  rw [mul_comm a b]
  rw [mul_assoc b a c]
