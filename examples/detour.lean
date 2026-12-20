-- A proof with a detour: 3 tactics, but 2 are enough.
theorem detour (a b : ℕ) : a + b + 0 = b + a := by
  rw [add_assoc]
  rw [add_zero]
  rw [add_comm]
