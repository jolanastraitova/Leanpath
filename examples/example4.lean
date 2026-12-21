theorem apply_ex (a b : ℕ) : a + b + 0 = b + a := by
  rw [add_assoc]
  rw [add_zero]
  apply add_comm
