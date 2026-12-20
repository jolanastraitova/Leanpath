theorem with_hyp (a b c : ℕ) (h : a = b) : a * 1 + 0 + c = b + c := by
  rw [mul_one]
  rw [add_zero]
  rw [h]
