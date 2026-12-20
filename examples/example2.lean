theorem example2 (a b c d e f : ℝ) (h : b * c = e * f) : a * b * c * d = a * e * f * d := by
  rw [mul_assoc]
  rw [mul_assoc]
  rw [<- mul_assoc b c d]
  rw [h]
  rw [<- mul_assoc]
  rw [<- mul_assoc]
