import LoraRank.LinAlg.Defs

/-!
# Rank is invariant under multiplication by an invertible matrix

`rank (A G) = rank A` and `rank (G A) = rank A` for `G` invertible. (Mathlib:
`Matrix.rank_mul_eq_left_of_isUnit_det`, `Matrix.rank_mul_eq_right_of_isUnit_det`.)
-/

namespace LoraRank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `rank (A G) = rank A` for invertible `G`. -/
theorem rank_mul_invertible_right (A : Matrix m n ℝ) (G : Matrix n n ℝ) (hG : IsUnit G.det) :
    (A * G).rank = A.rank :=
  Matrix.rank_mul_eq_left_of_isUnit_det G A hG

/-- `rank (G A) = rank A` for invertible `G`. -/
theorem rank_mul_invertible_left (A : Matrix m n ℝ) (G : Matrix m m ℝ) (hG : IsUnit G.det) :
    (G * A).rank = A.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det G A hG

end LoraRank
