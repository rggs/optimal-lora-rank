import Mathlib

/-!
# The quadratic step of Lemma 2 (Step 3)

`a² ≤ b² + 2λ(a + b) ⇒ a² ≤ 4b² + 6λ²`.

The paper's argument completes the square, `(a − λ)² ≤ 2b² + 2λ²`. The same bound follows from
`2λa ≤ a²/2 + 2λ²` and `2λb ≤ b² + λ²`, and it then holds for all real `a, b, λ`, with no sign
conditions.
-/

namespace LoraRank

/-- **Quadratic step.** `a² ≤ b² + 2λ(a + b) ⇒ a² ≤ 4b² + 6λ²`. -/
theorem quadratic_step {a b l : ℝ} (h : a ^ 2 ≤ b ^ 2 + 2 * l * (a + b)) :
    a ^ 2 ≤ 4 * b ^ 2 + 6 * l ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * l), sq_nonneg (b - l)]

end LoraRank
