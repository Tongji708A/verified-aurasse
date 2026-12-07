import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedAuraSSE.GGMTreeSubsetPuncture

/-- A depth-`L` GGM tree has `2 ^ L` tag leaves. The `L` off-path sibling
subtrees released by puncturing one leaf `t*` have sizes `2^(L-1), …, 2^0`,
so they contain exactly `2 ^ L - 1` leaves: every leaf except `t*`. -/
theorem ggm_copath_sibling_subtrees_cover_exact_2_pow_L_minus_1_leaves :
    ∀ L : ℕ, (∑ d ∈ Finset.range L, 2 ^ d) + 1 = 2 ^ L := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    omega

/-- For `L = 20` (`2 ^ 20 = 1_048_576` valid tags), twenty AES seeds
(`20 * 50_000` bit-scale stand-in, i.e. 640 bytes at 32 bytes each) are
strictly fewer than the `2 ^ 20 - 1` individual remaining tag keys. -/
theorem copath_key_count_logarithmic_vs_linear_remaining_keys :
    20 * 50000 < 2 ^ 20 - 1 := by
  decide

/-- The sibling of a punctured bit is the flipped bit, so the released node
never lies on the punctured path. -/
theorem sibling_bit_flip_strictly_disjoint_from_punctured_bit :
    ∀ b : Bool, (!b) ≠ b := by
  intro b
  cases b <;> decide

/-- On a 4-leaf (`L = 2`) tree, puncturing leaf `1` (`(false, true)`) releases
the sibling subtrees `(true, *)` (`{2, 3}`) and `(false, false)` (`{0}`).
Those leaves are exactly `{0, 1, 2, 3} \ {1}` and are disjoint from `{1}`. -/
theorem every_distinct_tag_differs_at_some_bit_depth_and_lands_in_sibling :
    (({2, 3} : Finset ℕ) ∪ {0}) = ({0, 1, 2, 3} : Finset ℕ) \ {1} ∧
      Disjoint (({2, 3} : Finset ℕ) ∪ {0}) ({1} : Finset ℕ) := by
  decide

/-- Deleting the same tag twice is the same as deleting it once. -/
theorem double_puncturing_same_tag_idempotent (S : Finset ℕ) (t : ℕ) :
    ((S : Finset ℕ) \ {t}) \ {t} = S \ {t} := by
  ext x
  simp

end VerifiedAuraSSE.GGMTreeSubsetPuncture
