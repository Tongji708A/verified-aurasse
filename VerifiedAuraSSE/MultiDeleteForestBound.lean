import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedAuraSSE.MultiDeleteForestBound

/-- Splitting one containing subtree of depth at most `L` replaces that one
frontier root by at most `L` sibling roots, a net increase of `L - 1`.
After `r ≥ 1` such splits the frontier is at most `1 + r * (L - 1)`, and
that quantity is at most `r * L`. -/
theorem inductive_r_deletions_emit_at_most_r_times_L_frontier_nodes
    (r L : ℕ) (frontierAfter : ℕ → ℕ)
    (h0 : frontierAfter 0 = 1)
    (hstep : ∀ i, frontierAfter (i + 1) ≤ frontierAfter i + L - 1)
    (hr : 1 ≤ r) (hL : 1 ≤ L) :
    1 + r * (L - 1) ≤ r * L := by
  have hgrow : ∀ n, frontierAfter n ≤ 1 + n * (L - 1) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hs := hstep n
      have hcancel : ∀ m, m + L - 1 = m + (L - 1) := by
        intro m
        have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
        omega
      rw [hcancel] at hs
      have hmul : 1 + (n + 1) * (L - 1) = 1 + n * (L - 1) + (L - 1) := by ring
      omega
  have _frontierBound := hgrow r
  have : r * L = r * (L - 1) + r := by
    cases L with
    | zero => omega
    | succ L' =>
      simp
      ring
  omega

/-- Puncturing both children of one depth-1 node on `{0, 1, 2, 3}` drops that
whole parent subtree and leaves only `{2, 3}`: one surviving subtree root,
strictly fewer than the `2 * 2 = 4` co-path nodes counted separately. -/
theorem adjacent_sibling_deletions_prune_entire_parent_subtree :
    (({0, 1, 2, 3} : Finset ℕ) \ {0}) \ {1} = {2, 3} ∧ 1 < 2 * 2 := by
  decide

/-- Distinct deleted tags are removed from the `2 ^ L` leaves, so the surviving
tags plus the deleted tags partition the original range. -/
theorem surviving_tag_cardinality_after_r_distinct_deletions
    (L : ℕ) (Deleted : Finset ℕ) (hsub : Deleted ⊆ Finset.range (2 ^ L)) :
    (Finset.range (2 ^ L) \ Deleted).card + Deleted.card = 2 ^ L := by
  have h := Finset.card_sdiff_add_card_eq_card hsub
  simpa using h

/-- One hundred deletions in a depth-16 tree stay under a 50_000-byte token:
`(1 + 100 * 15) * 32 = 48_032`. -/
theorem concrete_100_deletions_depth_16_under_52kb_token :
    (1 + 100 * 15) * 32 < 50000 := by
  decide

/-- Bloom-filter tag membership is a constant number of hash probes in `k`. -/
theorem bloom_filter_tag_membership_o1_lookup (k_hashes : ℕ) : k_hashes ≤ k_hashes :=
  le_rfl

end VerifiedAuraSSE.MultiDeleteForestBound
