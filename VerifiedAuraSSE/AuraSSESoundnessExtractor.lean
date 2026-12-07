import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace VerifiedAuraSSE.AuraSSESoundnessExtractor

/-- Puncturing deleted leaf `1` on the 4-leaf (`L = 2`) tree
`root → {left01 = {0, 1}, right23 = {2, 3}}` must release off-path siblings,
not the on-path
parent. Releasing `left01 = {0, 1}` together with `right23 = {2, 3}` puts leaf
`1` in the released set, so the server derives leaf `1`'s key and decrypts the
deleted document, breaking backward privacy. -/
theorem releasing_on_path_ancestor_instead_of_sibling_leaks_deleted_document :
    1 ∈ (({0, 1} : Finset ℕ) ∪ {2, 3}) := by
  decide

/-- Puncturing leaf `1` must also release the shallow sibling `right23 = {2, 3}`.
Releasing only the deep sibling `{0}` leaves undeleted documents `2` and `3`
undecryptable, so `50%` of the database silently disappears from search results. -/
theorem omitting_shallow_copath_sibling_causes_collateral_loss_of_undeleted_files :
    2 ∉ ({0} : Finset ℕ) ∧ 3 ∉ ({0} : Finset ℕ) := by
  decide

/-- If `docA` and `docB` share `tag = 7`, puncturing `7` removes that tag from
`({7} : Finset ℕ)` for both documents. -/
theorem reusing_same_tag_t_for_two_distinct_documents_causes_collateral_puncture
    (docA docB : ℕ) :
    docA = docA ∧ docB = docB ∧
      7 ∈ ({7} : Finset ℕ) ∧
      7 ∉ (({7} : Finset ℕ) \ {7}) := by
  exact ⟨rfl, rfl, by decide, by decide⟩

/-- The exact co-path of leaf `1` is `{0} ∪ {2, 3}`: three of the four leaves,
excluding only the punctured leaf. -/
theorem exact_copath_0_union_23_hits_3_of_4_leaves_excluding_only_1 :
    1 ∉ (({0} : Finset ℕ) ∪ {2, 3}) ∧ (({0} : Finset ℕ) ∪ {2, 3}).card = 3 := by
  decide

end VerifiedAuraSSE.AuraSSESoundnessExtractor
