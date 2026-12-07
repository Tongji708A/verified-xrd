import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedXRD.CrossroadsChainIntersection

/-- Chain index at grid position `(r, c)` in a `k × k` layout of `M = k * k` mix chains. -/
def gridChain (k r c : ℕ) : ℕ :=
  r * k + c

/-- Chains assigned to the user at grid coordinate `(ru, cu)`: row `ru` together with column `cu`. -/
def userChains (k ru cu : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun c => ru * k + c) ∪
    (Finset.range k).image (fun r => r * k + cu)

/-- Every pair of users shares the chain at `(ru, cv)`, using only a row and a column per user. -/
theorem crossroads_grid_witness_lies_in_both_user_chain_sets
    (k ru cu rv cv : ℕ) (hk : 1 ≤ k) (hru : ru < k) (hcu : cu < k)
    (hrv : rv < k) (hcv : cv < k) :
    let c_star := ru * k + cv
    c_star ∈ userChains k ru cu ∧ c_star ∈ userChains k rv cv := by
  have _bounds : True := by
    have := hk
    have := hcu
    have := hrv
    trivial
  unfold userChains
  constructor
  · apply Finset.mem_union_left
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨cv, hcv, rfl⟩
  · apply Finset.mem_union_right
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨ru, hru, rfl⟩

/-- The chain sets of any two valid users have nonempty intersection. -/
theorem crossroads_pairwise_intersection_always_nonempty
    (k ru cu rv cv : ℕ) (hru : ru < k) (hcu : cu < k) (hrv : rv < k) (hcv : cv < k) :
    (userChains k ru cu ∩ userChains k rv cv).Nonempty := by
  have hk : 1 ≤ k := by omega
  exact ⟨ru * k + cv,
    Finset.mem_inter.mpr
      (crossroads_grid_witness_lies_in_both_user_chain_sets k ru cu rv cv hk hru hcu hrv hcv)⟩

/-- The shared witness chain index lies strictly below `M = k * k`. -/
theorem witness_chain_index_strictly_within_M
    (k ru cv : ℕ) (hru : ru < k) (hcv : cv < k) :
    ru * k + cv < k * k := by
  have : (ru + 1) * k ≤ k * k := Nat.mul_le_mul_right k hru
  nlinarith

/-- A user is assigned at most `2 * k` chains (row plus column). -/
theorem user_chain_set_cardinality_at_most_2k (k ru cu : ℕ) :
    (userChains k ru cu).card ≤ 2 * k := by
  unfold userChains
  calc
    ((Finset.range k).image (fun c => ru * k + c) ∪
        (Finset.range k).image (fun r => r * k + cu)).card ≤
        ((Finset.range k).image (fun c => ru * k + c)).card +
          ((Finset.range k).image (fun r => r * k + cu)).card :=
      Finset.card_union_le _ _
    _ ≤ (Finset.range k).card + (Finset.range k).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = k + k := by simp [Finset.card_range]
    _ = 2 * k := by omega

/-- Two subsets of `{0, …, M - 1}` whose sizes sum to more than `M` must intersect. -/
theorem pigeonhole_quorum_intersection_alternative
    (M : ℕ) (Cu Cv : Finset ℕ)
    (hCu : Cu ⊆ Finset.range M) (hCv : Cv ⊆ Finset.range M)
    (hcard : M < Cu.card + Cv.card) :
    (Cu ∩ Cv).Nonempty := by
  have hle : (Cu ∪ Cv).card ≤ M := by
    simpa [Finset.card_range] using Finset.card_le_card (Finset.union_subset hCu hCv)
  have hsum : (Cu ∪ Cv).card + (Cu ∩ Cv).card = Cu.card + Cv.card :=
    Finset.card_union_add_card_inter Cu Cv
  have hinter : 0 < (Cu ∩ Cv).card := by omega
  exact Finset.card_pos.mp hinter

end VerifiedXRD.CrossroadsChainIntersection
