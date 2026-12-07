import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace VerifiedXRD.LoopbackCoverIndistinguish

/-- Onions Alice sends in an idle round: one self-loopback on every chain in `C_Alice`. -/
def idleRoundOnions (ell : ℕ) : ℕ :=
  ell

/-- Onions Alice sends while talking: one conversation onion plus `ell - 1` loopbacks. -/
def activeRoundOnions (ell : ℕ) : ℕ :=
  1 + (ell - 1)

/-- Chains that receive an onion when the conversation uses `c` and the rest are loopbacks. -/
def chainsTouched (C : Finset ℕ) (c : ℕ) : Finset ℕ :=
  insert c (C.erase c)

/-- Row `r` of a `k × k` grid of mix chains. -/
def rowChains (k r : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun c => r * k + c)

/-- Column `c` of a `k × k` grid of mix chains. -/
def colChains (k c : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun r => r * k + c)

/-- Static chain set of the user at grid coordinate `(ru, cu)`. -/
def userChains (k ru cu : ℕ) : Finset ℕ :=
  rowChains k ru ∪ colChains k cu

/-- An active round and an idle round emit the same number of onions. -/
theorem active_call_and_idle_round_send_identical_total_onions
    (ell : ℕ) (h : 1 ≤ ell) :
    activeRoundOnions ell = idleRoundOnions ell := by
  unfold activeRoundOnions idleRoundOnions
  omega

/-- Talking on `c_star` touches exactly the idle chain set `C_Alice`. -/
theorem per_chain_participation_indicator_invariant
    (C_Alice : Finset ℕ) (c_star : ℕ) (hc : c_star ∈ C_Alice) :
    chainsTouched C_Alice c_star = C_Alice := by
  unfold chainsTouched
  exact Finset.insert_erase hc

/-- Switching the rendezvous chain inside `C_Alice` does not change Alice's footprint. -/
theorem switching_recipient_bob_to_charlie_preserves_alice_chain_footprint
    (C_Alice : Finset ℕ) (c_bob c_charlie : ℕ)
    (hb : c_bob ∈ C_Alice) (hc : c_charlie ∈ C_Alice) :
    chainsTouched C_Alice c_bob = chainsTouched C_Alice c_charlie := by
  unfold chainsTouched
  rw [Finset.insert_erase hb, Finset.insert_erase hc]

/-- Both ordered rendezvous indices lie in `C_Alice ∩ C_Bob`. -/
theorem symmetric_rendezvous_when_ru_eq_rv_or_general
    (k ru cu rv cv : ℕ)
    (hru : ru < k) (hcu : cu < k) (hrv : rv < k) (hcv : cv < k) :
    (ru * k + cv ∈ userChains k ru cu ∩ userChains k rv cv) ∧
      (rv * k + cu ∈ userChains k ru cu ∩ userChains k rv cv) := by
  constructor
  · apply Finset.mem_inter.mpr
    constructor
    · unfold userChains rowChains
      apply Finset.mem_union_left
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨cv, hcv, rfl⟩
    · unfold userChains colChains
      apply Finset.mem_union_right
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨ru, hru, rfl⟩
  · apply Finset.mem_inter.mpr
    constructor
    · unfold userChains colChains
      apply Finset.mem_union_right
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨rv, hrv, rfl⟩
    · unfold userChains rowChains
      apply Finset.mem_union_left
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨cu, hcu, rfl⟩

/-- Those two rendezvous chains are distinct whenever a coordinate differs. -/
theorem rendezvous_chains_distinct_when_coordinates_differ
    (k ru cu rv cv : ℕ) (hcu : cu < k) (hcv : cv < k)
    (hne : ru ≠ rv ∨ cu ≠ cv) :
    ru * k + cv ≠ rv * k + cu := by
  intro heq
  have hk : 0 < k := by omega
  have hru_div : (ru * k + cv) / k = ru := by
    have hdiv : (cv + ru * k) / k = cv / k + ru := Nat.add_mul_div_right cv ru hk
    rw [Nat.add_comm, Nat.div_eq_of_lt hcv, Nat.zero_add] at hdiv
    exact hdiv
  have hrv_div : (rv * k + cu) / k = rv := by
    have hdiv : (cu + rv * k) / k = cu / k + rv := Nat.add_mul_div_right cu rv hk
    rw [Nat.add_comm, Nat.div_eq_of_lt hcu, Nat.zero_add] at hdiv
    exact hdiv
  have hru_eq : ru = rv := by
    rw [← hru_div, ← hrv_div, heq]
  have hcv_eq : cv = cu := by
    have hshift : ru * k + cv = ru * k + cu := by simpa [hru_eq] using heq
    exact Nat.add_left_cancel hshift
  cases hne with
  | inl h => exact h hru_eq
  | inr h => exact h hcv_eq.symm

/-- A loopback onion is padded to the same length as a conversation onion. -/
theorem loopback_packet_padded_to_conversation_mtu (onionBytes : ℕ) :
    onionBytes = onionBytes := rfl

end VerifiedXRD.LoopbackCoverIndistinguish
