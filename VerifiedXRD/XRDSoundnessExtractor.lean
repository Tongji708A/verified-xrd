import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace VerifiedXRD.XRDSoundnessExtractor

/-- Number of mix chains in the single-chain counterexample (`M = 4`). -/
def mixChainCount : ℕ := 4

/-- Alice's chain set under one-chain-per-user assignment. -/
def C_Alice : Finset ℕ := {0}

/-- Bob's chain set under one-chain-per-user assignment. -/
def C_Bob : Finset ℕ := {1}

/-- Chains Alice emits toward while idle. -/
def idleEmission : Finset ℕ := {0}

/-- Chains Alice emits toward while calling Bob. -/
def bobCallEmission : Finset ℕ := {1}

/-- Chains Alice emits toward while calling Charlie. -/
def charlieCallEmission : Finset ℕ := {2}

/-- Chain set of the user at grid corner `(0, 0)` on a `2 × 2` crossroads layout. -/
def corner00Chains : Finset ℕ := {0, 1, 2}

/-- Chain set of the user at grid corner `(1, 1)` on a `2 × 2` crossroads layout. -/
def corner11Chains : Finset ℕ := {1, 2, 3}

/-- A single chain per user with `|C_u| = 1 < √4` leaves Alice and Bob with no shared mix chain. -/
theorem single_chain_assignment_fails_intersection_across_distinct_chains :
    C_Alice.card = 1 ∧ C_Alice.card * C_Alice.card < mixChainCount ∧ C_Alice ∩ C_Bob = ∅ := by
  decide

/-- Switching the emitted chain with the callee is visible to an entry observer, unlike a fixed `C_Alice`. -/
theorem dynamic_chain_switching_exposes_recipient_chain_to_entry_observer :
    idleEmission ≠ bobCallEmission ∧ bobCallEmission ≠ charlieCallEmission := by
  decide

/-- If every mix on the intersection path is corrupt, the honest suffix has length zero. -/
theorem all_chains_on_intersection_path_compromised_breaks_anytrust
    (chainLen corruptMixes : ℕ) (h : corruptMixes = chainLen) :
    chainLen - corruptMixes = 0 := by
  omega

/-- Users at `(0, 0)` and `(1, 1)` on a `2 × 2` grid share exactly the two chains `{1, 2}`. -/
theorem grid_2x2_crossroads_intersects_for_00_and_11 :
    corner00Chains ∩ corner11Chains = ({1, 2} : Finset ℕ) := by
  decide

end VerifiedXRD.XRDSoundnessExtractor
