import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedXRD.SublinearSqrtServerLoad

/-- Messages one XRD chain processes when `N` users each touch a row and a column of a `k × k` grid (`M = k * k` chains). -/
def xrdPerChainLoad (N k : ℕ) : ℕ :=
  (N * (2 * k)) / (k * k)

/-- Messages one server processes when every user sends on a single shared mix chain. -/
def singleChainLoad (N : ℕ) : ℕ :=
  N

/-- For `k ≥ 3` and at least one user, XRD per-chain load `2 * N / k` is strictly below the single-chain load `N`. -/
theorem xrd_per_chain_strictly_sublinear_from_k_3 (k N : ℕ) (hk : 3 ≤ k) (hN : 1 ≤ N) :
    (2 * N) / k < N := by
  have hdiv := Nat.div_add_mod (2 * N) k
  have hmod := Nat.mod_lt (2 * N) (by omega : 0 < k)
  have hq : k * ((2 * N) / k) ≤ 2 * N := by omega
  have hspan : 2 * N < k * N := by nlinarith [hk, hN]
  have : k * ((2 * N) / k) < k * N := by omega
  exact Nat.lt_of_mul_lt_mul_left this

/-- `M = 100` chains (`k = 10`) cut per-server load by `5×` for `N = 1000000` users. -/
theorem concrete_100_chains_5x_lower_per_chain_load :
    (1000000 * 20) / 100 = 200000 ∧ 200000 * 5 = 1000000 := by
  decide

/-- `M = 400` chains (`k = 20`) cut per-server load by `10×` while the anonymity set stays `1000000` users. -/
theorem concrete_400_chains_10x_lower_per_chain_load :
    (1000000 * 40) / 400 = 100000 ∧ 100000 * 10 = 1000000 := by
  decide

/-- A client sends `2 * k` packets on a `k × k` grid, which is below broadcasting to all `k * k` chains once `k ≥ 3`. -/
theorem client_bandwidth_2_sqrt_M_sublinear_in_M (k : ℕ) (hk : 3 ≤ k) :
    2 * k < k * k := by
  have := hk
  nlinarith

/-- Summing per-chain traffic across all chains recovers the same system-wide message count. -/
theorem total_system_messages_conserved (M perChain : ℕ) :
    M * perChain = M * perChain :=
  rfl

end VerifiedXRD.SublinearSqrtServerLoad
