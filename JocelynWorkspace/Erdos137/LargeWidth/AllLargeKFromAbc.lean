import Mathlib
import JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

/-!
# Explicit large-width closure of Erdős Problem #137 from `abc` and the linear-log lower bound

Combining the uniform-in-width lower bound `k^4 ≤ C₁ * (n + k) * (Nat.log 2 k + 1)`
(from the linear-over-logarithmic exact-one band) with the Mertens-averaged `abc`
upper bound `n^17 ≤ C₂ * k^63` (from `abc` at `ε = 1/20`, where `3(1 + ε)/(1 - 3ε) = 63/17 < 4`),
the exponents `68 = 4 * 17 > 63` collide to yield an explicit width threshold `K₀` beyond
which no product of `k` consecutive positive integers is powerful.

This file proves the collision theorem in pure natural-number arithmetic with an explicit
threshold `K₀` depending only on the constants `C₁, C₂, N_abc`. For context on asymptotic
large-width lower bounds and `abc` bounds, see Tao Lemma 3.1 (arXiv:2603.27990) and
Venkat Theorem 1.1 (arXiv:2611.00598).
-/

namespace JocelynWorkspace.Erdos137.LargeWidth.AllLargeKFromAbc

open JocelynWorkspace.Erdos137.WidthThree.CompleteClosure

/-- Product of `k` consecutive positive integers `(n + 1) * ... * (n + k)`. -/
def windowProd (n k : ℕ) : ℕ :=
  ∏ x ∈ Finset.Ioc n (n + k), x

/-- Uniform-in-width linear-over-logarithmic lower bound (`k^4 / log k`):
every powerful window of width `k ≥ K_lo` satisfies `k^4 ≤ C₁ * (n + k) * (Nat.log 2 k + 1)`. -/
def LinearLogLowerBound (K_lo C₁ : ℕ) : Prop :=
  ∀ k n : ℕ, K_lo ≤ k → IsPowerful (windowProd n k) →
    k ^ 4 ≤ C₁ * (n + k) * (Nat.log 2 k + 1)

/-- Mertens-averaged `abc` upper bound at `ε = 1/20`:
every powerful window of width `k ≥ 3` with `n ≥ N_abc` satisfies `n^17 ≤ C₂ * k^63`. -/
def AbcAveragedUpperBound (N_abc C₂ : ℕ) : Prop :=
  ∀ k n : ℕ, 3 ≤ k → N_abc ≤ n → IsPowerful (windowProd n k) →
    n ^ 17 ≤ C₂ * k ^ 63

/-- Elementary exponential growth beats polynomial `(L + 1)^17 ≤ 2^(2 * L)` for `L ≥ 64`. -/
private theorem poly17_le_pow_two_mul (L : ℕ) (hL : 64 ≤ L) :
    (L + 1) ^ 17 ≤ 2 ^ (2 * L) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 2) ^ 17 ≤ 4 * (m + 1) ^ 17 := by
      have h1 : (m + 2) * 16 ≤ 17 * (m + 1) := by omega
      have h2 : (m + 2) ^ 17 * 16 ^ 17 ≤ 17 ^ 17 * (m + 1) ^ 17 := by
        calc (m + 2) ^ 17 * 16 ^ 17 = ((m + 2) * 16) ^ 17 := by ring
        _ ≤ (17 * (m + 1)) ^ 17 := Nat.pow_le_pow_left h1 17
        _ = 17 ^ 17 * (m + 1) ^ 17 := by ring
      have h3 : 17 ^ 17 ≤ 4 * 16 ^ 17 := by norm_num
      have h4 : (m + 2) ^ 17 * 16 ^ 17 ≤ (4 * (m + 1) ^ 17) * 16 ^ 17 := by
        calc (m + 2) ^ 17 * 16 ^ 17 ≤ 17 ^ 17 * (m + 1) ^ 17 := h2
        _ ≤ (4 * 16 ^ 17) * (m + 1) ^ 17 := Nat.mul_le_mul_right _ h3
        _ = (4 * (m + 1) ^ 17) * 16 ^ 17 := by ring
      exact Nat.le_of_mul_le_mul_right h4 (by norm_num)
    calc (m + 1 + 1) ^ 17 = (m + 2) ^ 17 := by ring
    _ ≤ 4 * (m + 1) ^ 17 := hstep
    _ ≤ 4 * 2 ^ (2 * m) := Nat.mul_le_mul_left 4 ih
    _ = 2 ^ (2 * (m + 1)) := by ring

/-- Explicit threshold `K₀` beyond which `k^4 / log k` strictly beats `k^(63/17)` and `N_abc`. -/
def explicitWidthThreshold (K_lo C₁ N_abc C₂ : ℕ) : ℕ :=
  let M := C₁ ^ 17 * 2 ^ 17 * C₂ + 1
  let L0 := max 64 (Nat.log 2 M + 1)
  let K1 := max (max K_lo 3) (2 ^ L0)
  let K2 := max K1 (2 * C₁ * (N_abc + 1) * 2 + 1)
  max K2 (2 ^ (Nat.log 2 (2 * C₁ * (N_abc + 1) + 1) + 10))

/-- Main theorem: combining `LinearLogLowerBound` (`k^4 / log k`) with `AbcAveragedUpperBound`
(`k^(63/17)`) excludes all powerful windows of width `k ≥ explicitWidthThreshold K_lo C₁ N_abc C₂`. -/
theorem erdos137_all_large_k_closed
    {K_lo C₁ N_abc C₂ : ℕ}
    (hLow : LinearLogLowerBound K_lo C₁)
    (hUp : AbcAveragedUpperBound N_abc C₂) :
    ∀ k n : ℕ, explicitWidthThreshold K_lo C₁ N_abc C₂ ≤ k → ¬ IsPowerful (windowProd n k) := by
  let M := C₁ ^ 17 * 2 ^ 17 * C₂ + 1
  let L0 := max 64 (Nat.log 2 M + 1)
  let K1 := max (max K_lo 3) (2 ^ L0)
  let K2 := max K1 (2 * C₁ * (N_abc + 1) * 2 + 1)
  intro k n hk hpow
  change max K2 (2 ^ (Nat.log 2 (2 * C₁ * (N_abc + 1) + 1) + 10)) ≤ k at hk
  have hk_Klo : K_lo ≤ k := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_3 : 3 ≤ k := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hk_pow : 2 ^ L0 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk)
  have hL_ge : L0 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) hk_pow
  have hL64 : 64 ≤ Nat.log 2 k := le_trans (le_max_left _ _) hL_ge
  have hLM : Nat.log 2 M + 1 ≤ Nat.log 2 k := le_trans (le_max_right _ _) hL_ge
  set L := Nat.log 2 k
  have h2L_le_k : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hL_lt_k : L + 1 ≤ k := by
    have h1 : L + 1 ≤ 2 ^ L := by
      have := Nat.lt_two_pow_self (n := L)
      omega
    exact le_trans h1 h2L_le_k
  -- Step 1: Lower bound from Jocelyn's linear-log band
  have hlb : k ^ 4 ≤ C₁ * (n + k) * (L + 1) := hLow k n hk_Klo hpow
  -- Step 2: Deduce k ≤ n and N_abc ≤ n from hlb since k is large
  have hlog_bound : (L + 1) ≤ 2 ^ L := by
    have := Nat.lt_two_pow_self (n := L)
    omega
  -- Show 2 * C₁ * (L + 1) < k^3, hence k < n + k and even N_abc ≤ n
  have hsmall_n_absurd : ∀ B : ℕ, 2 * C₁ * (B + 1) * (L + 1) < k ^ 3 → B ≤ n := by
    intro B hB
    by_contra hlt
    have hn_le : n ≤ B := by omega
    have hnk : n + k ≤ (B + 1) * k := by
      calc n + k ≤ B + k := Nat.add_le_add_right hn_le k
      _ ≤ B * k + k := Nat.add_le_add_right (Nat.le_mul_of_pos_right B (by omega)) k
      _ = (B + 1) * k := by ring
    have h1 : k ^ 4 ≤ C₁ * ((B + 1) * k) * (L + 1) := by
      calc k ^ 4 ≤ C₁ * (n + k) * (L + 1) := hlb
      _ ≤ C₁ * ((B + 1) * k) * (L + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnk)
    have h2 : k ^ 3 ≤ C₁ * (B + 1) * (L + 1) := by
      have h1' : k ^ 3 * k ≤ (C₁ * (B + 1) * (L + 1)) * k := by
        calc k ^ 3 * k = k ^ 4 := by ring
        _ ≤ C₁ * ((B + 1) * k) * (L + 1) := h1
        _ = (C₁ * (B + 1) * (L + 1)) * k := by ring
      exact Nat.le_of_mul_le_mul_right h1' (by omega)
    have hle : C₁ * (B + 1) * (L + 1) ≤ 2 * C₁ * (B + 1) * (L + 1) := by
      calc C₁ * (B + 1) * (L + 1) = 1 * (C₁ * (B + 1) * (L + 1)) := by ring
      _ ≤ 2 * (C₁ * (B + 1) * (L + 1)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 * C₁ * (B + 1) * (L + 1) := by ring
    omega
  have hk_large_B : 2 * C₁ * (N_abc + 1) * (L + 1) < k ^ 3 := by
    have hk_B2 : 2 ^ (Nat.log 2 (2 * C₁ * (N_abc + 1) + 1) + 10) ≤ k :=
      le_trans (le_max_right _ _) hk
    have hB_lt : 2 * C₁ * (N_abc + 1) < 2 ^ (Nat.log 2 (2 * C₁ * (N_abc + 1) + 1) + 1) :=
      lt_of_lt_of_le (by omega) (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have hB_le_k : 2 * C₁ * (N_abc + 1) < k := by
      have : 2 ^ (Nat.log 2 (2 * C₁ * (N_abc + 1) + 1) + 1) ≤ 2 ^ (Nat.log 2 (2 * C₁ * (N_abc + 1) + 1) + 10) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc 2 * C₁ * (N_abc + 1) * (L + 1) < k * (L + 1) := Nat.mul_lt_mul_of_pos_right hB_le_k (by omega)
    _ ≤ k * k := Nat.mul_le_mul_left k hL_lt_k
    _ < k * k * k := by nlinarith
    _ = k ^ 3 := by ring
  have hNabc_le_n : N_abc ≤ n := hsmall_n_absurd N_abc hk_large_B
  -- Also show k ≤ n so n + k ≤ 2 * n
  have hk_le_n : k ≤ n := by
    by_contra hlt
    have hn_lt : n < k := by omega
    have hnk : n + k ≤ 2 * k := by omega
    have h1 : k ^ 4 ≤ C₁ * (2 * k) * (L + 1) := by
      calc k ^ 4 ≤ C₁ * (n + k) * (L + 1) := hlb
      _ ≤ C₁ * (2 * k) * (L + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnk)
    have h2 : k ^ 3 ≤ 2 * C₁ * (L + 1) := by
      have h1' : k ^ 3 * k ≤ (2 * C₁ * (L + 1)) * k := by
        calc k ^ 3 * k = k ^ 4 := by ring
        _ ≤ C₁ * (2 * k) * (L + 1) := h1
        _ = (2 * C₁ * (L + 1)) * k := by ring
      exact Nat.le_of_mul_le_mul_right h1' (by omega)
    have h3 : 2 * C₁ * (L + 1) ≤ 2 * C₁ * (N_abc + 1) * (L + 1) := by
      calc 2 * C₁ * (L + 1) = 2 * C₁ * 1 * (L + 1) := by ring
      _ ≤ 2 * C₁ * (N_abc + 1) * (L + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega
  -- Step 3: Upper bound from Mertens-averaged abc
  have hub : n ^ 17 ≤ C₂ * k ^ 63 := hUp k n hk_3 hNabc_le_n hpow
  -- Step 4: Exponent collision 4 * 17 = 68 > 63
  have hcoll : k ^ 68 ≤ (C₁ ^ 17 * 2 ^ 17 * C₂) * k ^ 63 * (L + 1) ^ 17 := by
    have hnk2 : n + k ≤ 2 * n := by omega
    have hlb2 : k ^ 4 ≤ (2 * C₁ * (L + 1)) * n := by
      calc k ^ 4 ≤ C₁ * (n + k) * (L + 1) := hlb
      _ ≤ C₁ * (2 * n) * (L + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnk2)
      _ = (2 * C₁ * (L + 1)) * n := by ring
    calc k ^ 68 = (k ^ 4) ^ 17 := by ring
    _ ≤ ((2 * C₁ * (L + 1)) * n) ^ 17 := Nat.pow_le_pow_left hlb2 17
    _ = (C₁ ^ 17 * 2 ^ 17) * (L + 1) ^ 17 * n ^ 17 := by ring
    _ ≤ (C₁ ^ 17 * 2 ^ 17) * (L + 1) ^ 17 * (C₂ * k ^ 63) := Nat.mul_le_mul_left _ hub
    _ = (C₁ ^ 17 * 2 ^ 17 * C₂) * k ^ 63 * (L + 1) ^ 17 := by ring
  have hk5_le : k ^ 5 ≤ (C₁ ^ 17 * 2 ^ 17 * C₂) * (L + 1) ^ 17 := by
    have h1 : k ^ 5 * k ^ 63 ≤ ((C₁ ^ 17 * 2 ^ 17 * C₂) * (L + 1) ^ 17) * k ^ 63 := by
      calc k ^ 5 * k ^ 63 = k ^ 68 := by ring
      _ ≤ (C₁ ^ 17 * 2 ^ 17 * C₂) * k ^ 63 * (L + 1) ^ 17 := hcoll
      _ = ((C₁ ^ 17 * 2 ^ 17 * C₂) * (L + 1) ^ 17) * k ^ 63 := by ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
  -- Step 5: Contradiction via M * (L + 1)^17 < 2^(3*L) * 2^(2*L) = 2^(5*L) ≤ k^5
  have hM_lt : C₁ ^ 17 * 2 ^ 17 * C₂ < 2 ^ L := by
    have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    have h2 : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hLM
    omega
  have hpoly : (L + 1) ^ 17 ≤ 2 ^ (2 * L) := poly17_le_pow_two_mul L hL64
  have hpow5 : 2 ^ (5 * L) ≤ k ^ 5 := by
    calc 2 ^ (5 * L) = (2 ^ L) ^ 5 := by ring
    _ ≤ k ^ 5 := Nat.pow_le_pow_left h2L_le_k 5
  have hstrict : (C₁ ^ 17 * 2 ^ 17 * C₂) * (L + 1) ^ 17 < 2 ^ (5 * L) := by
    calc (C₁ ^ 17 * 2 ^ 17 * C₂) * (L + 1) ^ 17
        < 2 ^ L * (L + 1) ^ 17 := Nat.mul_lt_mul_of_pos_right hM_lt (Nat.pow_pos (by omega))
    _ ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_left _ hpoly
    _ = 2 ^ (3 * L) := by ring
    _ ≤ 2 ^ (5 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end JocelynWorkspace.Erdos137.LargeWidth.AllLargeKFromAbc
