/-
JSP-000361 (Erdős Problem 444): basic definitions and elementary bounds.
-/
import Mathlib

namespace JSP000361

open Finset

open scoped Classical in
/-- `d_A(n)`: the number of `a ∈ A` which divide `n` (only positive divisors of `n` count;
`divisorCount A 0 = 0`). -/
noncomputable def divisorCount (A : Set ℕ) (n : ℕ) : ℕ :=
  #{a ∈ n.divisors | a ∈ A}

/-- `D_A(N) = max_{1 ≤ n < N} d_A(n)`. -/
noncomputable def maxDiv (A : Set ℕ) (N : ℕ) : ℕ :=
  (Ico 1 N).sup (divisorCount A)

open scoped Classical in
/-- `S_A(N) = ∑_{a ∈ A ∩ [1, N)} 1 / a`. -/
noncomputable def recipSum (A : Set ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N with n ∈ A, (n : ℝ)⁻¹

/-- The harmonic sum `∑_{1 ≤ m < N} 1 / m`. -/
noncomputable def hsum (N : ℕ) : ℝ := ∑ m ∈ Ico 1 N, (m : ℝ)⁻¹

theorem hsum_mono {M N : ℕ} (h : M ≤ N) : hsum M ≤ hsum N := by
  unfold hsum
  apply sum_le_sum_of_subset_of_nonneg
  · exact Ico_subset_Ico le_rfl h
  · intro i _ _
    positivity

theorem hsum_nonneg (N : ℕ) : 0 ≤ hsum N := by
  unfold hsum
  positivity

theorem hsum_block_le (m : ℕ) : ∑ a ∈ Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), (a : ℝ)⁻¹ ≤ 1 := by
  have h : ∀ a ∈ Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), (a : ℝ)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := by
    intro a ha
    rw [mem_Ico] at ha
    apply inv_anti₀ (by positivity)
    exact_mod_cast ha.1
  have := sum_le_card_nsmul _ _ _ h
  rw [Nat.card_Ico, nsmul_eq_mul] at this
  have h2 : (2 ^ (m + 1) - 2 ^ m : ℕ) = 2 ^ m := by
    rw [pow_succ]; omega
  rw [h2] at this
  have h3 : ((2 ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ = 1 := by
    push_cast
    field_simp
  linarith

theorem le_hsum_block (m : ℕ) : (1 / 2 : ℝ) ≤ ∑ a ∈ Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), (a : ℝ)⁻¹ := by
  have h : ∀ a ∈ Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), ((2 : ℝ) ^ (m + 1))⁻¹ ≤ (a : ℝ)⁻¹ := by
    intro a ha
    rw [mem_Ico] at ha
    have ha1 : 0 < a := lt_of_lt_of_le (by positivity) ha.1
    apply inv_anti₀ (by exact_mod_cast ha1)
    exact_mod_cast ha.2.le
  have := card_nsmul_le_sum _ _ _ h
  rw [Nat.card_Ico, nsmul_eq_mul] at this
  have h2 : (2 ^ (m + 1) - 2 ^ m : ℕ) = 2 ^ m := by
    rw [pow_succ]; omega
  rw [h2] at this
  have h3 : ((2 ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 1))⁻¹ = 1 / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
  linarith

theorem hsum_two_pow_succ (m : ℕ) :
    hsum (2 ^ (m + 1)) = hsum (2 ^ m) + ∑ a ∈ Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), (a : ℝ)⁻¹ := by
  unfold hsum
  rw [sum_Ico_consecutive _ Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (by omega))]

/-- `∑_{1 ≤ a < 2^m} 1/a ≤ m`. -/
theorem hsum_two_pow_le (m : ℕ) : hsum (2 ^ m) ≤ m := by
  induction m with
  | zero => simp [hsum]
  | succ m ih =>
    rw [hsum_two_pow_succ]
    have := hsum_block_le m
    push_cast
    linarith

/-- `m / 2 ≤ ∑_{1 ≤ a < 2^m} 1/a`. -/
theorem le_hsum_two_pow (m : ℕ) : (m : ℝ) / 2 ≤ hsum (2 ^ m) := by
  induction m with
  | zero => simp [hsum]
  | succ m ih =>
    rw [hsum_two_pow_succ]
    have := le_hsum_block m
    push_cast
    linarith

theorem recipSum_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ recipSum A N := by
  unfold recipSum
  positivity

theorem recipSum_mono (A : Set ℕ) {M N : ℕ} (h : M ≤ N) : recipSum A M ≤ recipSum A N := by
  classical
  unfold recipSum
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (Ico_subset_Ico le_rfl h)
  · intro i _ _
    positivity

theorem recipSum_le_hsum (A : Set ℕ) (N : ℕ) : recipSum A N ≤ hsum N := by
  classical
  unfold recipSum hsum
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro i _ _
  positivity

theorem maxDiv_mono (A : Set ℕ) {M N : ℕ} (h : M ≤ N) : maxDiv A M ≤ maxDiv A N := by
  unfold maxDiv
  exact sup_mono (Ico_subset_Ico le_rfl h)

/-- If every element of a finite set `T ⊆ A` divides `n` and `1 ≤ n < N`, then
`|T| ≤ D_A(N)`. -/
theorem card_le_maxDiv (A : Set ℕ) (T : Finset ℕ) {n N : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    (hT : ∀ a ∈ T, a ∈ A ∧ a ∣ n) : #T ≤ maxDiv A N := by
  classical
  have h1 : #T ≤ divisorCount A n := by
    unfold divisorCount
    apply card_le_card
    intro a ha
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨(hT a ha).2, by omega⟩, (hT a ha).1⟩
  have h2 : divisorCount A n ≤ maxDiv A N :=
    le_sup (f := divisorCount A) (mem_Ico.mpr ⟨hn, hnN⟩)
  exact h1.trans h2

end JSP000361
