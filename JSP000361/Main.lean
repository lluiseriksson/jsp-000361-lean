/-
JSP-000361 (Erdős Problem 444).

Let `A ⊆ ℕ` be infinite and let `d_A(n)` count the `a ∈ A` dividing `n`. Then for every `k`,

  `limsup_{x → ∞} (max_{n < x} d_A(n)) / (∑_{a ∈ A ∩ [1, x)} 1/a)^k = ∞`.

This was asked by Erdős and Graham and answered affirmatively by Erdős and Sárközy.
-/
import JSP000361.Sparse

namespace JSP000361

open Finset Filter

/-- The quantitative core: for every constant `C` and every threshold `N0` there is `N ≥ N0`
with `S_A(N) > 0` and `D_A(N) > C · S_A(N)^k`. -/
theorem unbounded_ratio (A : Set ℕ) (hA : A.Infinite) (k : ℕ) (C : ℝ) (N0 : ℕ) :
    ∃ N, N0 ≤ N ∧ 0 < recipSum A N ∧ C * recipSum A N ^ k < maxDiv A N := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a0, ha0, ha0pos⟩ := hA.exists_gt 0
  have hSpos : ∀ N, a0 + 1 ≤ N → 0 < recipSum A N := by
    intro N hN
    have hmem : a0 ∈ (Ico 1 N).filter (· ∈ A) := by
      rw [mem_filter, mem_Ico]; exact ⟨⟨ha0pos, by omega⟩, ha0⟩
    have h1 : (a0 : ℝ)⁻¹ ≤ recipSum A N := by
      unfold recipSum
      exact Finset.single_le_sum (f := fun n : ℕ => (n : ℝ)⁻¹)
        (fun i _ => by positivity) hmem
    have h2 : (0 : ℝ) < (a0 : ℝ)⁻¹ := by
      have : (0 : ℝ) < a0 := by exact_mod_cast ha0pos
      positivity
    linarith
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have H : ∀ N, max N0 (a0 + 1) ≤ N → (maxDiv A N : ℝ) ≤ max C 1 * recipSum A N ^ k := by
    intro N hN
    have h1 := hcon N (le_trans (le_max_left _ _) hN) (hSpos N (le_trans (le_max_right _ _) hN))
    have h2 : (0 : ℝ) ≤ recipSum A N ^ k := pow_nonneg (recipSum_nonneg _ _) _
    have h3 : C * recipSum A N ^ k ≤ max C 1 * recipSum A N ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h2
    linarith
  obtain ⟨L1', hL1'⟩ := dense_excluded hC1 H
  have hS : ∀ L, max L1' (max N0 (a0 + 1)) ≤ L →
      recipSum A (2 ^ 2 ^ L) ^ (2 * k) < (2 : ℝ) ^ L :=
    fun L hL => hL1' L (le_trans (le_max_left _ _) hL)
  obtain ⟨B, hB⟩ := recipSum_bounded hC1 H (le_max_right L1' (max N0 (a0 + 1))) hS
  have hB0 : 0 ≤ B := le_trans (recipSum_nonneg A 0) (hB 0)
  obtain ⟨T, hTA, hTc⟩ :=
    (hA.sdiff (Set.finite_singleton 0)).exists_subset_card_eq (⌈max C 1 * B ^ k⌉₊ + 1)
  have hmemT : ∀ a ∈ T, a ∈ A ∧ 1 ≤ a := by
    intro a ha
    have := hTA (Finset.mem_coe.mpr ha)
    rw [Set.mem_sdiff, Set.mem_singleton_iff] at this
    exact ⟨this.1, Nat.pos_of_ne_zero this.2⟩
  have hn1 : 1 ≤ ∏ a ∈ T, a := Nat.succ_le_of_lt (Finset.prod_pos fun a ha => (hmemT a ha).2)
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = max (∏ a ∈ T, a + 1) (max N0 (a0 + 1)) := ⟨_, rfl⟩
  have hnX : ∏ a ∈ T, a < X := by
    rw [hX]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hcard : #T ≤ maxDiv A X :=
    card_le_maxDiv A T hn1 hnX
      (fun a ha => ⟨(hmemT a ha).1, Finset.dvd_prod_of_mem (fun a => a) ha⟩)
  have hH := H X (by rw [hX]; exact le_max_right _ _)
  have hSk : recipSum A X ^ k ≤ B ^ k := pow_le_pow_left₀ (recipSum_nonneg _ _) (hB X) k
  have h1 : (maxDiv A X : ℝ) ≤ max C 1 * B ^ k :=
    hH.trans (mul_le_mul_of_nonneg_left hSk (by linarith))
  have h2 : max C 1 * B ^ k ≤ ⌈max C 1 * B ^ k⌉₊ := Nat.le_ceil _
  have h3 : ((⌈max C 1 * B ^ k⌉₊ + 1 : ℕ) : ℝ) ≤ maxDiv A X := by
    rw [← hTc]; exact_mod_cast hcard
  push_cast at h3
  linarith

open scoped Classical in
/-- **Erdős Problem 444 (JSP-000361).** Let `A ⊆ ℕ` be infinite and let `d_A(n)` count the
number of `a ∈ A` which divide `n`. Then, for every `k`,
`limsup_{x → ∞} (max_{n < x} d_A(n)) / (∑_{n ∈ A ∩ [1, x)} 1/n)^k = ∞`. -/
theorem erdos_444 : ∀ A : Set ℕ, A.Infinite → ∀ k : ℕ,
    atTop.limsup (fun x : ℝ ↦ (((Ico 1 ⌈x⌉₊).sup (divisorCount A) /
      (∑ n ∈ Ico 1 ⌈x⌉₊ with n ∈ A, (n : ℝ)⁻¹) ^ k : ℝ) : EReal)) = ⊤ := by
  intro A hA k
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hfreq : ∃ᶠ x : ℝ in atTop, ((y + 1 : ℝ) : EReal) ≤
      (((Ico 1 ⌈x⌉₊).sup (divisorCount A) /
        (∑ n ∈ Ico 1 ⌈x⌉₊ with n ∈ A, (n : ℝ)⁻¹) ^ k : ℝ) : EReal) := by
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨N, hN0, hSpos, hlt⟩ := unbounded_ratio A hA k (y + 1) ⌈a⌉₊
    refine ⟨(N : ℝ), ?_, ?_⟩
    · exact le_trans (Nat.le_ceil a) (by exact_mod_cast hN0)
    · rw [Nat.ceil_natCast, EReal.coe_le_coe_iff]
      have hpos : (0 : ℝ) < recipSum A N ^ k := pow_pos hSpos k
      have : y + 1 ≤ (maxDiv A N : ℝ) / recipSum A N ^ k := by
        rw [le_div_iff₀ hpos]; exact hlt.le
      exact this
  have hle := Filter.le_limsup_of_frequently_le hfreq
  refine lt_of_lt_of_le ?_ hle
  rw [EReal.coe_lt_coe_iff]
  linarith

end JSP000361
