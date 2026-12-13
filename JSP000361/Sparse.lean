/-
JSP-000361 (Erdős Problem 444): the sparse case.

If `D_A(N) ≤ C · S_A(N)^k` for all large `N` and `S_A(2^(2^L))^(2k) < 2^L` for all large `L`,
then `A` has few elements below `2^(2^L)` and `S_A` is bounded.
-/
import JSP000361.Dense

namespace JSP000361

open Finset Filter

open scoped Classical in
/-- The number of elements of `A` in `[1, N)`. -/
noncomputable def countBelow (A : Set ℕ) (N : ℕ) : ℕ := #{a ∈ Ico 1 N | a ∈ A}

theorem two_mul_le_two_pow (L : ℕ) : 2 * L ≤ 2 ^ L := by
  cases L with
  | zero => simp
  | succ l =>
    have : l < 2 ^ l := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem self_le_two_pow_two_pow (L : ℕ) : L ≤ 2 ^ 2 ^ L := by
  have h1 : L < 2 ^ L := Nat.lt_two_pow_self
  have h2 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  omega

/-- Under the hypotheses, `A` has fewer than `4 C² 2^L` elements below `2^(2^L)`. -/
theorem count_bound {A : Set ℕ} {k : ℕ} {C : ℝ} {N1 L1 : ℕ} (hC : 1 ≤ C)
    (H : ∀ N, N1 ≤ N → (maxDiv A N : ℝ) ≤ C * recipSum A N ^ k) (hN : N1 ≤ L1)
    (hS : ∀ L, L1 ≤ L → recipSum A (2 ^ 2 ^ L) ^ (2 * k) < (2 : ℝ) ^ L) :
    ∀ L, L1 ≤ L → (countBelow A (2 ^ 2 ^ L) : ℝ) < 4 * C ^ 2 * 2 ^ L := by
  classical
  intro L hL
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Ico 1 (2 ^ 2 ^ L)).filter (· ∈ A) := ⟨_, rfl⟩
  obtain ⟨Nc, hNc⟩ : ∃ Nc : ℕ, Nc = #T := ⟨_, rfl⟩
  have hcb : countBelow A (2 ^ 2 ^ L) = Nc := by rw [hNc, hT]; rfl
  rw [hcb]
  have hC0 : (0 : ℝ) < C := by linarith
  rcases Nat.eq_zero_or_pos Nc with h0 | hpos
  · rw [h0]; push_cast; positivity
  · obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = Nat.log 2 Nc + 1 := ⟨_, rfl⟩
    have h1 : Nc < 2 ^ ℓ := by rw [hℓ]; exact Nat.lt_pow_succ_log_self (by norm_num) Nc
    have h2 : 2 ^ ℓ ≤ 2 * Nc := by
      rw [hℓ, pow_succ]
      have := Nat.pow_log_le_self 2 hpos.ne'
      omega
    have hmemT : ∀ a ∈ T, (1 ≤ a ∧ a < 2 ^ 2 ^ L) ∧ a ∈ A := by
      intro a ha
      rw [hT, mem_filter, mem_Ico] at ha
      exact ha
    have hn1 : 1 ≤ ∏ a ∈ T, a := Nat.succ_le_of_lt (Finset.prod_pos fun a ha => (hmemT a ha).1.1)
    have hn2 : ∏ a ∈ T, a ≤ (2 ^ 2 ^ L) ^ Nc := by
      rw [hNc]
      exact Finset.prod_le_pow_card T (fun a => a) _ fun a ha => (hmemT a ha).1.2.le
    have hn3 : ∏ a ∈ T, a < 2 ^ 2 ^ (L + ℓ + 1) := by
      calc ∏ a ∈ T, a ≤ (2 ^ 2 ^ L) ^ Nc := hn2
        _ = 2 ^ (2 ^ L * Nc) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 ^ L * 2 ^ ℓ) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h1.le)
        _ = 2 ^ 2 ^ (L + ℓ) := by rw [← pow_add]
        _ < 2 ^ 2 ^ (L + ℓ + 1) :=
          Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hcard : Nc ≤ maxDiv A (2 ^ 2 ^ (L + ℓ + 1)) := by
      rw [hNc]
      exact card_le_maxDiv A T hn1 hn3
        (fun a ha => ⟨(hmemT a ha).2, Finset.dvd_prod_of_mem (fun a => a) ha⟩)
    have hX : N1 ≤ 2 ^ 2 ^ (L + ℓ + 1) := by
      have := self_le_two_pow_two_pow (L + ℓ + 1)
      omega
    have hH := H _ hX
    have hS' := hS (L + ℓ + 1) (by omega)
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = recipSum A (2 ^ 2 ^ (L + ℓ + 1)) := ⟨_, rfl⟩
    rw [← hSdef] at hH hS'
    have hS0 : 0 ≤ S := hSdef ▸ recipSum_nonneg _ _
    have hNcR : (Nc : ℝ) ≤ C * S ^ k := le_trans (by exact_mod_cast hcard) hH
    have hNcpos : (0 : ℝ) < Nc := by exact_mod_cast hpos
    have hsq : (Nc : ℝ) ^ 2 ≤ C ^ 2 * S ^ (2 * k) := by
      have := pow_le_pow_left₀ hNcpos.le hNcR 2
      rw [mul_pow, ← pow_mul, mul_comm k 2] at this
      exact this
    have h2R : ((2 : ℝ) ^ ℓ) ≤ 2 * Nc := by exact_mod_cast h2
    have hlt : (Nc : ℝ) ^ 2 < C ^ 2 * (2 ^ L * (2 * Nc) * 2) := by
      calc (Nc : ℝ) ^ 2 ≤ C ^ 2 * S ^ (2 * k) := hsq
        _ < C ^ 2 * 2 ^ (L + ℓ + 1) := mul_lt_mul_of_pos_left hS' (by positivity)
        _ = C ^ 2 * (2 ^ L * 2 ^ ℓ * 2) := by rw [pow_succ (2 : ℝ) (L + ℓ), pow_add]
        _ ≤ C ^ 2 * (2 ^ L * (2 * Nc) * 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left h2R (by positivity)
    have : (Nc : ℝ) * Nc < (4 * C ^ 2 * 2 ^ L) * Nc := by nlinarith
    exact lt_of_mul_lt_mul_right this hNcpos.le

/-- Under the hypotheses, `S_A` is bounded. -/
theorem recipSum_bounded {A : Set ℕ} {k : ℕ} {C : ℝ} {N1 L1 : ℕ} (hC : 1 ≤ C)
    (H : ∀ N, N1 ≤ N → (maxDiv A N : ℝ) ≤ C * recipSum A N ^ k) (hN : N1 ≤ L1)
    (hS : ∀ L, L1 ≤ L → recipSum A (2 ^ 2 ^ L) ^ (2 * k) < (2 : ℝ) ^ L) :
    ∃ B : ℝ, ∀ N, recipSum A N ≤ B := by
  classical
  have hcount := count_bound hC H hN hS
  have key : ∀ L, L1 ≤ L → recipSum A (2 ^ 2 ^ L)
      ≤ recipSum A (2 ^ 2 ^ L1) + 16 * C ^ 2 - 16 * C ^ 2 / 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base =>
      have : 16 * C ^ 2 / 2 ^ L1 ≤ 16 * C ^ 2 :=
        div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      linarith
    | succ L hL ih =>
      have hle : (2 : ℕ) ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hsplit : recipSum A (2 ^ 2 ^ (L + 1)) = recipSum A (2 ^ 2 ^ L)
          + ∑ a ∈ Ico ((2 : ℕ) ^ 2 ^ L) ((2 : ℕ) ^ 2 ^ (L + 1)) with a ∈ A, (a : ℝ)⁻¹ := by
        unfold recipSum
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          sum_Ico_consecutive _ Nat.one_le_two_pow hle]
      obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ L := ⟨_, rfl⟩
      have hPpos : 0 < P := by rw [hP]; positivity
      have hxge : P ^ 2 ≤ (((2 : ℕ) ^ 2 ^ L : ℕ) : ℝ) := by
        rw [hP, ← pow_mul]
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (by rw [mul_comm]; exact two_mul_le_two_pow L)
      have hterm : ∀ a ∈ (Ico ((2 : ℕ) ^ 2 ^ L) ((2 : ℕ) ^ 2 ^ (L + 1))).filter (· ∈ A),
          (a : ℝ)⁻¹ ≤ (P ^ 2)⁻¹ := by
        intro a ha
        rw [mem_filter, mem_Ico] at ha
        apply inv_anti₀ (by positivity)
        have : (((2 : ℕ) ^ 2 ^ L : ℕ) : ℝ) ≤ a := by exact_mod_cast ha.1.1
        linarith
      have hblock := Finset.sum_le_card_nsmul _ _ _ hterm
      rw [nsmul_eq_mul] at hblock
      have hcardle : #((Ico ((2 : ℕ) ^ 2 ^ L) ((2 : ℕ) ^ 2 ^ (L + 1))).filter (· ∈ A))
          ≤ countBelow A (2 ^ 2 ^ (L + 1)) := by
        unfold countBelow
        apply card_le_card
        apply filter_subset_filter
        exact Ico_subset_Ico Nat.one_le_two_pow le_rfl
      have hc1 := hcount (L + 1) (by omega)
      have hP2 : (2 : ℝ) ^ (L + 1) = P * 2 := by rw [hP, pow_succ]
      rw [hP2] at hc1
      have hcR : (#((Ico ((2 : ℕ) ^ 2 ^ L) ((2 : ℕ) ^ 2 ^ (L + 1))).filter (· ∈ A)) : ℝ)
          < 4 * C ^ 2 * (P * 2) := lt_of_le_of_lt (by exact_mod_cast hcardle) hc1
      have hblock2 : ∑ a ∈ Ico ((2 : ℕ) ^ 2 ^ L) ((2 : ℕ) ^ 2 ^ (L + 1)) with a ∈ A, (a : ℝ)⁻¹
          ≤ 8 * C ^ 2 / P := by
        refine hblock.trans ?_
        have h1 : (#((Ico ((2 : ℕ) ^ 2 ^ L) ((2 : ℕ) ^ 2 ^ (L + 1))).filter (· ∈ A)) : ℝ)
            * (P ^ 2)⁻¹ ≤ 4 * C ^ 2 * (P * 2) * (P ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hcR.le (by positivity)
        have h2 : 4 * C ^ 2 * (P * 2) * (P ^ 2)⁻¹ = 8 * C ^ 2 / P := by
          field_simp
          ring
        linarith
      have hfin : 16 * C ^ 2 / (2 : ℝ) ^ (L + 1) = 8 * C ^ 2 / P := by
        rw [hP2]
        field_simp
        ring
      rw [hsplit, hfin]
      rw [← hP] at ih
      have h16 : 16 * C ^ 2 / P = 8 * C ^ 2 / P + 8 * C ^ 2 / P := by ring
      linarith
  refine ⟨recipSum A (2 ^ 2 ^ L1) + 16 * C ^ 2, fun N => ?_⟩
  have h1 : N ≤ 2 ^ 2 ^ (max L1 N) :=
    le_trans (le_max_right L1 N) (self_le_two_pow_two_pow _)
  have h2 := key (max L1 N) (le_max_left _ _)
  have h3 : (0 : ℝ) ≤ 16 * C ^ 2 / 2 ^ (max L1 N) := by positivity
  have h4 := recipSum_mono A h1
  linarith

end JSP000361
