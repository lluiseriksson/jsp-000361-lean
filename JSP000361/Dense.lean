/-
JSP-000361 (Erdős Problem 444): the dense case.

If `D_A(N) ≤ C · S_A(N)^k` for all large `N`, then `S_A(2^(2^L))^(2k) < 2^L` for all large `L`.
-/
import JSP000361.Structure

namespace JSP000361

open Finset Filter

/-- At scale `x = 2^(2^L)` with `r = 2^L`, some `1 ≤ n ≤ (2x)^(r j + 1)` has
`d_A(n) ≥ (1/2) (r/4)^j (S_A(x) - L (1 + 8L)^j)`. -/
theorem dense_gain (A : Set ℕ) (L j : ℕ) (hL : 1 ≤ L) :
    ∃ n, 1 ≤ n ∧ n ≤ (2 * 2 ^ 2 ^ L) ^ (2 ^ L * j + 1) ∧
      (1 / 2 : ℝ) * ((2 : ℝ) ^ L / 4) ^ j * (recipSum A (2 ^ 2 ^ L) - L * (1 + 8 * L : ℝ) ^ j)
        ≤ divisorCount A n := by
  classical
  have hx : 1 ≤ 2 ^ 2 ^ L := Nat.one_le_two_pow
  have hr : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  obtain ⟨n, hn1, hn2, hn3⟩ := product_gain (2 ^ 2 ^ L) (2 ^ L) hx hr j
    ((Ico 1 (2 ^ 2 ^ L)).filter fun a => a ∈ A ∧ Fac (2 ^ L) j a) id (fun _ => (1 : ℝ))
    (fun i hi => by
      rw [mem_filter, mem_Ico] at hi
      exact ⟨hi.1.1, hi.1.2.le, hi.2.2⟩)
    (fun _ _ => zero_le_one)
  refine ⟨n, hn1, hn2, ?_⟩
  have hsplit : recipSum A (2 ^ 2 ^ L) ≤
      ∑ i ∈ (Ico 1 (2 ^ 2 ^ L)).filter (fun a => a ∈ A ∧ Fac (2 ^ L) j a), (1 : ℝ) / (id i : ℕ)
        + excSum (2 ^ L) j (2 ^ 2 ^ L) := by
    unfold recipSum
    rw [← Finset.sum_filter_add_sum_filter_not ((Ico 1 (2 ^ 2 ^ L)).filter fun a => a ∈ A)
      (fun a => Fac (2 ^ L) j a), Finset.filter_filter, Finset.filter_filter]
    have h1 : ∑ x ∈ Ico 1 (2 ^ 2 ^ L) with x ∈ A ∧ Fac (2 ^ L) j x, (x : ℝ)⁻¹
        = ∑ i ∈ (Ico 1 (2 ^ 2 ^ L)).filter (fun a => a ∈ A ∧ Fac (2 ^ L) j a),
          (1 : ℝ) / (id i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have h2 : ∑ x ∈ Ico 1 (2 ^ 2 ^ L) with x ∈ A ∧ ¬ Fac (2 ^ L) j x, (x : ℝ)⁻¹
        ≤ excSum (2 ^ L) j (2 ^ 2 ^ L) := by
      unfold excSum excSet
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        rw [mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.2⟩
      · intro i _ _; positivity
    linarith
  have hcard : ∑ i ∈ (Ico 1 (2 ^ 2 ^ L)).filter (fun a => a ∈ A ∧ Fac (2 ^ L) j a) with id i ∣ n,
      (1 : ℝ) ≤ divisorCount A n := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    unfold divisorCount
    apply card_le_card
    intro a ha
    rw [mem_filter, mem_filter] at ha
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨ha.2, by omega⟩, ha.1.2.1⟩
  have hE := excSum_scale_le L j hL
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ L / 4) ^ j := by positivity
  have hcast : (((2 : ℕ) ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by push_cast; rfl
  rw [hcast] at hn3
  calc (1 / 2 : ℝ) * ((2 : ℝ) ^ L / 4) ^ j * (recipSum A (2 ^ 2 ^ L) - L * (1 + 8 * L : ℝ) ^ j)
      ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ L / 4) ^ j *
        ∑ i ∈ (Ico 1 (2 ^ 2 ^ L)).filter (fun a => a ∈ A ∧ Fac (2 ^ L) j a),
          (1 : ℝ) / (id i : ℕ) := mul_le_mul_of_nonneg_left (by linarith) hpos
    _ ≤ _ := hn3
    _ ≤ divisorCount A n := hcard

/-- The dense case is impossible at large scales under the boundedness hypothesis. -/
theorem dense_excluded {A : Set ℕ} {k : ℕ} {C : ℝ} {N1 : ℕ} (hC : 1 ≤ C)
    (H : ∀ N, N1 ≤ N → (maxDiv A N : ℝ) ≤ C * recipSum A N ^ k) :
    ∃ L1, ∀ L, L1 ≤ L → recipSum A (2 ^ 2 ^ L) ^ (2 * k) < (2 : ℝ) ^ L := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 2 * k + 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (j + 1) * (2 * k) := ⟨_, rfl⟩
  have htend := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
  have hev := htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 9 ^ d by positivity))
  obtain ⟨L2, hL2⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 ^ (j + 1) * C * (5 * j) ^ k := ⟨_, rfl⟩
  refine ⟨max (max 1 N1) (max L2 (⌈K⌉₊ + 1)), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLN : N1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLL2 : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLK : ⌈K⌉₊ + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  by_contra hge
  push Not at hge
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = recipSum A (2 ^ 2 ^ L) := ⟨_, rfl⟩
  rw [← hS] at hge
  have hS0 : 0 ≤ S := hS ▸ recipSum_nonneg _ _
  have h2L : (2 : ℝ) ≤ 2 ^ L := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL1
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hge
    linarith
  have hS1 : 1 ≤ S := by
    by_contra h
    push Not at h
    have := pow_lt_one₀ hS0 h (show 2 * k ≠ 0 by omega)
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = L * (1 + 8 * L : ℝ) ^ j := ⟨_, rfl⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hSE : 2 * E ≤ S := by
    by_contra h
    push Not at h
    have h1 : S ^ (2 * k) < (2 * E) ^ (2 * k) := pow_lt_pow_left₀ h hS0 (by omega)
    have h2 : 2 * E ≤ (9 * L : ℝ) ^ (j + 1) := by
      rw [hE, pow_succ]
      have h8 : (1 + 8 * (L : ℝ)) ^ j ≤ (9 * L : ℝ) ^ j :=
        pow_le_pow_left₀ (by positivity) (by linarith) j
      have h9 : (0 : ℝ) ≤ (1 + 8 * (L : ℝ)) ^ j := by positivity
      nlinarith
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have h3 : (2 * E) ^ (2 * k) ≤ ((9 * (L : ℝ)) ^ (j + 1)) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) h2 _
    have h4 : ((9 * (L : ℝ)) ^ (j + 1)) ^ (2 * k) = 9 ^ d * (L : ℝ) ^ d := by
      rw [← pow_mul, mul_pow, hd]
    have h5 := hL2 L hLL2
    have h6 : 9 ^ d * (L : ℝ) ^ d < 2 ^ L := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h5
      linarith
    linarith
  obtain ⟨n, hn1, hn2, hn3⟩ := dense_gain A L j hL1
  rw [← hS, ← hE] at hn3
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (2 ^ L + 1) * (2 ^ L * j + 1) + 1 := ⟨_, rfl⟩
  have hnX : n < 2 ^ m := by
    calc n ≤ (2 * 2 ^ 2 ^ L) ^ (2 ^ L * j + 1) := hn2
      _ = 2 ^ ((2 ^ L + 1) * (2 ^ L * j + 1)) := by rw [← pow_succ', ← pow_mul]
      _ < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hXN : N1 ≤ 2 ^ m := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : L < 2 ^ L := Nat.lt_two_pow_self
    have h3 : 2 ^ L + 1 ≤ (2 ^ L + 1) * (2 ^ L * j + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hD : (divisorCount A n : ℝ) ≤ maxDiv A (2 ^ m) := by
    exact_mod_cast le_sup (f := divisorCount A) (mem_Ico.mpr ⟨hn1, hnX⟩)
  have hH := H (2 ^ m) hXN
  have hSm : recipSum A (2 ^ m) ≤ m := (recipSum_le_hsum A _).trans (hsum_two_pow_le m)
  have hSmk : recipSum A (2 ^ m) ^ k ≤ (m : ℝ) ^ k :=
    pow_le_pow_left₀ (recipSum_nonneg _ _) hSm k
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ L := ⟨_, rfl⟩
  rw [← hR] at hn3 h2L
  have hj1 : (1 : ℝ) ≤ j := by rw [hj]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hmr : (m : ℝ) ≤ 5 * j * R ^ 2 := by
    rw [hm]; push_cast; rw [← hR]
    have ha : 2 ≤ R * j := by nlinarith
    have hb : R * 2 ≤ R * (R * j) := mul_le_mul_of_nonneg_left ha (by linarith)
    have hc : 4 ≤ R * (R * j) := by nlinarith
    nlinarith
  have hgain : (1 / 2 : ℝ) * (R / 4) ^ j * (1 / 2) ≤ divisorCount A n := by
    refine le_trans ?_ hn3
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hC0 : 0 ≤ C := by linarith
  have hchain : (1 / 2 : ℝ) * (R / 4) ^ j * (1 / 2) ≤ C * (5 * j * R ^ 2) ^ k := by
    calc (1 / 2 : ℝ) * (R / 4) ^ j * (1 / 2) ≤ (divisorCount A n : ℝ) := hgain
      _ ≤ maxDiv A (2 ^ m) := hD
      _ ≤ C * recipSum A (2 ^ m) ^ k := hH
      _ ≤ C * (m : ℝ) ^ k := mul_le_mul_of_nonneg_left hSmk hC0
      _ ≤ C * (5 * j * R ^ 2) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hmr k) hC0
  have hRpos : 0 < R := by linarith
  have hRK : R ≤ K := by
    have e1 : (1 / 2 : ℝ) * (R / 4) ^ j * (1 / 2) = R ^ (2 * k) * (R / 4 ^ (j + 1)) := by
      rw [hj, div_pow, pow_succ R (2 * k), pow_succ (4 : ℝ) (2 * k + 1)]
      field_simp
      norm_num
    have e2 : C * (5 * j * R ^ 2) ^ k = R ^ (2 * k) * (C * (5 * j) ^ k) := by
      rw [mul_pow, ← pow_mul]; ring
    rw [e1, e2] at hchain
    have hpos : (0 : ℝ) < R ^ (2 * k) := by positivity
    have h := le_of_mul_le_mul_left hchain hpos
    rw [div_le_iff₀ (by positivity)] at h
    rw [hK]; linarith
  have hKlt : K < R := by
    have h1 : K ≤ ⌈K⌉₊ := Nat.le_ceil K
    have h2 : (L : ℝ) < 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self : L < 2 ^ L)
    have h3 : ((⌈K⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hLK
    push_cast at h3
    rw [hR]; linarith
  linarith

end JSP000361
