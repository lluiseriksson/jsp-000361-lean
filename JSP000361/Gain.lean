/-
JSP-000361 (Erdős Problem 444): the averaging ("gain") lemmas.

* `first_moment`: a first moment bound over the integers `1 ≤ m ≤ 2x`.
* `block_gain`: a greedy `r`-fold iteration of the first moment bound.
* `product_gain`: a `j`-fold iteration along factorisations `a = u₁ ⋯ u_j · b` with all `u_t ≥ r`.
-/
import JSP000361.Defs

namespace JSP000361

open Finset

/-- `Fac r j a`: `a` can be written as `u₁ ⋯ u_j · b` with every `u_t ≥ r`. -/
def Fac (r : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | j + 1, a => ∃ u b, a = u * b ∧ r ≤ u ∧ Fac r j b

/-- First moment bound: some `1 ≤ m ≤ 2x` is divisible by `u i` for a set of indices `i`
of total weight at least half of `∑ c i / u i`. -/
theorem first_moment {ι : Type*} (T : Finset ι) (u : ι → ℕ) (c : ι → ℝ) (x : ℕ) (hx : 1 ≤ x)
    (hu : ∀ i ∈ T, 1 ≤ u i ∧ u i ≤ x) (hc : ∀ i ∈ T, 0 ≤ c i) :
    ∃ m, 1 ≤ m ∧ m ≤ 2 * x ∧ (1 / 2 : ℝ) * ∑ i ∈ T, c i / u i ≤ ∑ i ∈ T with u i ∣ m, c i := by
  classical
  have h1 : ∑ m ∈ Ioc 0 (2 * x), ∑ i ∈ T with u i ∣ m, c i
      = ∑ i ∈ T, c i * ((2 * x / u i : ℕ) : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
      mul_comm]
  have h2 : ∀ i ∈ T, (x : ℝ) * (c i / u i) ≤ c i * ((2 * x / u i : ℕ) : ℝ) := by
    intro i hi
    obtain ⟨hu1, hu2⟩ := hu i hi
    have hq1 : 1 ≤ 2 * x / u i := Nat.div_pos (by omega) (by omega)
    have hq2 : 2 * x < u i * (2 * x / u i + 1) := Nat.lt_mul_div_succ _ (by omega)
    have hq3 : x < u i * (2 * x / u i) := by nlinarith
    have hq4 : (x : ℝ) ≤ (u i : ℝ) * ((2 * x / u i : ℕ) : ℝ) := by exact_mod_cast hq3.le
    have hupos : (0 : ℝ) < u i := by exact_mod_cast hu1
    have hq5 : (x : ℝ) / u i ≤ ((2 * x / u i : ℕ) : ℝ) := by
      rw [div_le_iff₀ hupos]; linarith
    calc (x : ℝ) * (c i / u i) = c i * ((x : ℝ) / u i) := by ring
      _ ≤ c i * ((2 * x / u i : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hq5 (hc i hi)
  have h3 : ∑ m ∈ Ioc 0 (2 * x), (1 / 2 : ℝ) * ∑ i ∈ T, c i / u i
      ≤ ∑ m ∈ Ioc 0 (2 * x), ∑ i ∈ T with u i ∣ m, c i := by
    rw [h1, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    calc ((2 * x - 0 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ∑ i ∈ T, c i / u i)
        = ∑ i ∈ T, (x : ℝ) * (c i / u i) := by
          rw [Nat.sub_zero, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
      _ ≤ ∑ i ∈ T, c i * ((2 * x / u i : ℕ) : ℝ) := Finset.sum_le_sum h2
  have hne : (Ioc 0 (2 * x)).Nonempty := ⟨1, by rw [mem_Ioc]; omega⟩
  obtain ⟨m, hm, hle⟩ := Finset.exists_le_of_sum_le hne h3
  rw [mem_Ioc] at hm
  exact ⟨m, by omega, hm.2, hle⟩

/-- Greedy iteration of `first_moment`: if all `u i` lie in `[r, x]`, some `1 ≤ M ≤ (2x)^r` is
divisible by `u i` for indices of total weight at least `(r/4) ∑ c i / u i`. -/
theorem block_gain {ι : Type*} (T : Finset ι) (u : ι → ℕ) (c : ι → ℝ) (x r : ℕ) (hx : 1 ≤ x)
    (hr : 1 ≤ r) (hu : ∀ i ∈ T, r ≤ u i ∧ u i ≤ x) (hc : ∀ i ∈ T, 0 ≤ c i) :
    ∃ M, 1 ≤ M ∧ M ≤ (2 * x) ^ r ∧
      (r / 4 : ℝ) * ∑ i ∈ T, c i / u i ≤ ∑ i ∈ T with u i ∣ M, c i := by
  classical
  set V := ∑ i ∈ T, c i / u i with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i hi => div_nonneg (hc i hi) (Nat.cast_nonneg _)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have aux : ∀ s, s ≤ r → ∃ M, 1 ≤ M ∧ M ≤ (2 * x) ^ s ∧
      (s / 4 : ℝ) * V ≤ ∑ i ∈ T with u i ∣ M, c i := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨1, le_rfl, by simp, ?_⟩
      simp only [Nat.cast_zero, zero_div, zero_mul]
      exact Finset.sum_nonneg fun i hi => hc i (mem_filter.mp hi).1
    | succ s ih =>
      intro hs
      obtain ⟨M, hM1, hM2, hM3⟩ := ih (by omega)
      by_cases hG : ((s + 1 : ℕ) / 4 : ℝ) * V ≤ ∑ i ∈ T with u i ∣ M, c i
      · refine ⟨M, hM1, hM2.trans ?_, hG⟩
        exact Nat.pow_le_pow_right (by omega) (by omega)
      · push Not at hG
        set G := ∑ i ∈ T with u i ∣ M, c i with hGdef
        -- the remaining indices
        have hrem : ∑ i ∈ T with ¬ u i ∣ M, c i / u i = V - ∑ i ∈ T with u i ∣ M, c i / u i := by
          rw [hV, ← Finset.sum_filter_add_sum_filter_not T (fun i => u i ∣ M)]
          ring
        have hcov : ∑ i ∈ T with u i ∣ M, c i / u i ≤ G / r := by
          rw [hGdef, Finset.sum_div]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [mem_filter] at hi
          have h1 : (r : ℝ) ≤ u i := by exact_mod_cast (hu i hi.1).1
          exact div_le_div_of_nonneg_left (hc i hi.1) hrpos h1
        have hsr : ((s + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hs
        have hGlt : G < (r / 4 : ℝ) * V := by
          have : ((s + 1 : ℕ) / 4 : ℝ) * V ≤ (r / 4 : ℝ) * V :=
            mul_le_mul_of_nonneg_right (by linarith) hV0
          linarith
        have hGr : G / r < V / 4 := by
          rw [div_lt_iff₀ hrpos]
          linarith
        obtain ⟨m, hm1, hm2, hm3⟩ := first_moment (T.filter fun i => ¬ u i ∣ M) u c x hx
          (fun i hi => ⟨le_trans hr (hu i (mem_filter.mp hi).1).1, (hu i (mem_filter.mp hi).1).2⟩)
          (fun i hi => hc i (mem_filter.mp hi).1)
        refine ⟨M * m, Nat.mul_pos hM1 hm1, ?_, ?_⟩
        · rw [pow_succ]
          exact Nat.mul_le_mul hM2 hm2
        · have hsub : (T.filter fun i => u i ∣ M) ∪ ((T.filter fun i => ¬ u i ∣ M).filter
              fun i => u i ∣ m) ⊆ T.filter fun i => u i ∣ M * m := by
            intro i hi
            rw [mem_union, mem_filter, mem_filter, mem_filter] at hi
            rw [mem_filter]
            rcases hi with hi | hi
            · exact ⟨hi.1, Dvd.dvd.mul_right hi.2 m⟩
            · exact ⟨hi.1.1, Dvd.dvd.mul_left hi.2 M⟩
          have hdisj : Disjoint (T.filter fun i => u i ∣ M) ((T.filter fun i => ¬ u i ∣ M).filter
              fun i => u i ∣ m) := by
            rw [Finset.disjoint_left]
            intro i hi hi'
            rw [mem_filter] at hi
            rw [mem_filter, mem_filter] at hi'
            exact hi'.1.2 hi.2
          have hsum : G + ∑ i ∈ (T.filter fun i => ¬ u i ∣ M) with u i ∣ m, c i
              ≤ ∑ i ∈ T with u i ∣ M * m, c i := by
            rw [hGdef, ← Finset.sum_union hdisj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun i hi _ => hc i (mem_filter.mp hi).1)
          rw [hrem] at hm3
          push_cast at hM3 hG ⊢
          nlinarith
  obtain ⟨M, h1, h2, h3⟩ := aux r le_rfl
  exact ⟨M, h1, h2, h3⟩

/-- The product gain lemma: if every `val i ∈ [1, x]` factors as `u₁ ⋯ u_j · b` with all
`u_t ≥ r`, some `1 ≤ n ≤ (2x)^(r j + 1)` is divisible by `val i` for indices of total weight at
least `(1/2) (r/4)^j ∑ c i / val i`. -/
theorem product_gain {ι : Type*} (x r : ℕ) (hx : 1 ≤ x) (hr : 1 ≤ r) (j : ℕ) :
    ∀ (T : Finset ι) (val : ι → ℕ) (c : ι → ℝ),
      (∀ i ∈ T, 1 ≤ val i ∧ val i ≤ x ∧ Fac r j (val i)) → (∀ i ∈ T, 0 ≤ c i) →
      ∃ n, 1 ≤ n ∧ n ≤ (2 * x) ^ (r * j + 1) ∧
        (1 / 2 : ℝ) * (r / 4 : ℝ) ^ j * ∑ i ∈ T, c i / val i ≤ ∑ i ∈ T with val i ∣ n, c i := by
  classical
  induction j with
  | zero =>
    intro T val c hval hc
    obtain ⟨m, hm1, hm2, hm3⟩ := first_moment T val c x hx
      (fun i hi => ⟨(hval i hi).1, (hval i hi).2.1⟩) hc
    refine ⟨m, hm1, by simpa using hm2, ?_⟩
    simpa using hm3
  | succ j ih =>
    intro T val c hval hc
    have hfac : ∀ i ∈ T, ∃ u b, val i = u * b ∧ r ≤ u ∧ Fac r j b := fun i hi => (hval i hi).2.2
    choose! u b hub using hfac
    have hupos : ∀ i ∈ T, 1 ≤ u i := fun i hi => le_trans hr (hub i hi).2.1
    have hbpos : ∀ i ∈ T, 1 ≤ b i := by
      intro i hi
      have h1 := (hval i hi).1
      rw [(hub i hi).1] at h1
      exact Nat.pos_of_mul_pos_left h1
    have hule : ∀ i ∈ T, u i ≤ x := by
      intro i hi
      have h1 := (hval i hi).2.1
      rw [(hub i hi).1] at h1
      exact le_trans (Nat.le_mul_of_pos_right _ (hbpos i hi)) h1
    have hble : ∀ i ∈ T, b i ≤ x := by
      intro i hi
      have h1 := (hval i hi).2.1
      rw [(hub i hi).1] at h1
      exact le_trans (Nat.le_mul_of_pos_left _ (hupos i hi)) h1
    obtain ⟨M, hM1, hM2, hM3⟩ := block_gain T u (fun i => c i / b i) x r hx hr
      (fun i hi => ⟨(hub i hi).2.1, hule i hi⟩)
      (fun i hi => div_nonneg (hc i hi) (Nat.cast_nonneg _))
    obtain ⟨n', hn1, hn2, hn3⟩ := ih (T.filter fun i => u i ∣ M) b c
      (fun i hi => ⟨hbpos i (mem_filter.mp hi).1, hble i (mem_filter.mp hi).1,
        (hub i (mem_filter.mp hi).1).2.2⟩)
      (fun i hi => hc i (mem_filter.mp hi).1)
    refine ⟨M * n', Nat.mul_pos hM1 hn1, ?_, ?_⟩
    · calc M * n' ≤ (2 * x) ^ r * (2 * x) ^ (r * j + 1) := Nat.mul_le_mul hM2 hn2
        _ = (2 * x) ^ (r * (j + 1) + 1) := by rw [← pow_add]; ring_nf
    · have hsub : (T.filter fun i => u i ∣ M).filter (fun i => b i ∣ n')
          ⊆ T.filter fun i => val i ∣ M * n' := by
        intro i hi
        rw [mem_filter, mem_filter] at hi
        rw [mem_filter]
        refine ⟨hi.1.1, ?_⟩
        rw [(hub i hi.1.1).1]
        exact mul_dvd_mul hi.1.2 hi.2
      have hsum : ∑ i ∈ (T.filter fun i => u i ∣ M) with b i ∣ n', c i
          ≤ ∑ i ∈ T with val i ∣ M * n', c i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hc i (mem_filter.mp hi).1)
      have hrw : ∑ i ∈ T, c i / val i = ∑ i ∈ T, c i / b i / u i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(hub i hi).1]
        push_cast
        rw [div_div, mul_comm]
      rw [hrw]
      have hr0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (r / 4 : ℝ) ^ j := by positivity
      calc (1 / 2 : ℝ) * (r / 4 : ℝ) ^ (j + 1) * ∑ i ∈ T, c i / b i / u i
          = (1 / 2 : ℝ) * (r / 4 : ℝ) ^ j * ((r / 4 : ℝ) * ∑ i ∈ T, c i / b i / u i) := by ring
        _ ≤ (1 / 2 : ℝ) * (r / 4 : ℝ) ^ j * ∑ i ∈ T with u i ∣ M, c i / b i :=
          mul_le_mul_of_nonneg_left hM3 hr0
        _ ≤ ∑ i ∈ (T.filter fun i => u i ∣ M) with b i ∣ n', c i := hn3
        _ ≤ ∑ i ∈ T with val i ∣ M * n', c i := hsum

end JSP000361
