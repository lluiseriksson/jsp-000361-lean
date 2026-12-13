/-
JSP-000361 (Erdős Problem 444): the integers without a `j`-fold factorisation into factors `≥ r`
have small reciprocal sum.
-/
import JSP000361.Gain
import JSP000361.Primes

namespace JSP000361

open Finset

open scoped Classical in
/-- The integers in `[1, x)` which are not of the form `u₁ ⋯ u_j · b` with all `u_t ≥ r`. -/
noncomputable def excSet (r j x : ℕ) : Finset ℕ := (Ico 1 x).filter fun a => ¬ Fac r j a

/-- Reciprocal sum of `excSet`. -/
noncomputable def excSum (r j x : ℕ) : ℝ := ∑ a ∈ excSet r j x, (a : ℝ)⁻¹

/-- `u ≥ r` and all proper divisors of `u` are `< r`. -/
def IsMin (r u : ℕ) : Prop := r ≤ u ∧ ∀ d ∈ Ico 1 u, d ∣ u → d < r

open scoped Classical in
/-- The integers `u ∈ [1, x)` with `u ≥ r` all of whose proper divisors are `< r`. -/
noncomputable def minSet (r x : ℕ) : Finset ℕ := (Ico 1 x).filter (IsMin r)

theorem mem_minSet {r x u : ℕ} :
    u ∈ minSet r x ↔ (1 ≤ u ∧ u < x) ∧ r ≤ u ∧ ∀ d ∈ Ico 1 u, d ∣ u → d < r := by
  classical
  unfold minSet
  rw [Finset.mem_filter, mem_Ico, IsMin]

/-- Reciprocal sum of `minSet`. -/
noncomputable def minSum (r x : ℕ) : ℝ := ∑ u ∈ minSet r x, (u : ℝ)⁻¹

theorem excSum_nonneg (r j x : ℕ) : 0 ≤ excSum r j x := by
  unfold excSum; positivity

theorem minSum_nonneg (r x : ℕ) : 0 ≤ minSum r x := by
  unfold minSum; positivity

theorem excSet_zero (r x : ℕ) : excSet r 0 x = ∅ := by
  classical
  unfold excSet
  rw [Finset.filter_eq_empty_iff]
  intro a _ h
  exact h trivial

theorem excSet_succ_subset (r j x : ℕ) :
    excSet r (j + 1) x ⊆
      Ico 1 r ∪ (minSet r x ×ˢ excSet r j x).image (fun q : ℕ × ℕ => q.1 * q.2) := by
  classical
  intro a ha
  unfold excSet at ha
  rw [mem_filter, mem_Ico] at ha
  obtain ⟨⟨ha1, hax⟩, hnf⟩ := ha
  rw [mem_union]
  by_cases har : a < r
  · left; rw [mem_Ico]; exact ⟨ha1, har⟩
  · right
    push Not at har
    have hex : ∃ u, r ≤ u ∧ u ∣ a := ⟨a, har, dvd_rfl⟩
    set u := Nat.find hex with hu
    obtain ⟨hur, hua⟩ := Nat.find_spec hex
    have hupos : 1 ≤ u := Nat.pos_of_dvd_of_pos hua ha1
    have hule : u ≤ a := Nat.le_of_dvd ha1 hua
    obtain ⟨b, hb⟩ := hua
    have hbpos : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [h0] at hb; omega
      · exact h0
    have hble : b ≤ a := by
      rw [hb]; exact Nat.le_mul_of_pos_left _ hupos
    rw [mem_image]
    refine ⟨(u, b), ?_, hb.symm⟩
    rw [mem_product]
    constructor
    · rw [mem_minSet]
      refine ⟨⟨hupos, by omega⟩, hur, ?_⟩
      intro d hd hdu
      rw [mem_Ico] at hd
      by_contra hdr
      push Not at hdr
      have : u ≤ d := Nat.find_min' hex ⟨hdr, hdu.trans ⟨b, hb⟩⟩
      omega
    · unfold excSet
      rw [mem_filter, mem_Ico]
      refine ⟨⟨hbpos, by omega⟩, ?_⟩
      intro hfb
      exact hnf ⟨u, b, hb, hur, hfb⟩

/-- Recursive bound for the exceptional mass. -/
theorem excSum_succ_le (r j x : ℕ) :
    excSum r (j + 1) x ≤ hsum r + minSum r x * excSum r j x := by
  classical
  have h1 : excSum r (j + 1) x ≤
      ∑ a ∈ Ico 1 r ∪ (minSet r x ×ˢ excSet r j x).image (fun q : ℕ × ℕ => q.1 * q.2),
        (a : ℝ)⁻¹ := by
    unfold excSum
    exact Finset.sum_le_sum_of_subset_of_nonneg (excSet_succ_subset r j x)
      (fun i _ _ => by positivity)
  have h2 : ∑ a ∈ Ico 1 r ∪ (minSet r x ×ˢ excSet r j x).image (fun q : ℕ × ℕ => q.1 * q.2),
        (a : ℝ)⁻¹ ≤ hsum r
        + ∑ a ∈ (minSet r x ×ˢ excSet r j x).image (fun q : ℕ × ℕ => q.1 * q.2), (a : ℝ)⁻¹ := by
    have := Finset.sum_union_inter (s₁ := Ico 1 r)
      (s₂ := (minSet r x ×ˢ excSet r j x).image (fun q : ℕ × ℕ => q.1 * q.2))
      (f := fun a : ℕ => (a : ℝ)⁻¹)
    have hnn : 0 ≤ ∑ a ∈ Ico 1 r ∩
        (minSet r x ×ˢ excSet r j x).image (fun q : ℕ × ℕ => q.1 * q.2), (a : ℝ)⁻¹ := by
      positivity
    unfold hsum
    linarith
  have h3 : ∑ a ∈ (minSet r x ×ˢ excSet r j x).image (fun q : ℕ × ℕ => q.1 * q.2), (a : ℝ)⁻¹
      ≤ minSum r x * excSum r j x := by
    unfold minSum excSum
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have := Finset.sum_image_le_of_nonneg (s := minSet r x ×ˢ excSet r j x)
      (g := fun q : ℕ × ℕ => q.1 * q.2) (f := fun a : ℕ => (a : ℝ)⁻¹)
      (fun a _ => by positivity)
    refine this.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    rw [mul_inv]
  linarith

/-- Closed form of the recursive bound. -/
theorem excSum_le (r j x : ℕ) : excSum r j x ≤ hsum r * (1 + minSum r x) ^ j := by
  induction j with
  | zero =>
    unfold excSum
    rw [excSet_zero]
    simp only [sum_empty, pow_zero, mul_one]
    exact hsum_nonneg r
  | succ j ih =>
    have h1 := excSum_succ_le r j x
    have hm := minSum_nonneg r x
    have hh := hsum_nonneg r
    have hp : (1 : ℝ) ≤ (1 + minSum r x) ^ j := one_le_pow₀ (by linarith)
    have h2 : minSum r x * excSum r j x ≤ minSum r x * (hsum r * (1 + minSum r x) ^ j) :=
      mul_le_mul_of_nonneg_left ih hm
    have h3 : hsum r ≤ hsum r * (1 + minSum r x) ^ j := by nlinarith
    rw [pow_succ]
    nlinarith

/-- Elements of `minSet` above `r^2` are prime. -/
theorem minSet_subset (r x : ℕ) (hr : 2 ≤ r) :
    minSet r x ⊆ Ico 1 (r ^ 2) ∪ (Ico 1 x).filter Nat.Prime := by
  classical
  intro u hu
  rw [mem_minSet] at hu
  obtain ⟨⟨hu1, hux⟩, hur, hmin⟩ := hu
  rw [mem_union, mem_Ico, mem_filter, mem_Ico]
  by_cases hlt : u < r ^ 2
  · left; exact ⟨hu1, hlt⟩
  · right
    push Not at hlt
    refine ⟨⟨hu1, hux⟩, ?_⟩
    by_contra hnp
    have hu2 : 2 ≤ u := by nlinarith
    have hp := Nat.minFac_prime (n := u) (by omega)
    have hpd := Nat.minFac_dvd u
    have hpne : u.minFac ≠ u := by
      intro h
      exact hnp (h ▸ hp)
    have hple : u.minFac ≤ u := Nat.le_of_dvd (by omega) hpd
    have hplt : u.minFac < r :=
      hmin _ (mem_Ico.mpr ⟨hp.pos, lt_of_le_of_ne hple hpne⟩) hpd
    have hvd : u / u.minFac ∣ u := Nat.div_dvd_of_dvd hpd
    have hmul : u.minFac * (u / u.minFac) = u := Nat.mul_div_cancel' hpd
    have hvpos : 1 ≤ u / u.minFac := Nat.div_pos hple hp.pos
    have hvlt : u / u.minFac < u := Nat.div_lt_self (by omega) hp.one_lt
    have hvr : u / u.minFac < r := hmin _ (mem_Ico.mpr ⟨hvpos, hvlt⟩) hvd
    have : u < r * r := by
      calc u = u.minFac * (u / u.minFac) := hmul.symm
        _ < r * r := Nat.mul_lt_mul'' hplt hvr
    nlinarith

theorem minSum_le (r x : ℕ) (hr : 2 ≤ r) : minSum r x ≤ hsum (r ^ 2) + primeSum x := by
  classical
  unfold minSum
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (minSet_subset r x hr)
    (f := fun a : ℕ => (a : ℝ)⁻¹) (fun i _ _ => by positivity)
  have h2 := Finset.sum_union_inter (s₁ := Ico 1 (r ^ 2))
      (s₂ := (Ico 1 x).filter Nat.Prime) (f := fun a : ℕ => (a : ℝ)⁻¹)
  have hnn : 0 ≤ ∑ a ∈ Ico 1 (r ^ 2) ∩ (Ico 1 x).filter Nat.Prime, (a : ℝ)⁻¹ := by positivity
  unfold hsum primeSum
  linarith

/-- The exceptional mass at scale `x = 2^(2^L)`, `r = 2^L` is at most `L (1 + 8 L)^j`. -/
theorem excSum_scale_le (L j : ℕ) (hL : 1 ≤ L) :
    excSum (2 ^ L) j (2 ^ 2 ^ L) ≤ L * (1 + 8 * L : ℝ) ^ j := by
  have hr : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have h1 := excSum_le (2 ^ L) j (2 ^ 2 ^ L)
  have h2 := minSum_le (2 ^ L) (2 ^ 2 ^ L) hr
  have h3 : hsum ((2 ^ L) ^ 2) ≤ ((L * 2 : ℕ) : ℝ) := by
    rw [← pow_mul]; exact hsum_two_pow_le (L * 2)
  have h4 := primeSum_le L
  have h5 : hsum (2 ^ L) ≤ L := hsum_two_pow_le L
  have h6 := minSum_nonneg (2 ^ L) (2 ^ 2 ^ L)
  push_cast at h3
  have h7 : minSum (2 ^ L) (2 ^ 2 ^ L) ≤ 8 * L := by linarith
  have h8 : (1 + minSum (2 ^ L) (2 ^ 2 ^ L)) ^ j ≤ (1 + 8 * L : ℝ) ^ j :=
    pow_le_pow_left₀ (by linarith) (by linarith) j
  calc excSum (2 ^ L) j (2 ^ 2 ^ L) ≤ hsum (2 ^ L) * (1 + minSum (2 ^ L) (2 ^ 2 ^ L)) ^ j := h1
    _ ≤ L * (1 + 8 * L : ℝ) ^ j :=
      mul_le_mul h5 h8 (by positivity) (by positivity)

end JSP000361
