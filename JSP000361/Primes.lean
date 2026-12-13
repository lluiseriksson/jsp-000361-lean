/-
JSP-000361 (Erdős Problem 444): an elementary bound for the reciprocal sum of the primes,
`∑_{p < 2^(2^L)} 1/p ≤ 6 L`.
-/
import JSP000361.Defs

namespace JSP000361

open Finset

/-- `∑_{p < N, p prime} 1/p`. -/
noncomputable def primeSum (N : ℕ) : ℝ := ∑ p ∈ Ico 1 N with p.Prime, (p : ℝ)⁻¹

theorem primeSum_nonneg (N : ℕ) : 0 ≤ primeSum N := by
  unfold primeSum
  positivity

/-- The primes in `[z, z^2)` have reciprocal sum at most `6` when `z = 2^e`, `e ≥ 1`. -/
theorem prime_block_le (e : ℕ) (he : 1 ≤ e) :
    ∑ p ∈ Ico ((2 : ℕ) ^ e) (((2 : ℕ) ^ e) ^ 2) with p.Prime, (p : ℝ)⁻¹ ≤ 6 := by
  set z : ℕ := 2 ^ e with hz
  set B := (Ico z (z ^ 2)).filter Nat.Prime with hB
  have hzpos : 1 ≤ z := Nat.one_le_two_pow
  -- the product map is injective on `[1, z) × B`
  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * q.2) (↑(Ico 1 z ×ˢ B) : Set (ℕ × ℕ)) := by
    rintro ⟨s, p⟩ hsp ⟨s', p'⟩ hsp' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Ico, hB, mem_filter] at hsp hsp'
    simp only at heq
    obtain ⟨⟨hs1, hs2⟩, ⟨hp1, hp2⟩, hp⟩ := hsp
    obtain ⟨⟨hs1', hs2'⟩, ⟨hp1', hp2'⟩, hp'⟩ := hsp'
    have hdvd : p ∣ s' * p' := ⟨s, by rw [← heq, mul_comm]⟩
    have hpp : p = p' := by
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
      · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
      · exact (Nat.prime_dvd_prime_iff_eq hp hp').mp h
    subst hpp
    have : s = s' := Nat.eq_of_mul_eq_mul_right hp.pos heq
    rw [this]
  have himg : (Ico 1 z ×ˢ B).image (fun q : ℕ × ℕ => q.1 * q.2) ⊆ Ico 1 (z ^ 3) := by
    intro m hm
    rw [mem_image] at hm
    obtain ⟨⟨s, p⟩, hsp, rfl⟩ := hm
    simp only [mem_product, mem_Ico, hB, mem_filter] at hsp
    obtain ⟨⟨hs1, hs2⟩, ⟨hp1, hp2⟩, hp⟩ := hsp
    rw [mem_Ico]
    refine ⟨Nat.mul_pos hs1 hp.pos, ?_⟩
    calc s * p < z * z ^ 2 := Nat.mul_lt_mul'' hs2 hp2
      _ = z ^ 3 := by ring
  have hprod : hsum z * ∑ p ∈ B, (p : ℝ)⁻¹ ≤ hsum (z ^ 3) := by
    unfold hsum
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have h1 : ∑ q ∈ Ico 1 z ×ˢ B, ((q.1 : ℝ)⁻¹ * (q.2 : ℝ)⁻¹)
        = ∑ m ∈ (Ico 1 z ×ˢ B).image (fun q : ℕ × ℕ => q.1 * q.2), (m : ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun q _ => ?_
      push_cast
      rw [mul_inv]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => by positivity)
  have hlow : (e : ℝ) / 2 ≤ hsum z := le_hsum_two_pow e
  have hup : hsum (z ^ 3) ≤ ((e * 3 : ℕ) : ℝ) := by
    rw [hz, ← pow_mul]
    exact hsum_two_pow_le (e * 3)
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hBnn : 0 ≤ ∑ p ∈ B, (p : ℝ)⁻¹ := by positivity
  push_cast at hup
  by_contra hcon
  push Not at hcon
  have : (e : ℝ) / 2 * 6 < hsum z * ∑ p ∈ B, (p : ℝ)⁻¹ := by
    calc (e : ℝ) / 2 * 6 < (e : ℝ) / 2 * ∑ p ∈ B, (p : ℝ)⁻¹ := by
          apply mul_lt_mul_of_pos_left hcon; positivity
      _ ≤ hsum z * ∑ p ∈ B, (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hlow hBnn
  linarith

theorem primeSum_succ (L : ℕ) :
    primeSum (2 ^ 2 ^ (L + 1)) = primeSum (2 ^ 2 ^ L)
      + ∑ p ∈ Ico ((2 : ℕ) ^ 2 ^ L) (((2 : ℕ) ^ 2 ^ L) ^ 2) with p.Prime, (p : ℝ)⁻¹ := by
  unfold primeSum
  have h2 : ((2 : ℕ) ^ 2 ^ L) ^ 2 = 2 ^ 2 ^ (L + 1) := by
    rw [← pow_mul, ← pow_succ]
  rw [h2, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [sum_Ico_consecutive _ Nat.one_le_two_pow
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- `∑_{p < 2^(2^L)} 1/p ≤ 6 L`. -/
theorem primeSum_le (L : ℕ) : primeSum (2 ^ 2 ^ L) ≤ 6 * L := by
  induction L with
  | zero =>
    have : primeSum (2 ^ 2 ^ 0) = 0 := by
      unfold primeSum
      apply Finset.sum_eq_zero
      intro p hp
      rw [mem_filter, mem_Ico] at hp
      have : p = 1 := by
        have := hp.1.2
        norm_num at this
        omega
      rw [this] at hp
      exact absurd hp.2 Nat.not_prime_one
    rw [this]; simp
  | succ L ih =>
    rw [primeSum_succ]
    have := prime_block_le (2 ^ L) Nat.one_le_two_pow
    push_cast
    linarith

end JSP000361
