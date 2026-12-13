# JSP-000361: Lean 4 formalization of Erdős Problem 444

A complete Lean 4 (`v4.34.1`, Mathlib `v4.34.1`) formalization of **Erdős Problem 444**
(Justin Sun Prize catalog entry **JSP-000361**).

Let `A ⊆ ℕ` be infinite and let `d_A(n)` count the `a ∈ A` which divide `n`. Then, for every `k`,

```
limsup_{x → ∞}  max_{n < x} d_A(n) / (∑_{a ∈ A ∩ [1, x)} 1/a)^k  =  ∞.
```

The question was asked by Erdős and Graham (1980, p. 88) and answered affirmatively by
Erdős and Sárközy.

## Main theorem

`JSP000361/Main.lean`, with the statement taken verbatim from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/444.lean`):

```lean
noncomputable def divisorCount (A : Set ℕ) (n : ℕ) : ℕ :=
  #{a ∈ n.divisors | a ∈ A}

theorem erdos_444 : ∀ A : Set ℕ, A.Infinite → ∀ k : ℕ,
    atTop.limsup (fun x : ℝ ↦ (((Ico 1 ⌈x⌉₊).sup (divisorCount A) /
      (∑ n ∈ Ico 1 ⌈x⌉₊ with n ∈ A, (n : ℝ)⁻¹) ^ k : ℝ) : EReal)) = ⊤
```

The quantitative core is `JSP000361.unbounded_ratio`: for every real `C` and every `N0` there is
`N ≥ N0` with `S_A(N) > 0` and `D_A(N) > C * S_A(N)^k`, where
`D_A(N) = max_{1 ≤ n < N} d_A(n)` and `S_A(N) = ∑_{a ∈ A, 1 ≤ a < N} 1/a`.

## Proof overview

The proof is elementary and self-contained (no analytic number theory beyond dyadic bounds for
harmonic sums). It argues by contradiction from `D_A(N) ≤ C * S_A(N)^k` for all large `N`, working
at the scales `x_L = 2^(2^L)` with the parameter `r = 2^L`.

1. **Harmonic bounds (`Defs.lean`).** `m/2 ≤ ∑_{1 ≤ a < 2^m} 1/a ≤ m`.
2. **Gain lemmas (`Gain.lean`).**
   * `first_moment`: for weights `c i ≥ 0` and labels `u i ≤ x`, some `m ≤ 2x` is divisible by
     `u i` for indices of total weight at least `(1/2) ∑ c i / u i`.
   * `block_gain`: iterating this greedily `r` times gives `M ≤ (2x)^r` with weight at least
     `(r/4) ∑ c i / u i`, provided all `u i ≥ r`.
   * `product_gain`: by induction on `j`, if every value factors as `u₁ ⋯ u_j · b` with all
     `u_t ≥ r` (the predicate `Fac r j`), some `n ≤ (2x)^(r j + 1)` gains a factor
     `(1/2) (r/4)^j`.
3. **Primes (`Primes.lean`).** `∑_{p < 2^(2^L)} 1/p ≤ 6 L`, proved by comparing
   `(∑_{s < z} 1/s) (∑_{z ≤ p < z²} 1/p)` with `∑_{m < z³} 1/m` (the products `s p` are distinct).
4. **Exceptional set (`Structure.lean`).** The integers below `x_L` without a `j` fold
   factorisation into factors `≥ r` have reciprocal sum at most `L (1 + 8 L)^j`. The key step
   writes such an integer as `u b`, where `u` is its least divisor `≥ r`; such `u` is either
   `< r²` or prime.
5. **Dense case (`Dense.lean`).** If `S_A(x_L)^(2k) ≥ 2^L` for a large `L`, the gain lemma with
   `j = 2k + 1` produces `n < 2^m`, `m ≤ 5 j r²`, with `d_A(n) ≥ (r/4)^j / 4`, contradicting
   `D_A(2^m) ≤ C * m^k`.
6. **Sparse case (`Sparse.lean`).** Otherwise `S_A(x_L)^(2k) < 2^L` for all large `L`. Taking `n`
   to be the product of the elements of `A` below `x_L` shows `A` has fewer than `4 C² 2^L`
   elements below `x_L`, so `S_A` is bounded.
7. **Conclusion (`Main.lean`).** A bounded `S_A` makes `D_A` bounded, but `D_A` is unbounded for
   every infinite `A` (take the product of many elements). The `EReal` limsup statement follows.

## Verification

```bash
lake exe cache get
lake build
lake env lean Check.lean
lake env leanchecker JSP000361
```

Expected axiom output of `Check.lean`:

```
'JSP000361.erdos_444' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000361.unbounded_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'JSP000361.Bridge.erdos_444_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`JSP000361/Bridge.lean` restates the theorem against Mathlib only, with `divisorCount` unfolded.
The sources contain no `sorry`, `admit`, `native_decide`, custom axioms or `set_option`.

## Attribution

* **Problem.** P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial
  number theory*, Monographies de L'Enseignement Mathématique (1980), p. 88;
  [erdosproblems.com/444](https://www.erdosproblems.com/444).
* **Mathematical solution.** P. Erdős and A. Sárközy, *Some asymptotic formulas on generalized
  divisor functions. IV*, Studia Sci. Math. Hungar. 15 (1980), 467 to 479. Page 468 of that paper
  records the stronger bound `limsup D_A(x) / exp(c (log f_A(x))²) = ∞` whenever `f_A(x) → ∞`
  (formula (1), from Part II of the series), which implies the statement above.
* **Lean formalization.** Lluis Eriksson ([lluiseriksson](https://github.com/lluiseriksson)).
  The formal proof follows an independent elementary argument and was developed with AI
  assistance (Anthropic Claude).
* **Formal statement.** The theorem statement and the definition `divisorCount` follow
  `google-deepmind/formal-conjectures` (Apache 2.0). No proof code from any other repository was
  used or consulted.
