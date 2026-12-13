import JSP000361

/-! Verification entry: statement check and axiom audit for the target theorem. -/

open Filter Finset in
open scoped Classical in
/-- The statement of Erdős Problem 444 as recorded in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/444.lean`), restated against Mathlib only, with
`JSP000361.divisorCount` unfolded to its definition. -/
example : ∀ A : Set ℕ, A.Infinite → ∀ k : ℕ,
    atTop.limsup (fun x : ℝ ↦ (((Ico 1 ⌈x⌉₊).sup (fun n => #{a ∈ n.divisors | a ∈ A}) /
      (∑ n ∈ Ico 1 ⌈x⌉₊ with n ∈ A, (n : ℝ)⁻¹) ^ k : ℝ) : EReal)) = ⊤ :=
  JSP000361.erdos_444

#check @JSP000361.erdos_444
#print axioms JSP000361.erdos_444
#print axioms JSP000361.unbounded_ratio
