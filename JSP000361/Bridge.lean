/-
JSP-000361 (Erdős Problem 444): statement bridge.

The statement of Erdős Problem 444 written against Mathlib only, with `d_A(n)` spelled out as
the number of divisors of `n` lying in `A`. It is literally the statement recorded in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/444.lean`) with the
definition `divisorCount` unfolded.
-/
import JSP000361.Main

namespace JSP000361.Bridge

open Filter Finset

open scoped Classical in
/-- Erdős Problem 444, stated with Mathlib notions only. -/
theorem erdos_444_statement : ∀ A : Set ℕ, A.Infinite → ∀ k : ℕ,
    atTop.limsup (fun x : ℝ ↦ (((Ico 1 ⌈x⌉₊).sup (fun n => #{a ∈ n.divisors | a ∈ A}) /
      (∑ n ∈ Ico 1 ⌈x⌉₊ with n ∈ A, (n : ℝ)⁻¹) ^ k : ℝ) : EReal)) = ⊤ :=
  JSP000361.erdos_444

end JSP000361.Bridge
