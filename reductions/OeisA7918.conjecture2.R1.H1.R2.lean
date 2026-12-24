import OMAReductions.R_OeisA7918_conjecture2_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# A prime-exponent correction for the strict gap interval

Work with the open interval (p,p+(log p)²). Every proper prime power is
an ℓ-th power for some prime ℓ. Each such ℓ can occur for at most one
integer in the interval. The remaining analytic premise asks for total
von Mangoldt mass above the short list of applicable reciprocal weights.
The second child bounds all nonprime mass without a distributional input.
The original cutoff and strict endpoints follow @mbilenko03's parent R1.
-/
namespace OMA.R_OeisA7918_conjecture2_R1_H1_R2
open Finset ArithmeticFunction

/-- Positive primes in this interval contribute after the explicit correction. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 4*10^18≤p →
  let I := (Ioo p (2*p)).filter (fun n : ℕ => (n:ℝ)<p+Real.log p^2)
  let J := (Icc 2 (2*p).log2).filter (fun k => k.Prime ∧
    ∃ a ∈ Icc 2 (2*p), IsPrimePow a ∧ a^k∈I)
  (∑ k∈J, Real.log ((p:ℝ)+Real.log p^2)/(k:ℝ)) < ∑ n∈I,vonMangoldt n

/-- Unconditional bound for the total contribution from nonprimes. -/
def H2 : Prop := ∀ p : ℕ, 4*10^18≤p →
  let I := (Ioo p (2*p)).filter (fun n : ℕ => (n:ℝ)<p+Real.log p^2)
  let J := (Icc 2 (2*p).log2).filter (fun k => k.Prime ∧
    ∃ a ∈ Icc 2 (2*p), IsPrimePow a ∧ a^k∈I)
  (∑ n ∈ I.filter (fun n => ¬n.Prime),vonMangoldt n) ≤ ∑ k∈J,Real.log ((p:ℝ)+Real.log p^2)/(k:ℝ)

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R1.H1 := by
  intro analytic proved p hp big
  let I := (Ioo p (2*p)).filter (fun n : ℕ => (n:ℝ)<p+Real.log p^2)
  have mass := analytic p hp big
  have cap := proved p big
  by_contra! absent
  have ex : I.filter (fun n => ¬n.Prime)=I := by
    apply filter_true_of_mem
    intro x hx prime
    obtain ⟨inside,strict⟩ := mem_filter.mp hx
    exact (not_le_of_gt strict) (absent x prime (mem_Ioo.mp inside).1)
  change (∑ n∈I.filter (fun n => ¬n.Prime),vonMangoldt n) ≤ _ at cap
  rw [ex] at cap
  exact (not_lt_of_ge cap) mass

end OMA.R_OeisA7918_conjecture2_R1_H1_R2
