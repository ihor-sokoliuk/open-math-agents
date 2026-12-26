import OMAReductions.R_Erdos891_erdos_891_R2
import Mathlib

/-! # Structured exceptional windows in primorial lifting

Following the prior single-prime dilation observation, use every positive
dilation through the next prime and every translated subinterval on which it fits.
The open part is restricted to windows around smooth primorial multiples.
-/
namespace OMA.R_Erdos891_erdos_891_R2_H2_R2

open Nat Finset Filter
open scoped ArithmeticFunction.omega

/-- Seek one more distinct prime only on smooth centers exhibiting all the
forced dilation witnesses. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ᶠ n in atTop, ∃ m ∈ Ico n (n+∏ i ∈ range k, i.nth Nat.Prime), k < ω m) →
    let P := ∏ i ∈ range k, i.nth Nat.Prime
    let q := k.nth Nat.Prime
    let L := P*q
    let primes := (range (k+1)).image (Nat.nth Nat.Prime)
    ∀ᶠ t : ℕ in atTop, t.primeFactors ⊆ primes → ∀ s : ℕ, s<L →
      let n := L*t-s
      (∀ d : ℕ, 0<d → d≤q → ∀ h : ℕ, h+d*P≤L →
        ∃ j : ℕ, d*j ∈ Ico (n+h) (n+h+d*P) ∧ ω j=k+1 ∧ ω (d*j)=k+1 ∧
          d*(∏ r ∈ d.primeFactors, r) ∣ d*j) →
      ∃ m ∈ Ico n (n+L), k+1 < ω m

/-- The unique primorial multiple has precisely the first k+1 prime divisors;
every sliding window contains a witness divisible by d times its radical. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ᶠ n in atTop, ∃ m ∈ Ico n (n+∏ i ∈ range k, i.nth Nat.Prime), k < ω m) →
    let P := ∏ i ∈ range k, i.nth Nat.Prime
    let q := k.nth Nat.Prime
    let L := P*q
    let primes := (range (k+1)).image (Nat.nth Nat.Prime)
    ∀ᶠ n in atTop, (∀ m ∈ Ico n (n+L), ω m ≤ k+1) →
      ∃ t s : ℕ, n+s=L*t ∧ s<L ∧ t.primeFactors ⊆ primes ∧
        (L*t).primeFactors=primes ∧ (∀ z ∈ Ico n (n+L), L ∣ z → z=L*t) ∧
        ∀ d : ℕ, 0<d → d≤q → ∀ h : ℕ, h+d*P≤L →
        ∃ j : ℕ, d*j ∈ Ico (n+h) (n+h+d*P) ∧ ω j=k+1 ∧ ω (d*j)=k+1 ∧
          d*(∏ r ∈ d.primeFactors, r) ∣ d*j

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_R2.H2 := by
  intro rule structural k hk prev
  let P := ∏ i ∈ range k, i.nth Nat.Prime
  let q := k.nth Nat.Prime
  let L := P*q
  have pp : 0<P := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  have lp : 0<L := Nat.mul_pos pp (Nat.prime_nth_prime k).pos
  obtain ⟨T,hT⟩ := eventually_atTop.1 (rule k hk prev)
  have eventual : ∀ᶠ n in atTop, ∃ m ∈ Ico n (n+L), k+1 < ω m := by
    filter_upwards [structural k hk prev,eventually_ge_atTop (L*T)] with n facts big
    by_contra! bad
    obtain ⟨t,s,center,sl,smooth,_,_,hits⟩ := facts bad
    change n+s=L*t at center
    have ge : T≤t := Nat.le_of_mul_le_mul_left (show L*T≤L*t by omega) lp
    have eq : L*t-s=n := by omega
    have claim := hT t ge smooth s sl
    change ((∀ d : ℕ, 0<d → d≤q → ∀ h : ℕ, h+d*P≤L →
        ∃ j : ℕ, d*j ∈ Ico (L*t-s+h) (L*t-s+h+d*P) ∧ ω j=k+1 ∧ ω (d*j)=k+1 ∧
          d*(∏ r ∈ d.primeFactors, r) ∣ d*j) →
      ∃ m ∈ Ico (L*t-s) (L*t-s+L), k+1 < ω m) at claim
    rw [eq] at claim
    obtain ⟨m,mem,more⟩ := claim hits
    exact (not_lt_of_ge (bad m mem)) more
  simpa only [Finset.prod_range_succ, L, P, q] using eventual

end OMA.R_Erdos891_erdos_891_R2_H2_R2
