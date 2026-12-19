import OMAReductions.R_oeis_a225302_R1

/-! # The least survivor of a finite prime sieve for A225302

H1 asks for a survivor after removing proper prime factors through any cutoff.
H2 bounds the least survivor at one cutoff for each remaining parameter.
The square bound forces each surviving value to be prime. Allowing a sieving
prime to equal the value retains genuine prime triples at every cutoff.
-/

-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a225302_R1_H2_R1
open OMA.S_oeis_a225302

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 3 ≠ 1 → ∀ B : ℕ, ∃ t : ℕ, 3 ≤ t ∧
    ∀ a ∈ [t, n * (t - 1) - 1, n * (t + 1) + 1],
      ∀ q : ℕ, q.Prime → q ≤ B → q ∣ a → a = q

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n % 3 ≠ 1 → ¬ Witness n 2 → ¬ Witness n 3 →
    ∃ B : ℕ, let t := sInf {t : ℕ | 3 ≤ t ∧
      ∀ a ∈ [t, n * (t - 1) - 1, n * (t + 1) + 1],
        ∀ q : ℕ, q.Prime → q ≤ B → q ∣ a → a = q}
    n * (t + 1) + 1 ≤ B ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a225302_R1.H2 := by
  intro hs hb n hn hnone
  have notTwo : ¬ Witness n 2 := fun h => hnone ⟨2, h⟩
  have notThree : ¬ Witness n 3 := fun h => hnone ⟨3, h⟩
  have nlarge : 2 ≤ n := by
    by_contra! h
    have : n = 1 := by omega
    subst n
    exact hnone ⟨5, by unfold Witness; decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hbad
    obtain ⟨B, hB⟩ := hb n nlarge hbad notTwo notThree
    let S : Set ℕ := {t : ℕ | 3 ≤ t ∧
      ∀ a ∈ [t, n * (t - 1) - 1, n * (t + 1) + 1],
        ∀ q : ℕ, q.Prime → q ≤ B → q ∣ a → a = q}
    let t := sInf S
    change n * (t + 1) + 1 ≤ B ^ 2 at hB
    obtain ⟨ht, hpass⟩ := Nat.sInf_mem (s := S) (hs n nlarge hbad B)
    change 3 ≤ t at ht
    change ∀ a ∈ [t, n * (t - 1) - 1, n * (t + 1) + 1],
        ∀ q : ℕ, q.Prime → q ≤ B → q ∣ a → a = q at hpass
    have certify (a : ℕ) (ha : 2 ≤ a) (haB : a ≤ B^2)
        (hm : a ∈ [t, n * (t - 1) - 1, n * (t + 1) + 1]) : a.Prime := by
      by_contra hcomp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < a) hcomp
      have hle : a.minFac ≤ B := by nlinarith
      have hp := Nat.minFac_prime (by omega : a ≠ 1)
      exact hcomp ((hpass a hm a.minFac hp hle (Nat.minFac_dvd a)) ▸ hp)
    have hu := Nat.sub_add_cancel (by omega : 1 ≤ t)
    have hm : n * 2 ≤ n * (t - 1) := Nat.mul_le_mul_left n (by omega)
    have hr : n * (t - 1) ≤ n * (t + 1) := Nat.mul_le_mul_left n (by omega)
    have htB : t ≤ B^2 := by nlinarith [Nat.mul_le_mul_right (t + 1) nlarge]
    exact hnone ⟨t, certify _ (by omega) htB (by simp),
      certify _ (by omega) (by omega) (by simp), certify _ (by omega) hB (by simp)⟩
  · intro h
    apply notTwo
    simpa [Witness, Nat.mul_comm, Nat.prime_two] using h
  · intro h
    apply notThree
    simpa [Witness, Nat.mul_comm, Nat.prime_three] using h
  · rintro ⟨h1, h2⟩
    rcases h1.eq_two_or_odd with h | h <;> rcases h2.eq_two_or_odd with h' | h' <;> omega

end OMA.R_oeis_a225302_R1_H2_R1
