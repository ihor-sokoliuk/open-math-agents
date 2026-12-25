import OMAReductions.R_Erdos455_erdos_455_R1_H1_R3

/-!
# Alternation of exceptional gaps after the initial two indices

Credit: @ihor-sokoliuk

Uses diff_mono and three_dvd_of_repeat from the parent reduction by @rickmanelius.
Source: https://github.com/lefttosolve2/open-math-agents/pull/21320
-/

open OMA.R_Erdos455_erdos_455_R1

namespace GapPatterns

lemma prime_residue {q : ℕ → ℕ} (hq : StrictMono q) (hp : ∀ n, (q n).Prime)
    {n : ℕ} (hn : 2 ≤ n) : q n % 6 = 1 ∨ q n % 6 = 5 := by
  have h0 := (hp 0).two_le
  have h1 : q 0 < q 1 := hq (by omega)
  have h2 : q 1 < q n := hq (by omega)
  have htwo : ¬ 2 ∣ q n := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp n)).mp h
    omega
  have hthree : ¬ 3 ∣ q n := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp n)).mp h
    omega
  omega

/-- An exceptional gap is followed by a strict increase, so all later
indices have larger gap. -/
lemma gap_lt {q : ℕ → ℕ} (hq : StrictMono q)
    (hp : ∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    {n m : ℕ} (hn : 2 ≤ n) (hm : n < m) (hd : ¬ 3 ∣ q (n + 1) - q n) :
    q (n + 1) - q n < q (m + 1) - q m := by
  have hs : q (n + 1) - q n < q (n + 2) - q (n + 1) :=
    lt_of_le_of_ne (hp n).2 fun he =>
      hd (three_dvd_of_repeat hq (fun i => (hp i).1) hn he.symm)
  exact hs.trans_le (diff_mono (fun i => (hp i).2) (show n + 1 ≤ m from hm))

/-- The prime residue is constant along any run of gaps divisible by three. -/
lemma stable {q : ℕ → ℕ} (hq : StrictMono q) (hp : ∀ n, (q n).Prime)
    {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    (hd : ∀ i, n ≤ i → i < m → 3 ∣ q (i + 1) - q i) :
    q n % 6 = q m % 6 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    refine (ih (fun i hi hij => hd i hi (by omega))).trans ?_
    have h1 := prime_residue hq hp (hn.trans hm)
    have h2 := prime_residue hq hp (show 2 ≤ m + 1 by omega)
    have h3 := hd m hm (by omega)
    have h4 : q m < q (m + 1) := hq (by omega)
    omega

end GapPatterns

open GapPatterns

theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H1_R3.H2 := by
  intro q hq hp
  have hpr : ∀ n, (q n).Prime := fun n => (hp n).1
  constructor
  · rintro x ⟨hd, n, hn, rfl⟩
    have h0 := prime_residue hq hpr hn
    have h1 := prime_residue hq hpr (show 2 ≤ n + 1 by omega)
    have hlt : q n < q (n + 1) := hq (by omega)
    omega
  · rintro x ⟨hx, n, hn, rfl⟩ y ⟨hy, m, hm, rfl⟩ hxy hnone
    have hnm : n < m := lt_of_not_ge fun h =>
      hxy.not_ge (diff_mono (fun i => (hp i).2) h)
    have he : q (n + 1) % 6 = q m % 6 := by
      apply stable hq hpr (by omega) hnm
      intro i hi him
      by_contra hi3
      exact hnone _ ⟨hi3, i, by omega, rfl⟩
        (gap_lt hq hp hn hi hx) (gap_lt hq hp (by omega) him hi3)
    have hn1 : q n < q (n + 1) := hq (by omega)
    have hm1 : q m < q (m + 1) := hq (by omega)
    have h1 := prime_residue hq hpr hn
    have h2 := prime_residue hq hpr hm
    have h3 := prime_residue hq hpr (show 2 ≤ m + 1 by omega)
    omega

