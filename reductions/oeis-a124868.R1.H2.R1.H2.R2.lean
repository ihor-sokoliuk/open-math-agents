import OMAReductions.R_oeis_a124868_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-!
The second-partition problem in reductions/oeis-a124868.R1.H2.R1.lean
allows the midpoint. Both primes must exceed 3 and have the same residue
modulo 6. We count only the corresponding progression. A prime obstructs
a side only from its square onwards, so a prime equal to that side survives.
-/

namespace OMA.R_oeis_a124868_R1_H2_R1_H2_R2

/-- Assign every excluded index to its least obstruction. -/
def H1 : Prop := by
  classical
  exact ∀ (M : ℕ) (P : Finset ℕ) (bad : ℕ → ℕ → Prop) [∀ p, DecidablePred (bad p)],
    ((Finset.range M).filter (fun i => ∀ p ∈ P, ¬ bad p i)).card +
    (∑ p ∈ P, ((Finset.range M).filter (fun i =>
      bad p i ∧ ∀ q ∈ P, q < p → ¬ bad q i)).card) = M

/-- Open non-covering estimate for the two residue classes at each prime. -/
def H2 : Prop := by
  classical
  exact ∀ r : ℕ, r.Prime → 9997 < r →
    let N := 3 + r
    let c := if r % 6 = 1 then 5 else 7
    let M := (N / 2 - c) / 6 + 1
    let P := (Finset.Icc 5 (Nat.sqrt (r - 2))).filter Nat.Prime
    let bad := fun p i : ℕ =>
      let a := c + 6 * i
      (p ^ 2 ≤ a ∧ a % p = 0) ∨ (p ^ 2 ≤ N - a ∧ a % p = N % p)
    (∑ p ∈ P, ((Finset.range M).filter (fun i =>
      bad p i ∧ ∀ q ∈ P, q < p → ¬ bad q i)).card) < M

theorem prime_residue {n : ℕ} (hp : n.Prime) (hn : 5 ≤ n) :
    n % 6 = 1 ∨ n % 6 = 5 := by
  have h2 : ¬ 2 ∣ n := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have h3 : ¬ 3 ∣ n := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  omega

theorem clean_iff {x R : ℕ} (hx : 5 ≤ x) (hi : x ≤ R) (h2 : x % 2 ≠ 0) (h3 : x % 3 ≠ 0) :
    x.Prime ↔ ∀ p ∈ (Finset.Icc 5 (Nat.sqrt R)).filter Nat.Prime,
      ¬ (p ^ 2 ≤ x ∧ p ∣ x) := by
  constructor
  · rintro h p hp ⟨sq, hd⟩
    have h5 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    rcases (Nat.dvd_prime h).mp hd with h' | h'
    · omega
    · nlinarith
  · intro h
    by_contra hn
    have hmin := Nat.minFac_prime (show x ≠ 1 by omega)
    have hd := Nat.minFac_dvd x
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hn
    have hm : 5 ≤ x.minFac := by
      have hh := hmin.two_le
      have hn2 : x.minFac ≠ 2 := fun e => h2 (Nat.mod_eq_zero_of_dvd (e ▸ hd))
      have hn3 : x.minFac ≠ 3 := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hd))
      have hn4 : x.minFac ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hmin)
      omega
    exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hm, Nat.le_sqrt'.mpr (hs.trans hi)⟩, hmin⟩) ⟨hs, hd⟩

/-- A single residue hits at most one index per block of length p. -/
theorem residue_bound (c M t : ℕ) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ((Finset.range M).filter (fun i => (c + 6 * i) % p = t % p)).card ≤
      (M + p - 1) / p := by
  have hcop : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hd) with h | h
    · exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h)
    · exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) h)
  conv_rhs => rw [← Finset.card_range ((M + p - 1) / p)]
  apply Finset.card_le_card_of_injOn (fun i => i / p)
  · intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    apply Finset.mem_range.mpr
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    rw [Nat.succ_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self i p) (le_refl p)).trans (by omega)
  · intro i hi j hj he
    have hmod : Nat.ModEq p (c + 6 * i) (c + 6 * j) :=
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have hrem : i % p = j % p :=
      Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_left_cancel' c hmod)
    change i / p = j / p at he
    exact (Nat.mod_add_div i p).symm.trans (by rw [hrem, he, Nat.mod_add_div])

/-- A bound for each first-obstruction term. The two residues coincide when p divides N. -/
theorem obstruction_bound (N c M : ℕ) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < M ∧
      ((c + 6 * i) % p = 0 ∨ (c + 6 * i) % p = N % p)) :
    S.card ≤ (if p ∣ N then 1 else 2) * ((M + p - 1) / p) := by
  let R := fun t => (Finset.range M).filter (fun i => (c + 6 * i) % p = t % p)
  have hR (t : ℕ) : (R t).card ≤ (M + p - 1) / p := residue_bound c M t hp h5
  split
  · rename_i hd
    rw [one_mul]
    apply le_trans (Finset.card_le_card ?_) (hR N)
    intro i hi
    obtain ⟨hm, hr⟩ := hS i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,
      hr.elim (fun e => e.trans (Nat.mod_eq_zero_of_dvd hd).symm) id⟩
  · rw [two_mul]
    refine le_trans (Finset.card_le_card ?_)
      ((Finset.card_union_le (R 0) (R N)).trans (Nat.add_le_add (hR 0) (hR N)))
    intro i hi
    obtain ⟨hm, hr⟩ := hS i hi
    apply Finset.mem_union.mpr
    rcases hr with h | h
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, h.trans (Nat.zero_mod p).symm⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, h⟩)

/-- A pointwise equivalence, including the reverse implication so that the
non-covering estimate imposes no extra restriction on genuine partitions. -/
theorem sieve_iff (count : H1) {r : ℕ} (hp : r.Prime) (hr : 9997 < r) :
    let N := 3 + r
    let c := if r % 6 = 1 then 5 else 7
    let M := (N / 2 - c) / 6 + 1
    let P := (Finset.Icc 5 (Nat.sqrt (r - 2))).filter Nat.Prime
    let bad := fun p i : ℕ =>
      let a := c + 6 * i
      (p ^ 2 ≤ a ∧ a % p = 0) ∨ (p ^ 2 ≤ N - a ∧ a % p = N % p)
    (∑ p ∈ P, ((Finset.range M).filter (fun i =>
      bad p i ∧ ∀ q ∈ P, q < p → ¬ bad q i)).card) < M ↔
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r := by
  classical
  intro N c M P bad
  have hrc := prime_residue hp (by omega)
  have bounds (i : ℕ) (hi : i < M) :
      let a := c + 6 * i
      5 ≤ a ∧ a ≤ N - a ∧ N - a ≤ r - 2 ∧ a % 2 ≠ 0 ∧ a % 3 ≠ 0 ∧
      (N - a) % 2 ≠ 0 ∧ (N - a) % 3 ≠ 0 := by
    dsimp only [M, c, N] at hi ⊢
    split at hi <;> split <;> omega
  have clear (i : ℕ) (hi : i < M) :
      (∀ p ∈ P, ¬ bad p i) ↔ (c + 6 * i).Prime ∧ (N - (c + 6 * i)).Prime := by
    obtain ⟨hl, hm, hu, ha2, ha3, hb2, hb3⟩ := bounds i hi
    rw [clean_iff hl (hm.trans hu) ha2 ha3, clean_iff (hl.trans hm) hu hb2 hb3]
    constructor
    · intro h
      refine ⟨fun p hq hbad => h p hq (.inl ⟨hbad.1, Nat.mod_eq_zero_of_dvd hbad.2⟩),
        fun p hq hbad => h p hq (.inr ⟨hbad.1, ?_⟩)⟩
      exact (Nat.modEq_iff_dvd' (show c + 6 * i ≤ N by omega)).mpr hbad.2
    · rintro ⟨ha, hb⟩ p hq (⟨hs, he⟩ | ⟨hs, he⟩)
      · exact ha p hq ⟨hs, Nat.dvd_of_mod_eq_zero he⟩
      · exact hb p hq ⟨hs, (Nat.modEq_iff_dvd' (show c + 6 * i ≤ N by omega)).mp he⟩
  have cnt := count M P bad
  have pos : 0 < ((Finset.range M).filter (fun i => ∀ p ∈ P, ¬ bad p i)).card ↔
      (∑ p ∈ P, ((Finset.range M).filter (fun i =>
        bad p i ∧ ∀ q ∈ P, q < p → ¬ bad q i)).card) < M := by omega
  rw [← pos, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hi, hg⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hl, hm, _⟩ := bounds i hi'
    obtain ⟨ha, hb⟩ := (clear i hi').mp hg
    exact ⟨_, _, ha, hb, hm, by omega, by change c + 6 * i + (N - (c + 6 * i)) = N; omega⟩
  · rintro ⟨a, b, ha, hb, hab, hne, he⟩
    have hy := prime_residue hb (by omega)
    have ha5 : 5 ≤ a := by
      have ha2 := ha.two_le
      have ha4 : a ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ ha)
      omega
    have hx := prime_residue ha ha5
    let i := (a - c) / 6
    have hi : i < M := by
      dsimp only [i, M, c, N]
      split <;> omega
    have hi' : c + 6 * i = a := by
      dsimp only [i, c]
      split <;> omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, (clear i hi).mpr ?_⟩⟩
    rw [hi', show N - a = b by unfold N; omega]
    exact ⟨ha, hb⟩

theorem equivalent (count : H1) : H2 ↔ OMA.R_oeis_a124868_R1_H2_R1.H2 :=
  ⟨fun h r hp hr => (sieve_iff count hp hr).mp (h r hp hr),
    fun h r hp hr => (sieve_iff count hp hr).mpr (h r hp hr)⟩

theorem main : H1 → H2 → OMA.R_oeis_a124868_R1_H2_R1.H2 :=
  fun count => (equivalent count).mp

end OMA.R_oeis_a124868_R1_H2_R1_H2_R2
