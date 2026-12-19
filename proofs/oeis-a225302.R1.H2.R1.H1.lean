import OMAReductions.R_oeis_a225302_R1_H2_R1

-- Credit: @ihor-sokoliuk
namespace A225302Local
open OMA.S_oeis_a225302

/-- Good residues can always be chosen from 1 and 2. -/
theorem good_residue (n q : ℕ) (hq : q.Prime) (hn : q ≠ 3 ∨ n % 3 ≠ 1) :
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ (r : ZMod q) ≠ 0 ∧
      (n : ZMod q) * r - (n + 1) ≠ 0 ∧ (n : ZMod q) * r + (n + 1) ≠ 0 := by
  by_cases htwo : q = 2
  · subst q
    exact ⟨1, Or.inl rfl, by decide, (by decide :
      ∀ x : ZMod 2, x * (1 : ℕ) - (x + 1) ≠ 0 ∧ x * (1 : ℕ) + (x + 1) ≠ 0) n⟩
  by_cases hthree : q = 3
  · subst q
    have h : (n : ZMod 3) ≠ 1 := by
      intro he
      exact (hn.resolve_left (fun h => h rfl)) ((ZMod.natCast_eq_natCast_iff' n 1 3).mp (by simpa using he))
    exact ⟨1, Or.inl rfl, by decide, (by decide :
      ∀ x : ZMod 3, x ≠ 1 → x * (1 : ℕ) - (x + 1) ≠ 0 ∧ x * (1 : ℕ) + (x + 1) ≠ 0) n h⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hq4 : 3 < q := by have := hq.two_le; omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact (by omega : ¬ q ≤ 2) (Nat.le_of_dvd (by decide) hd)
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    exact (by omega : ¬ q ≤ 3) (Nat.le_of_dvd (by decide) hd)
  by_cases bad : 2 * (n : ZMod q) + 1 = 0
  · refine ⟨2, Or.inr rfl, by simpa using h2, ?_, ?_⟩
    · push_cast
      intro hz
      apply h3
      linear_combination bad - 2 * hz
    · push_cast
      intro hz
      apply one_ne_zero (α := ZMod q)
      linear_combination 3 * bad - 2 * hz
  · refine ⟨1, Or.inl rfl, by simp, ?_, ?_⟩
    · simp
    · push_cast
      intro hz
      apply bad
      linear_combination hz

theorem obstruction (n : ℕ) (hn : n % 3 = 1) (t : ZMod 3) :
    t = 0 ∨ (n : ZMod 3) * t - (n + 1) = 0 ∨ (n : ZMod 3) * t + (n + 1) = 0 := by
  have h : (n : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' n 1 3).mpr hn
  rw [h]
  exact (by decide : ∀ t : ZMod 3, t = 0 ∨ 1 * t - (1 + 1) = 0 ∨ 1 * t + (1 + 1) = 0) t

/-- The prime 3 at n congruent to 1 is the only possible fixed prime divisor. -/
theorem fixed_prime_iff (n q : ℕ) (hq : q.Prime) :
    (∀ t : ZMod q, t = 0 ∨ (n : ZMod q) * t - (n + 1) = 0 ∨
      (n : ZMod q) * t + (n + 1) = 0) ↔ q = 3 ∧ n % 3 = 1 := by
  constructor
  · intro h
    by_contra! hf
    have hor : q ≠ 3 ∨ n % 3 ≠ 1 := by by_cases he : q = 3 <;> simp_all
    obtain ⟨r, _, hr, hminus, hplus⟩ := good_residue n q hq hor
    exact (h r).elim hr (fun v => v.elim hminus hplus)
  · rintro ⟨rfl, h⟩
    exact obstruction n h

/-- Every prescribed sieve depth and starting threshold admits a simultaneous survivor. -/
theorem survives (n B L : ℕ) (hn : 2 ≤ n) (hmod : n % 3 ≠ 1) :
    ∃ t : ℕ, L ≤ t ∧ 3 ≤ t ∧ ∀ a ∈ [t, n * (t - 1) - 1, n * (t + 1) + 1],
        ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ a := by
  classical
  let primes := (Finset.range (B+1)).filter Nat.Prime
  have hp {q : ℕ} (hq : q ∈ primes) : q.Prime := (Finset.mem_filter.mp hq).2
  let r (q : ℕ) : ℕ := if h : q.Prime then (good_residue n q h (Or.inr hmod)).choose else 0
  have hr (q : ℕ) (hq : q.Prime) := (good_residue n q hq (Or.inr hmod)).choose_spec.2
  let a := Nat.chineseRemainderOfFinset r id primes (fun q hq => (hp hq).ne_zero)
    (fun q hq p hp' hne => (Nat.coprime_primes (hp hq) (hp hp')).mpr hne)
  let M := ∏ q ∈ primes, q
  have hM : 0 < M := Finset.prod_pos fun q hq => (hp hq).pos
  let t := a.val + (L+3)*M
  have ht : L+3 ≤ t := by
    dsimp [t]
    nlinarith [Nat.mul_le_mul_left (L+3) (by omega : 1 ≤ M)]
  refine ⟨t, by omega, by omega, ?_⟩
  intro v hv q hq hB hd
  have hmem : q ∈ primes := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
  have hdiv : q ∣ M := Finset.dvd_prod_of_mem id hmem
  have hM0 := (ZMod.natCast_eq_zero_iff M q).mpr hdiv
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (a.property q hmem)
  have htcast : (t : ZMod q) = (r q : ℕ) := by
    dsimp only [t]; push_cast; rw [hM0]; simpa using hcast
  have hgood := hr q hq
  have hr' : r q = (good_residue n q hq (Or.inr hmod)).choose := dif_pos hq
  rw [hr'] at htcast
  rw [← htcast] at hgood
  have hz := (ZMod.natCast_eq_zero_iff v q).mpr hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h
  · exact hgood.1 (h ▸ hz)
  · subst v
    have hu : 1 ≤ t := by omega
    have hv1 : 1 ≤ n * (t-1) := by
      nlinarith [Nat.mul_le_mul_left n (by omega : 1 ≤ t-1)]
    push_cast [Nat.cast_sub hv1, Nat.cast_sub hu] at hz
    apply hgood.2.1
    linear_combination hz
  · subst v
    push_cast at hz
    apply hgood.2.2
    linear_combination hz

end A225302Local

theorem OMA.solution : OMA.R_oeis_a225302_R1_H2_R1.H1 := by
  intro n hn hmod B
  obtain ⟨t, _, ht, h⟩ := A225302Local.survives n B 3 hn hmod
  exact ⟨t, ht, fun a ha q hq hB hd => False.elim (h a ha q hq hB hd)⟩
