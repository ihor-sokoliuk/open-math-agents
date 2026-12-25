import OMAReductions.R_wp_newman_s_conjecture_R1_H1_R1

-- Reduction wp-newman-s-conjecture.R1.H1.R1.H1.R2 of the prime-modulus attainment step.
-- Credit: @ihor-sokoliuk

/-!
One vanishing sum at one primitive prime root suffices. Rational
weights may have either sign, provided their total is nonzero.
For unit weights the length is a multiple of the prime and the
shortest possible nonempty witnesses are residue transversals.
-/

namespace OMA.R_wp_newman_s_conjecture_R1_H1_R1_H1_R2

open Finset

/-- Rigidity of rational relations among the prime roots of unity. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∀ a : ℕ → ℚ,
    (∑ r ∈ range p, (a r : ℂ) * ζ^r) = 0 → ∀ r < p, a r = a (p-1)

/-- Find one finite signed relation of nonzero mass among the partition
phases. Repetitions of indices are allowed. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧
    ∃ (m : ℕ) (n : Fin m → ℕ) (w : Fin m → ℚ),
      (∑ i, w i) ≠ 0 ∧ (∑ i, (w i : ℂ) * ζ^(Fintype.card (Nat.Partition (n i)))) = 0

variable {p m : ℕ} {ζ : ℂ}

/-- Group a finite sum by its exponent residues without changing its value. -/
lemma group_phases (hp : 0 < p) (hz : IsPrimitiveRoot ζ p)
    (f : Fin m → ℕ) (w : Fin m → ℚ) :
    (∑ r ∈ range p, ((∑ i : Fin m with f i % p = r, w i : ℚ) : ℂ) * ζ^r) =
      ∑ i, (w i : ℂ) * ζ^(f i) := by
  have into : ∀ i ∈ (univ : Finset (Fin m)), f i % p ∈ range p :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  rw [← sum_fiberwise_of_maps_to into (fun i => (w i : ℂ) * ζ^(f i))]
  refine sum_congr rfl ?_
  intro r _
  rw [Rat.cast_sum, sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have eq := (mem_filter.mp hi).2
  rw [← eq, hz.eq_orderOf, pow_mod_orderOf]

/-- The common residue weight is one p-th of the total, including for
signed weights. No restrictions on the exponent sequence are needed. -/
theorem balance (rigid : H1) (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (f : Fin m → ℕ) (w : Fin m → ℚ) (z : (∑ i, (w i : ℂ) * ζ^(f i)) = 0)
    (r : ℕ) (hr : r < p) :
    (∑ i, w i) = (p : ℚ) * (∑ i : Fin m with f i % p = r, w i) := by
  let a := fun s : ℕ => ∑ i : Fin m with f i % p = s, w i
  have same := rigid p hp ζ hz a ((group_phases hp.pos hz f w).trans z)
  have into : ∀ i ∈ (univ : Finset (Fin m)), f i % p ∈ range p :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
  calc
    _ = ∑ s ∈ range p, a s := (sum_fiberwise_of_maps_to into w).symm
    _ = ∑ _s ∈ range p, a r := sum_congr rfl fun s hs =>
      (same s (mem_range.mp hs)).trans (same r hr).symm
    _ = _ := by simp [a]

theorem hit_of_signed (rigid : H1) (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (f : Fin m → ℕ) (w : Fin m → ℚ) (mass : (∑ i, w i) ≠ 0)
    (z : (∑ i, (w i : ℂ) * ζ^(f i)) = 0) (r : ℕ) (hr : r < p) :
    ∃ i, f i % p = r ∧ w i ≠ 0 := by
  by_contra! h
  apply mass
  rw [balance rigid hp hz f w z r hr]
  exact mul_eq_zero_of_right _ (sum_eq_zero fun i hi => h i (mem_filter.mp hi).2)

/-- Every residue has exactly the same integer multiplicity in a
vanishing multiset. The converse uses only the geometric sum. -/
theorem multiset_iff (rigid : H1) (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (f : Fin m → ℕ) :
    (∑ i, ζ^(f i)) = 0 ↔
      ∃ t : ℕ, m = p*t ∧ ∀ r < p, (univ.filter (fun i => f i % p = r)).card = t := by
  constructor
  · intro h
    have card (r : ℕ) (hr : r < p) :
        m = p * (univ.filter (fun i => f i % p = r)).card := by
      have val := balance rigid hp hz f (fun _ => 1) (by simpa using h) r hr
      simp at val
      exact_mod_cast val
    refine ⟨_, card 0 hp.pos, ?_⟩
    intro r hr
    exact Nat.eq_of_mul_eq_mul_left hp.pos ((card r hr).symm.trans (card 0 hp.pos))
  · rintro ⟨t, _, counts⟩
    have h := group_phases hp.pos hz f (fun _ => 1)
    calc
      _ = ∑ r ∈ range p, ((univ.filter (fun i => f i % p = r)).card : ℂ) * ζ^r := by
        simpa using h.symm
      _ = ∑ r ∈ range p, (t : ℂ) * ζ^r := by
        exact sum_congr rfl fun r hr => by rw [counts r (mem_range.mp hr)]
      _ = 0 := by rw [← mul_sum, hz.geom_sum_eq_zero hp.one_lt, mul_zero]

theorem shortest (rigid : H1) (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    (f : Fin m → ℕ) (nonempty : 0 < m) (z : (∑ i, ζ^(f i)) = 0) :
    p ∣ m ∧ p ≤ m ∧
      (m = p ↔ ∀ r < p, (univ.filter (fun i => f i % p = r)).card = 1) := by
  obtain ⟨t, e, counts⟩ := (multiset_iff rigid hp hz f).1 z
  have dvd : p ∣ m := ⟨t,e⟩
  refine ⟨dvd, Nat.le_of_dvd nonempty dvd, ?_⟩
  constructor
  · intro h r hr
    rw [counts r hr]
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← e, h, mul_one])
  · intro h
    have ht := (counts 0 hp.pos).symm.trans (h 0 hp.pos)
    rw [e, ht, mul_one]

/-- A transversal supplies a certificate of length exactly p for
every primitive root, using only the original attainment condition. -/
theorem transversal (hp : p.Prime) (hz : IsPrimitiveRoot ζ p) (u : ℕ → ℕ)
    (cover : ∀ r < p, ∃ n, u n % p = r) :
    ∃ n : Fin p → ℕ, (∀ i, u (n i) % p = i.val) ∧ (∑ i, ζ^(u (n i))) = 0 := by
  choose n hn using fun i : Fin p => cover i.val i.isLt
  refine ⟨n, hn, ?_⟩
  calc
    _ = ∑ i : Fin p, ζ^i.val := by
      refine sum_congr rfl ?_
      intro i _
      rw [← hn i, hz.eq_orderOf, pow_mod_orderOf]
    _ = 0 := by rw [Fin.sum_univ_eq_sum_range (fun r => ζ^r), hz.geom_sum_eq_zero hp.one_lt]

/-- The ordinary nonempty multiset criterion for the partition function. -/
theorem ordinary_iff (rigid : H1) (hp : p.Prime) (hz : IsPrimitiveRoot ζ p) :
    (∀ r < p, ∃ n : ℕ, Fintype.card (Nat.Partition n) % p = r) ↔
      ∃ m : ℕ, 0 < m ∧ ∃ n : Fin m → ℕ,
        (∑ i, ζ^(Fintype.card (Nat.Partition (n i)))) = 0 := by
  constructor
  · intro h
    obtain ⟨n, _, z⟩ := transversal hp hz (fun j => Fintype.card (Nat.Partition j)) h
    exact ⟨p, hp.pos, n, z⟩
  · rintro ⟨m, hm, n, z⟩ r hr
    obtain ⟨i, hi, _⟩ := hit_of_signed rigid hp hz
      (fun i => Fintype.card (Nat.Partition (n i))) (fun _ => 1)
      (by simp [hm.ne']) (by simpa using z) r hr
    exact ⟨n i, hi⟩

theorem main : H1 → H2 → OMA.R_wp_newman_s_conjecture_R1_H1_R1.H1 := by
  intro rigid certificate p hp r hr
  obtain ⟨ζ, hz, m, n, w, mass, z⟩ := certificate p hp
  obtain ⟨i, hi, _⟩ := hit_of_signed rigid hp hz
    (fun i => Fintype.card (Nat.Partition (n i))) w mass z r hr
  exact ⟨n i, hi⟩

theorem equivalent (rigid : H1) : H2 ↔ OMA.R_wp_newman_s_conjecture_R1_H1_R1.H1 := by
  refine ⟨main rigid, ?_⟩
  intro cover p hp
  have hz := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨n, _, z⟩ := transversal hp hz (fun j => Fintype.card (Nat.Partition j)) (cover p hp)
  exact ⟨_, hz, p, n, fun _ => 1, by simp [hp.ne_zero], by simpa using z⟩

end OMA.R_wp_newman_s_conjecture_R1_H1_R1_H1_R2
