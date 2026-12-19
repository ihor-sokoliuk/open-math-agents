import OMAReductions.R_oeis_a366952_R1

/-!
# Finite competing values at synchronized steps of A366952

A synchronized step for p has both its index and its previous term divisible
by p. If either has least prime factor at least p, no smaller positive value
can compete. In the remaining case one can compare many synchronized steps
against their joint pool of unused smaller competitors. Failure to insert p
would assign a different competitor to each step.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a366952_R1_H1_R1
open OMA.S_oeis_a366952 OMA.R_oeis_a366952_R1 Finset
open scoped Classical

/-- Immediate insertion at a synchronized step with one p-rough argument. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ j : ℕ,
    p < j+3 → p ∣ j+3 → p ∣ (terms j).headD 0 →
    (p ≤ (j+3).minFac ∨ p ≤ ((terms j).headD 0).minFac) →
    p ∈ terms (j+1)

/-- When neither argument is p-rough at a synchronized step, find a finite
family of such steps too large for their joint still-unused smaller pool. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 →
    (∀ j : ℕ, p < j+3 → p ∣ j+3 → p ∣ (terms j).headD 0 →
      (j+3).minFac < p ∧ ((terms j).headD 0).minFac < p) →
    ∃ (B : ℕ) (I : Finset ℕ),
      (∀ j ∈ I, B ≤ j ∧ p < j+3 ∧ p ∣ j+3 ∧ p ∣ (terms j).headD 0) ∧
      ((Finset.range p).filter fun s => 0 < s ∧ s ∉ terms B ∧
        ∃ j ∈ I, 1 < s.gcd (j+3) ∧ 1 < s.gcd ((terms j).headD 0)).card < I.card

theorem finite_pool {p B : ℕ} (hp : p.Prime) (I : Finset ℕ)
    (hs : ∀ j ∈ I, B ≤ j ∧ p < j+3 ∧ p ∣ j+3 ∧ p ∣ (terms j).headD 0)
    (hcard : ((Finset.range p).filter fun s => 0 < s ∧ s ∉ terms B ∧
        ∃ j ∈ I, 1 < s.gcd (j+3) ∧ 1 < s.gcd ((terms j).headD 0)).card < I.card) :
    ∃ j ∈ I, p ∈ terms (j+1) := by
  by_contra! missing
  let F (j : ℕ) := next (j+3) (terms j)
  have tight (j : ℕ) (hj : j ∈ I) : F j < p := by
    obtain ⟨_,hlt,hd,hprev⟩ := hs j hj
    have old : p ∉ terms j := fun h => missing j hj (List.mem_cons_of_mem _ h)
    have hle := next_le hp.pos old (by rw [Nat.gcd_eq_left hd]; exact hp.one_lt)
      (by omega : p ≠ j+3) (by rw [Nat.gcd_eq_left hprev]; exact hp.one_lt)
    have hne : F j ≠ p := fun he => missing j hj (he ▸ (List.mem_cons_self : F j ∈ terms (j+1)))
    exact lt_of_le_of_ne hle hne
  apply (Nat.not_le_of_lt hcard)
  apply Finset.card_le_card_of_injOn F
  · intro j hj
    have spec := next_spec (by omega : 3 ≤ j+3) (terms_head_ge_two j)
    exact mem_filter.mpr ⟨mem_range.mpr (tight j hj), spec.1,
      fun hold => next_fresh j (mem_terms_later (hs j hj).1 hold),
      j, hj, spec.2.2.1, spec.2.2.2.2⟩
  · intro i _ j _ he
    have hij : a (i+3) = a (j+3) := by simpa only [a_next] using he
    have eq := a_inj_pos (x₁ := i+3) (x₂ := j+3) (by change 1 ≤ i+3; omega)
      (by change 1 ≤ j+3; omega) hij
    omega

theorem main : H1 → H2 → OMA.R_oeis_a366952_R1.H1 := by
  intro rough pool p hp h2
  have seen : ∃ k, p ∈ terms k := by
    by_cases h : ∃ j : ℕ, p < j+3 ∧ p ∣ j+3 ∧ p ∣ (terms j).headD 0 ∧
        (p ≤ (j+3).minFac ∨ p ≤ ((terms j).headD 0).minFac)
    · obtain ⟨j,hlt,hi,hh,hr⟩ := h
      exact ⟨_,rough p hp h2 j hlt hi hh hr⟩
    · obtain ⟨B,I,hI,hc⟩ := pool p hp h2 (by
        intro j hlt hi hh
        have hn : ¬(p ≤ (j+3).minFac ∨ p ≤ ((terms j).headD 0).minFac) :=
          fun hr => h ⟨j,hlt,hi,hh,hr⟩
        omega)
      obtain ⟨j,_,hj⟩ := finite_pool hp I hI hc
      exact ⟨_,hj⟩
  obtain ⟨j,hj⟩ := seen
  exact ⟨1,j,by decide,by simpa using hj⟩

end OMA.R_oeis_a366952_R1_H1_R1
