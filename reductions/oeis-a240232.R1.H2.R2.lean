import OMAReductions.R_oeis_a240232_R1

/-!
# Removing proper powers from the prime-power pair count

For shifts up to N, the linear proper powers have bases below A if p+N < A².
Quadratic proper powers with exponent at least three have bases below B if
p+N² < B³. A square in the quadratic position forces the unique shift
(p-1)/2 by the difference-of-squares factorization. At most (A+B)E+1 shifts
are lost if 2^E exceeds the largest possible value.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a240232_R1_H2_R2
open Finset
open scoped Classical

/-- Find a cutoff where simultaneous prime powers outnumber the explicit
proper-power error. This is the analytic lower-bound problem. -/
def H1 : Prop := ∀ p : ℕ, 300 < p → p.Prime → ∃ N A B E : ℕ,
    p+N < A^2 ∧ p+N^2 < B^3 ∧ p+N^2 < 2^E ∧
    (A+B)*E+1 < ((Icc 1 N).filter fun a =>
      IsPrimePow (p+a) ∧ IsPrimePow (p+a^2)).card

/-- Uniform upper bound on the shifts discarded because at least one
of the two prime powers is a proper power. -/
def H2 : Prop := ∀ p N A B E : ℕ, p.Prime →
    p+N < A^2 → p+N^2 < B^3 → p+N^2 < 2^E →
    ((Icc 1 N).filter fun a => IsPrimePow (p+a) ∧ IsPrimePow (p+a^2) ∧
      (¬ (p+a).Prime ∨ ¬ (p+a^2).Prime)).card ≤ (A+B)*E+1

/-- s = -p packages the two equations as t=s or t²=s. -/
theorem count_odd {q : ℕ} [Fact q.Prime] (hodd : 2 < q) (s : ZMod q) :
    (Finset.univ.filter fun t : ZMod q => t=s ∨ t^2=s).card =
    if s=0 then 1 else if ¬ ∃ r : ZMod q, r^2=s then 1 else if s=1 then 2 else 3 := by
  have two : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact (by omega : ¬q ≤ 2) (Nat.le_of_dvd (by decide) hd)
  by_cases hz : s=0
  · subst s
    have hs : (Finset.univ.filter fun t : ZMod q => t=0 ∨ t^2=0) = {0} := by ext t; simp
    rw [hs]; simp
  by_cases root : ∃ r : ZMod q, r^2=s
  · obtain ⟨r,hr⟩ := root
    have eqset : (Finset.univ.filter fun t : ZMod q => t=s ∨ t^2=s) = {s,r,-r} := by
      ext t
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      exact or_congr_right (hr ▸ (Commute.all t r).sq_eq_sq_iff_eq_or_eq_neg)
    have rne : r ≠ 0 := by intro h; apply hz; rw [← hr,h]; simp
    have dist : r ≠ -r := by
      intro h
      have z : (2 : ZMod q)*r=0 := by linear_combination h
      exact rne ((mul_eq_zero.mp z).resolve_left two)
    have hroot : ∃ t : ZMod q, t^2=s := ⟨r,hr⟩
    rw [eqset, if_neg hz, if_neg (not_not.mpr hroot)]
    by_cases one : s = 1
    · rw [one] at hr ⊢
      have h : r=1 ∨ r = -1 := sq_eq_one_iff.mp hr
      rcases h with h | h <;> subst r <;> simp_all
    · rw [if_neg one]
      have idem : s^2 ≠ s := by
        intro h
        have hf : s*(s-1)=0 := by linear_combination h
        exact one (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hz))
      have ne1 : s ≠ r := by intro he; apply idem; simpa [← he] using hr
      have ne2 : s ≠ -r := by intro he; apply idem; calc
          s^2 = r^2 := by rw [he]; ring
          _ = s := hr
      simp [ne1,ne2,dist]
  · have eqset : (Finset.univ.filter fun t : ZMod q => t=s ∨ t^2=s) = {s} := by
      ext t
      simp [show t^2 ≠ s from fun h => root ⟨t,h⟩]
    simp [hz,root,eqset]

/-- No prime modulus obstructs the pair; zero works away from p, one at p. -/
theorem admissible (p q : ℕ) (hq : q.Prime) :
    ∃ a : ZMod q, (p : ZMod q)+a ≠ 0 ∧ (p : ZMod q)+a^2 ≠ 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases hz : (p : ZMod q)=0
  · exact ⟨1,by simp [hz],by simp [hz]⟩
  · exact ⟨0,by simpa using hz,by simpa using hz⟩

theorem count_two (s : ZMod 2) :
    (Finset.univ.filter fun t : ZMod 2 => t=s ∨ t^2=s).card = 1 := by
  exact (by decide : ∀ s : ZMod 2, (Finset.univ.filter fun t : ZMod 2 => t=s ∨ t^2=s).card = 1) s

/-- Transfer the residue count to the two polynomials themselves. -/
theorem excluded_classes (p q : ℕ) [NeZero q] :
    (Finset.univ.filter fun t : ZMod q => (p : ZMod q)+t=0 ∨ (p : ZMod q)+t^2=0) =
    (Finset.univ.filter fun t : ZMod q => t = -(p : ZMod q) ∨ t^2 = -(p : ZMod q)) := by
  ext t
  simp only [mem_filter, mem_univ, true_and]
  have eq (z : ZMod q) : (p : ZMod q)+z=0 ↔ z = -(p : ZMod q) := by
    constructor <;> intro h <;> linear_combination h
  rw [eq, eq]

theorem main : H1 → H2 → OMA.R_oeis_a240232_R1.H2 := by
  intro plenty discard p hgt hp
  obtain ⟨N,A,B,E,hA,hB,hE,hn⟩ := plenty p hgt hp
  by_contra! none
  have sub : ((Icc 1 N).filter fun a => IsPrimePow (p+a) ∧ IsPrimePow (p+a^2)) ⊆
      (Icc 1 N).filter fun a => IsPrimePow (p+a) ∧ IsPrimePow (p+a^2) ∧
        (¬ (p+a).Prime ∨ ¬ (p+a^2).Prime) := by
    intro a ha
    obtain ⟨hm,hp1,hp2⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hm,hp1,hp2,?_⟩
    by_cases h : (p+a).Prime
    · exact Or.inr (none a (mem_Icc.mp hm).1 h)
    · exact Or.inl h
  exact (Nat.not_le_of_lt hn) ((card_le_card sub).trans (discard p N A B E hp hA hB hE))

end OMA.R_oeis_a240232_R1_H2_R2
