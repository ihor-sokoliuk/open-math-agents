import OMAReductions.R_oeis_a092131_R1_H2_R1

/-! The forced prime has multiplicity precisely one along a progression. -/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a092131_R1_H2_R1
open Finset

theorem exact_progression : H3 := by
  classical
  intro k m hm prime F fp N
  let p := k*2^m+1
  have pp : p.Prime := prime
  have even : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
  have oddp : Odd p := by
    obtain ⟨s,eq⟩ := even
    refine ⟨k*s,?_⟩
    dsimp [p]; rw [eq]; ring
  have ne : p≠2 := by obtain ⟨s,eq⟩ := oddp; omega
  have gt := pp.one_lt
  let moduli := insert (p^2) F
  obtain ⟨d,dp,per⟩ := common_period moduli (by
    intro q h
    rcases mem_insert.mp h with rfl|h
    · exact oddp.pow
    · exact (fp q h).2)
  let a := d*(N+m+1)-m
  have big : N+m+1 ≤ d*(N+m+1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (N+m+1) (show 1 ≤ d by omega)
  refine ⟨a,d,by dsimp [a]; omega,dp,?_⟩
  intro t
  let n := a+d*t
  have div : d ∣ n+m := by
    refine ⟨N+m+1+t,?_⟩
    dsimp [n,a]; rw [Nat.mul_add d (N+m+1) t]; omega
  have r2 := reflection k (per (p^2) (mem_insert_self _ _)) div
  have psq : p ∣ p^2 := dvd_pow_self p (by decide)
  have rp : 2^m*(2^n+k) ≡ p [MOD p] := r2.of_dvd psq
  have atP : p ∣ 2^n+k := by
    have prod := (rp.dvd_iff (dvd_refl p)).mpr (dvd_refl p)
    rcases pp.dvd_mul.mp prod with bad|ok
    · exact (ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow bad))).elim
    · exact ok
  refine ⟨atP,?_,?_⟩
  · intro sq
    have bad : p^2 ∣ p := reflected_divisor r2 _ (dvd_refl _) sq
    have le := Nat.le_of_dvd pp.pos bad
    nlinarith [Nat.mul_le_mul (show 2 ≤ p by omega) (show 1 ≤ p by omega)]
  · intro q hq
    constructor
    · intro hit
      have qr := reflection k (per q (mem_insert_of_mem hq)) div
      exact (Nat.prime_dvd_prime_iff_eq (fp _ hq).1 pp).mp (reflected_divisor qr _ (dvd_refl _) hit)
    · intro eq; simpa only [eq] using atP

/-- After removing the forced copy of p, the positive cofactor avoids
every prescribed odd prime. The starting value can be made larger
than an arbitrary bound on this cofactor. -/
theorem rough_cofactors {k m : ℕ} (hm : 1 ≤ m)
    (pp : (k*2^m+1).Prime) (F : Finset ℕ) (fp : ∀ q ∈ F, q.Prime ∧ Odd q) (B : ℕ) :
    ∃ a d : ℕ, B ≤ a ∧ 0 < d ∧ ∀ t : ℕ,
      ∃ c : ℕ, B < c ∧ 2^(a+d*t)+k=(k*2^m+1)*c ∧
        ¬(k*2^m+1) ∣ c ∧ ∀ q ∈ F, ¬q ∣ c := by
  let p := k*2^m+1
  obtain ⟨a,d,start,pos,all⟩ := exact_progression k m hm pp F fp (p*(B+1)+B)
  refine ⟨a,d,by omega,pos,?_⟩
  intro t
  let n := a+d*t
  obtain ⟨div,one,onlyP⟩ := all t
  obtain ⟨c,eq⟩ := div
  change 2^n+k=p*c at eq
  have grow : n < 2^n := Nat.lt_two_pow_self
  have na : a ≤ n := Nat.le_add_right _ _
  have large : B < c := by
    by_contra! bad
    have le := Nat.mul_le_mul_left p bad
    nlinarith [start,na,grow,eq]
  have nc : ¬p ∣ c := by
    intro dv
    obtain ⟨w,ew⟩ := dv
    apply one
    refine ⟨w,?_⟩
    change 2^n+k=p^2*w
    rw [eq,ew]; ring
  refine ⟨c,large,eq,nc,?_⟩
  intro q hq qc
  have term : q ∣ 2^n+k := eq ▸ dvd_mul_of_dvd_right qc p
  have same := (onlyP q hq).mp term
  change q=p at same
  exact nc (same ▸ qc)

end OMA.R_oeis_a092131_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a092131_R1_H2_R1.H3 := OMA.R_oeis_a092131_R1_H2_R1.exact_progression
