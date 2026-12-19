import OMAReductions.R_oeis_a057368_R1

/-!
# Prime powers on one vertical Gaussian line

If the vertical coordinate b lies strictly between 0 and the odd prime n,
then n²+b² cannot be a square. A composite prime-power norm has exponent
at least three, split base q≡1 mod 4, and q³<2n². Distinct norms in the
interval (n²,2n²) cannot be powers of the same base, so each exceptional
base costs at most one coordinate, irrespective of its exponent.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a057368_R1_H3_R2
open Finset
open scoped Classical

/-- An abundance bound for prime-power norms along a single vertical line. -/
def H1 : Prop := ∀ n : ℕ, n.Prime → n%4=1 →
    ((range (2*n)).filter fun q => q.Prime ∧ q%4=1 ∧ q^3 < 2*n^2).card <
    ((Ico 1 n).filter fun b => Even b ∧ IsPrimePow (n^2+b^2)).card

/-- Uniform exception count for composite prime powers, counted once per
split prime base even when the exponent is not specified. -/
def H2 : Prop := ∀ n : ℕ, n.Prime → n%4=1 →
    ((Ico 1 n).filter fun b => Even b ∧ IsPrimePow (n^2+b^2) ∧ ¬ (n^2+b^2).Prime).card ≤
    ((range (2*n)).filter fun q => q.Prime ∧ q%4=1 ∧ q^3 < 2*n^2).card

/-- An odd prime leg cannot occur as the larger leg of an integral
right triangle. -/
theorem nonsquare {n b : ℕ} (hn : n.Prime) (hn3 : 3 ≤ n) (hb : 0 < b) (lt : b<n) :
    ¬ ∃ h : ℕ, h^2 = n^2+b^2 := by
  rintro ⟨h,e⟩
  have bh : b < h := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    nlinarith
  have diff : (h-b)*(h+b)=n^2 := by
    zify [bh.le] at e ⊢
    nlinarith
  have small : h-b < n := by
    by_contra! l
    have L : n+b ≤ h := by omega
    have := Nat.pow_le_pow_left L 2
    nlinarith
  have dv : h-b ∣ n^2 := ⟨h+b,diff.symm⟩
  obtain ⟨j,le,ej⟩ := (Nat.dvd_prime_pow hn).mp dv
  interval_cases j
  · simp only [pow_zero] at ej
    rw [ej,one_mul] at diff
    have hh : h=b+1 := by omega
    nlinarith [Nat.mul_le_mul_right n hn3]
  · simp only [pow_one] at ej; omega
  · rw [ej] at small
    nlinarith [Nat.mul_le_mul_right n hn3]

/-- Exactly two forbidden residue classes occur at a split prime q not
dividing the fixed coordinate; an inert prime forbids none. -/
theorem local_classes {q : ℕ} [Fact q.Prime] (h2 : 2 < q) (s : ZMod q) (hs : s ≠ 0) :
    ((univ : Finset (ZMod q)).filter fun t => s^2+t^2=0).card =
      if q%4=3 then 0 else 2 := by
  have two : (2 : ZMod q) ≠ 0 := by
    intro e
    have dv := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  by_cases inert : q%4=3
  · rw [if_pos inert]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have root : t^2 = -s^2 := by linear_combination (mem_filter.mp ht).2
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hs root inert
  · rw [if_neg inert]
    obtain ⟨u,hu⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr inert
    have root : (s*u)^2 = -s^2 := by rw [mul_pow,pow_two u,←hu]; ring
    have un : s*u ≠ 0 := by
      intro h
      rw [h,zero_pow (by decide)] at root
      exact hs (eq_zero_of_pow_eq_zero (by linear_combination root : s^2=0))
    have distinct : s*u ≠ -(s*u) := by
      intro h
      have : (2 : ZMod q)*(s*u)=0 := by linear_combination h
      exact un ((mul_eq_zero.mp this).resolve_left two)
    have eq : ((univ : Finset (ZMod q)).filter fun t => s^2+t^2=0) = {s*u,-(s*u)} := by
      ext t
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      rw [← (Commute.all t (s*u)).sq_eq_sq_iff_eq_or_eq_neg,root]
      constructor <;> intro h <;> linear_combination h
    simp [eq,distinct]

/-- The complete two-prime sieve keeps (p−2)(q−2) classes modulo pq for
distinct split primes not dividing the vertical coordinate. The product
includes the intersections between local exclusions exactly once. -/
theorem two_prime_sieve {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p%4=1) (hq : q%4=1) (hc : p.Coprime q)
    (a : ZMod p) (b : ZMod q) (ha : a ≠ 0) (hb : b ≠ 0) :
    let E := ZMod.chineseRemainder hc
    ((univ : Finset (ZMod (p*q))).filter fun t =>
      a^2+(E t).1^2 ≠ 0 ∧ b^2+(E t).2^2 ≠ 0).card = (p-2)*(q-2) := by
  let E := ZMod.chineseRemainder hc
  let S : Finset (ZMod p) := univ.filter fun t => a^2+t^2 ≠ 0
  let T : Finset (ZMod q) := univ.filter fun t => b^2+t^2 ≠ 0
  have safe {r : ℕ} [Fact r.Prime] (h : r%4=1) (s : ZMod r) (hs : s ≠ 0) :
      ((univ : Finset (ZMod r)).filter fun t => s^2+t^2 ≠ 0).card = r-2 := by
    have prime : r.Prime := Fact.out
    have counts := local_classes (by have := prime.two_le; omega) s hs
    rw [if_neg (by omega)] at counts
    have comp : ((univ : Finset (ZMod r)).filter fun t => s^2+t^2 ≠ 0) =
        ((univ : Finset (ZMod r)).filter fun t => s^2+t^2=0)ᶜ := by ext t; simp
    rw [comp,card_compl,ZMod.card,counts]
  calc
    _ = (S ×ˢ T).card := card_equiv E.toEquiv (by intro t; simp [S,T,E])
    _ = _ := by rw [card_product,safe hp a ha,safe hq b hb]


/-- Every prime divisor of a norm from this even-coordinate segment
splits, since it cannot divide the fixed prime coordinate. -/
theorem split_divisor {n b q : ℕ} (hn : n.Prime) (hn1 : n%4=1)
    (hb : 0 < b) (blt : b<n) (bev : Even b) (hq : q.Prime) (dv : q∣n^2+b^2) :
    q%4=1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have z : (n : ZMod q)^2+(b : ZMod q)^2=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr dv
  have nq : (n : ZMod q) ≠ 0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq hq hn).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have bz : (b : ZMod q)=0 := eq_zero_of_pow_eq_zero (by simpa [h] using z : (b : ZMod q)^2=0)
    have bdiv := (ZMod.natCast_eq_zero_iff _ _).mp bz
    have := Nat.le_of_dvd hb bdiv
    omega
  have root : (b : ZMod q)^2 = -(n : ZMod q)^2 := by linear_combination z
  have not3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' nq root
  have odd : q ≠ 2 := by
    rintro rfl
    have hbe := even_iff_two_dvd.mp bev
    have e : (b : ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hbe
    have : (n : ZMod 2)^2=0 := by simpa [e] using z
    exact nq (eq_zero_of_pow_eq_zero this)
  have qo := hq.eq_two_or_odd.resolve_left odd
  omega

/-- Powers of one base cannot take distinct values in an open interval
(A,2A). -/
theorem unique_power {A q k j : ℕ} (hq : 2 ≤ q)
    (lk : A < q^k) (uk : q^k < 2*A) (lj : A < q^j) (uj : q^j < 2*A) : k=j := by
  wlog h : k ≤ j generalizing k j
  · exact (this lj uj lk uk (by omega)).symm
  by_contra! ne
  have step := Nat.pow_le_pow_right (by omega : 0 < q) (show k+1 ≤ j by omega)
  rw [pow_succ] at step
  nlinarith [Nat.mul_le_mul_left (q^k) hq]

theorem admissible_base {n b : ℕ} (hn : n.Prime) (hn1 : n%4=1) (hb : 0 < b) (blt : b<n)
    (bev : Even b) (pow : IsPrimePow (n^2+b^2)) (np : ¬ (n^2+b^2).Prime) :
    let q := (n^2+b^2).minFac
    q.Prime ∧ q%4=1 ∧ q^3<2*n^2 ∧ ∃ e : ℕ, 3 ≤ e ∧ q^e=n^2+b^2 := by
  obtain ⟨q,e,hq,ep,eq⟩ := (isPrimePow_nat_iff _).mp pow
  have mf := hq.pow_minFac ep.ne'
  rw [eq] at mf
  dsimp only
  rw [mf]
  have ns := nonsquare hn (by have := hn.two_le; omega) hb blt
  have e3 : 3 ≤ e := by
    by_contra! h
    interval_cases e
    · rw [pow_one] at eq; exact np (eq ▸ hq)
    · exact ns ⟨q,eq⟩
  have qdv : q∣n^2+b^2 := eq ▸ dvd_pow_self q ep.ne'
  have sq := Nat.pow_lt_pow_left blt (by decide : 2 ≠ 0)
  have lim : n^2+b^2 < 2*n^2 := by omega
  have lower := Nat.pow_le_pow_right hq.pos e3
  exact ⟨hq,split_divisor hn hn1 hb blt bev hq qdv,by omega,e,e3,eq⟩

example : (41 : ℕ)^2+38^2=5^5 := by decide

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1.H3 := by
  intro many rare n hn h1
  have lo := many n hn h1
  have hi := rare n hn h1
  by_contra! none
  have sub : ((Ico 1 n).filter fun b => Even b ∧ IsPrimePow (n^2+b^2)) ⊆
      ((Ico 1 n).filter fun b => Even b ∧ IsPrimePow (n^2+b^2) ∧ ¬(n^2+b^2).Prime) := by
    intro b hb
    obtain ⟨h,be,hp⟩ := mem_filter.mp hb
    obtain ⟨bpos,blt⟩ := mem_Ico.mp h
    exact mem_filter.mpr ⟨h,be,hp,none b bpos blt.le⟩
  exact (not_lt_of_ge ((card_le_card sub).trans hi)) lo

end OMA.R_oeis_a057368_R1_H3_R2
