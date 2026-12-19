import OMAReductions.R_oeis_a233390_R1

/-!
# Euler parity and an exact odd-prime covering criterion

The coefficientwise pentagonal theorem modulo two identifies the discarded
strict-partition counts. The exceptional set has an explicit cardinality.
The remaining question asks whether odd-prime congruences cover every
surviving index, counting the union once even when an index has many factors.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a233390_R1_H2_R2
open OMA.S_oeis_a233390 Finset PowerSeries
open scoped Classical PowerSeries.WithPiTopology

/-- Number of indices left by the parity sieve. -/
def H1 : Prop := ∀ N : ℕ,
    let s := (24*N+1).sqrt
    ((Icc 1 N).filter fun m => Even (q m)).card + ((s+1)/6 + (s-1)/6) = N

/-- Odd primes up to the square root of the corresponding candidate cover
strictly fewer than the exact number of nonpentagonal positions. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    let N := n-1
    let s := (24*N+1).sqrt
    ((Icc 1 N).filter fun m => m ∉ Set.range pentagonal ∧ ∃ r : ℕ,
      r.Prime ∧ 2 < r ∧ r^2 ≤ 2^(n-m)-1+q m ∧
      (2 : ZMod r)^((n-m)%(r-1)) + (q m : ZMod r) = 1).card <
      N - ((s+1)/6 + (s-1)/6)

/-- The distinct-partition product and Euler's pentagonal product coincide
in characteristic two. -/
theorem q_even_iff (m : ℕ) : Even (q m) ↔ m ∉ Set.range pentagonal := by
  let R := ZMod 2
  have eq : PowerSeries.mk (fun i => (q i : ZMod 2)) = pentagonalSeries (ZMod 2) := by
    have h := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 2) (by decide : 0 < 2)
    have h' := WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
    have plus (f : PowerSeries (ZMod 2)) : 1-f=1+f := by
      ext n; simp [map_sub,map_add,CharTwo.sub_eq_add]
    apply HasProd.unique _ h'
    simpa [q,Nat.Partition.countRestricted_two,Finset.sum_range_succ,plus] using h
  have e := congrArg (fun f : PowerSeries (ZMod 2) => f.coeff m) eq
  rw [coeff_mk] at e
  rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff, e,coeff_pentagonalSeries_eq_zero_iff]

/-- The square identity converts the generalized pentagonal cutoff to an
integer interval, including its two endpoints. -/
theorem pentagonal_bounds (N : ℕ) (z : ℤ) :
    pentagonal z ≤ N ↔
      -((((24*N+1).sqrt-1)/6 : ℕ) : ℤ) ≤ z ∧
      z ≤ ((((24*N+1).sqrt+1)/6 : ℕ) : ℤ) := by
  have id : (6*z-1).natAbs^2 = 24*pentagonal z+1 := by
    zify
    rw [sq_abs]
    nlinarith [two_mul_natCast_pentagonal z]
  have eq : (pentagonal z ≤ N) ↔ (6*z-1).natAbs ≤ (24*N+1).sqrt := by
    rw [Nat.le_sqrt,←pow_two,id]
    omega
  have pos : 1 ≤ (24*N+1).sqrt := Nat.le_sqrt.mpr (by omega)
  rw [eq,← Nat.cast_le (α := ℤ),Int.natCast_natAbs,abs_le]
  omega

theorem q_positive {m : ℕ} (hm : 0 < m) : 0 < q m := by
  apply Finset.card_pos.mpr
  exact ⟨Nat.Partition.indiscrete m,mem_filter.mpr ⟨mem_univ _,by simp [Nat.ne_of_gt hm]⟩⟩

/-- The singleton and the partition into 1 and m-1 are distinct. -/
theorem two_partitions {m : ℕ} (hm : 3 ≤ m) : 2 ≤ q m := by
  let t : Nat.Partition m := {
    parts := 1 ::ₘ {m-1}
    parts_pos := by intro i hi; simp at hi; omega
    parts_sum := by simp; omega }
  apply one_lt_card_iff.mpr
  refine ⟨Nat.Partition.indiscrete m,t,mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · simp [Nat.ne_of_gt (by omega : 0 < m)]
  · simp [t,show 1≠m-1 by omega]
  · intro eq
    have e := congrArg (fun p : Nat.Partition m => p.parts.card) eq
    simp [t,show m≠0 by omega] at e

/-- For n ≥ 5, every actual prime witness must survive the parity sieve.
In particular the exceptional even prime cannot supply a hidden witness. -/
theorem prime_witness_nonpentagonal {n k : ℕ} (hn : 5 ≤ n) (hk : 0 < k) (hl : k<n)
    (hp : (2^k-1+q (n-k)).Prime) : n-k ∉ Set.range pentagonal := by
  have powpos := Nat.two_pow_pos k
  have ev : 2∣2^k := dvd_pow_self 2 (by omega)
  have qp := q_positive (show 0 < n-k by omega)
  have big : 2 < 2^k-1+q (n-k) := by
    by_cases k1 : k=1
    · subst k; have := two_partitions (show 3 ≤ n-1 by omega); omega
    · have four := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ k by omega)
      omega
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  apply (q_even_iff _).mp
  rw [even_iff_two_dvd]
  omega


/-- An odd prime divisor can be tested using only the exponent modulo r-1. -/
theorem dvd_iff_local {k t r : ℕ} (hr : r.Prime) (rbig : 2 < r) :
    (r ∣ 2^k-1+t) ↔ (2 : ZMod r)^(k%(r-1)) + (t : ZMod r) = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have nr : (2 : ZMod r) ≠ 0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have period : (2 : ZMod r)^k = 2^(k%(r-1)) := by
    conv_lhs => rw [← Nat.div_add_mod k (r-1)]
    rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nr,one_pow,one_mul]
  have ex : (2^k-1+t)+1=2^k+t := by have := Nat.two_pow_pos k; omega
  have cast : ((2^k-1+t : ℕ) : ZMod r) + 1 = (2 : ZMod r)^k + (t : ZMod r) := by
    calc
      _ = (((2^k-1+t)+1 : ℕ) : ZMod r) := by push_cast; rfl
      _ = ((2^k+t : ℕ) : ZMod r) := congrArg _ ex
      _ = _ := by push_cast; rfl
  rw [period] at cast
  rw [← ZMod.natCast_eq_zero_iff,←cast]
  simp

/-- On a nonpentagonal position, an odd prime divisor of a composite
candidate gives one of the local equalities in the covering condition. -/
theorem local_obstruction {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (he : Even (q m))
    (hn : ¬ (2^k-1+q m).Prime) :
    ∃ r : ℕ, r.Prime ∧ 2 < r ∧ r^2 ≤ 2^k-1+q m ∧
      (2 : ZMod r)^(k%(r-1)) + (q m : ZMod r) = 1 := by
  let x := 2^k-1+q m
  have evenPow : 2∣2^k := dvd_pow_self 2 (by omega)
  have q2 := even_iff_two_dvd.mp he
  have qp := q_positive hm
  have xodd : x%2=1 := by dsimp [x]; have := Nat.two_pow_pos k; omega
  have big : 2 < x := by dsimp [x]; have := Nat.two_pow_pos k; omega
  let r := x.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have rd : r∣x := Nat.minFac_dvd _
  have rbig : 2 < r := by
    have lo := hr.two_le
    by_contra! h
    have two : r=2 := by omega
    rw [two] at rd
    omega
  exact ⟨r,hr,rbig,Nat.minFac_sq_le_self (by omega) hn,
    (dvd_iff_local hr rbig).mp rd⟩

/-- Any position counted by the odd-prime cover has a proper prime
divisor. Thus the local equality test has no false positives. -/
theorem covered_composite {k m r : ℕ} (hr : r.Prime) (rbig : 2 < r)
    (hsq : r^2 ≤ 2^k-1+q m)
    (heq : (2 : ZMod r)^(k%(r-1)) + (q m : ZMod r)=1) :
    ¬ (2^k-1+q m).Prime := by
  intro hp
  have dr := (dvd_iff_local hr rbig).mpr heq
  have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp dr
  rw [← eq] at hsq
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a233390_R1.H2 := by
  intro count cover n hn
  have total := count (n-1)
  have upper := cover n hn
  by_contra! zero
  have sub : ((Icc 1 (n-1)).filter fun m => Even (q m)) ⊆
      ((Icc 1 (n-1)).filter fun m => m ∉ Set.range pentagonal ∧ ∃ r : ℕ,
      r.Prime ∧ 2 < r ∧ r^2 ≤ 2^(n-m)-1+q m ∧
      (2 : ZMod r)^((n-m)%(r-1)) + (q m : ZMod r) = 1) := by
    intro m hx
    obtain ⟨hr,he⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    have hk : 0 < n-m := by omega
    have np : ¬ (2^(n-m)-1+q m).Prime := by
      intro hp
      have hpos : 0 < a n := Finset.card_pos.mpr ⟨n-m,mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨hk,by omega⟩,by rwa [show n-(n-m)=m by omega]⟩⟩
      omega
    exact mem_filter.mpr ⟨hr,(q_even_iff m).mp he,local_obstruction hk lo he np⟩
  have cards := card_le_card sub
  dsimp only at upper total
  omega

end OMA.R_oeis_a233390_R1_H2_R2
