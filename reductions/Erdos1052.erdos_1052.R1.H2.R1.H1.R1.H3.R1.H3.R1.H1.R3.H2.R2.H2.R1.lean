import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2

/-!
# Exact valuation budgets for repeated odd prime powers

Let a = v₂(n) and U be the product of the Euler factors belonging to
the odd primes. Then (2^a+1)U=2n. For any repeated odd prime z with
z | 2^a+1, lifting the exponent twice gives
v_z(2^a+1) = w(z)+v_z(a), with w(z)=v_z(2^(z-1)-1).

H1 counts prime powers supplied entirely by U; their full exact power
divides U. H2 counts mixed supply, witnessed by a strict deficit of the
two-adic factor. H3 counts pure supply at ordinary primes, for which the
exponent is exactly one plus v_z(a). H4 counts pure supply at exceptional
base-two Wieferich primes with their full offset w(z). All four bounds are
uniform in the window D. In H2 to H4 the threshold may depend on D and on the fixed dyadic level j of a. A direct supplier z forces j < v₂(z−1) < D, so only finitely many levels are needed in each window.
-/

-- Credit: @ihor-sokoliuk
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2_H2_R1
open Finset

def H1 : Prop :=
  ∃ K : ℕ, ∀ D : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1) → A ≤ padicValNat 2 n →
    let a := padicValNat 2 n
    let U := ∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r)
    (S.filter (fun z => z^n.factorization z ≤ D ∧ (¬ z ∣ 2^a+1) ∧ z^n.factorization z ∣ U)).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ D j : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1) → A ≤ padicValNat 2 n → padicValNat 2 (padicValNat 2 n) = j →
    let a := padicValNat 2 n
    let w := fun z : ℕ => padicValNat z (2^(z-1)-1)
    (S.filter (fun z => z^n.factorization z ≤ D ∧ z ∣ 2^a+1 ∧ w z + padicValNat z a < n.factorization z)).card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ D j : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1) → A ≤ padicValNat 2 n → padicValNat 2 (padicValNat 2 n) = j →
    let a := padicValNat 2 n
    let w := fun z : ℕ => padicValNat z (2^(z-1)-1)
    (S.filter (fun z => z^n.factorization z ≤ D ∧ z ∣ 2^a+1 ∧ w z=1 ∧ n.factorization z = 1 + padicValNat z a)).card ≤ K

def H4 : Prop :=
  ∃ K : ℕ, ∀ D j : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∃ c ∈ S, c%3=2 ∧ n.factorization c % 2=0 ∧
    (2^padicValNat 2 n+1).factorization c % 2=1 ∧
    ∃ r ∈ n.primeFactors, 3<r ∧ r≠c ∧ (1+r^n.factorization r).factorization c % 2=1) → A ≤ padicValNat 2 n → padicValNat 2 (padicValNat 2 n) = j →
    let a := padicValNat 2 n
    let w := fun z : ℕ => padicValNat z (2^(z-1)-1)
    (S.filter (fun z => z^n.factorization z ≤ D ∧ z ∣ 2^a+1 ∧ 2 ≤ w z ∧ n.factorization z = w z + padicValNat z a)).card ≤ K



theorem plus_valuation {p a : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (ha : a ≠ 0) (hd : p ∣ 2^a+1) :
    padicValNat p (2^a+1) = padicValNat p (2^(p-1)-1) + padicValNat p a := by
  let : Fact p.Prime := ⟨pp⟩
  have odd := pp.odd_of_ne_two p2
  have pgt := pp.one_lt
  have nd : ¬p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have ndpow (k : ℕ) : ¬p ∣ 2^k := fun h => nd (pp.dvd_of_dvd_pow h)
  have pred : p-1 ≠ 0 := by omega
  have giant (k : ℕ) (hk : k ≠ 0) : 1 < 2^k := Nat.one_lt_pow hk (by decide)
  have fermat : p ∣ 2^(p-1)-1 := by
    have h := Nat.ModEq.pow_totient (pp.coprime_iff_not_dvd.mpr nd).symm
    rw [Nat.totient_prime pp] at h
    exact h.symm.dvd'
  let x := 2^a
  have xpos : 1 < x := giant _ ha
  have subnz : ¬p ∣ x-1 := by
    intro hs
    have sm : x+1 = (x-1)+2 := by omega
    have hh : p ∣ (x-1)+2 := sm ▸ hd
    exact nd ((Nat.dvd_add_right hs).mp hh)
  have difference : x^2-1 = (x+1)*(x-1) := by
    have hh : x = (x-1)+1 := by omega
    nth_rw 1 [hh]
    have hprod : ((x-1)+1)^2 = (x+1)*(x-1)+1 := by nth_rw 2 [hh]; ring
    omega
  have dv : p ∣ x^2-1 := difference ▸ (dvd_mul_of_dvd_left hd _)
  have first := padicValNat.pow_sub_pow odd (show 1 < x^2 by nlinarith) dv (ndpow (2*a) ∘ by
    intro h
    simpa only [x, ← pow_mul, Nat.mul_comm] using h) pred
  have second := padicValNat.pow_sub_pow odd (giant _ pred) fermat (ndpow _) (show 2*a ≠ 0 by positivity)
  simp only [one_pow] at first second
  have swap : (x^2)^(p-1) = (2^(p-1))^(2*a) := by dsimp [x]; simp only [← pow_mul]; congr 1; ring
  rw [swap,second,difference,padicValNat.mul (show x+1 ≠ 0 by omega) (show x-1 ≠ 0 by omega),
    padicValNat.eq_zero_of_not_dvd subnz,
    padicValNat.eq_zero_of_not_dvd (show ¬p ∣ p-1 by
      intro h; have := Nat.le_of_dvd (by omega : 0<p-1) h; omega),
    padicValNat.mul (by decide) ha,padicValNat.eq_zero_of_not_dvd nd] at first
  simpa [x] using first.symm




theorem dyadic_level {p a : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (ha : a ≠ 0)
    (hd : p ∣ 2^a+1) : padicValNat 2 a < padicValNat 2 (p-1) := by
  have hgt := pp.one_lt
  have pred : p-1 ≠ 0 := by omega
  have nd : ¬p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have ferm := Nat.ModEq.pow_totient ((pp.coprime_iff_not_dvd.mpr nd).symm)
  rw [Nat.totient_prime pp] at ferm
  by_contra! le
  let s := 2^(padicValNat 2 (p-1))
  let r := (p-1)/s
  have sr : s*r = p-1 := by
    dsimp only [r,s]
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
  have odd : Odd r := by
    have cp := Nat.coprime_ordCompl Nat.prime_two pred
    rw [Nat.coprime_two_left] at cp
    simpa only [r,s,← Nat.factorization_def _ Nat.prime_two] using cp
  obtain ⟨k,hk⟩ := (padicValNat_dvd_iff_le ha).mpr le
  change a = s*k at hk
  have d : p-1 ∣ a*r := ⟨k,by rw [hk,← sr]; ring⟩
  have minus : p ∣ 2^(a*r)-1 := ferm.symm.dvd'.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 d)
  have plus : p ∣ 2^(a*r)+1 := by
    rw [pow_mul]
    exact hd.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (x := 2^a) (y := 1))
  have pos : 0 < (2:ℕ)^(a*r) := by positivity
  have eq : 2^(a*r)+1 = (2^(a*r)-1)+2 := by omega
  exact nd ((Nat.dvd_add_right minus).mp (eq ▸ plus))

theorem level_lt_window {p a n D : ℕ} (pp : p.Prime) (p2 : p≠2) (ha : a≠0)
    (hn : n ≠ 0) (hsq : p^2 ∣ n) (hd : p^n.factorization p ≤ D)
    (supply : p ∣ 2^a+1) : padicValNat 2 a < D := by
  have e := (pp.pow_dvd_iff_le_factorization hn).mp hsq
  have hp := (Nat.pow_le_pow_right pp.pos e).trans hd
  have sp := dyadic_level pp p2 ha supply
  have sk := Nat.padicValNat_le_self (p := 2) (p-1)
  have pd := Nat.le_of_dvd (pow_pos pp.pos 2) (dvd_pow_self p (by decide : (2:ℕ) ≠ 0))
  omega




theorem balance {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0 < padicValNat 2 n)
    (pp : z.Prime) (p2 : z ≠ 2) :
    let a := padicValNat 2 n
    let U := ∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r)
    n.factorization z = padicValNat z (2^a+1) + padicValNat z U := by
  dsimp only
  let : Fact z.Prime := ⟨pp⟩
  have hn : n ≠ 0 := h.2.ne'
  have two : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two,?_,hn⟩
    apply (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr
    rw [Nat.factorization_def n Nat.prime_two]; omega
  have eq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ two,Nat.factorization_def n Nat.prime_two,add_comm 1] at eq
  have v := congrArg (padicValNat z) eq
  have B0 : ((2:ℕ)^padicValNat 2 n + 1) ≠ 0 := Nat.succ_ne_zero _
  have U0 : (∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
  rw [padicValNat.mul B0 U0,padicValNat.mul (by decide : 2≠0) hn,
    padicValNat.eq_zero_of_not_dvd (show ¬z ∣ 2 from fun hh => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp hh)),
    zero_add] at v
  simpa only [Nat.factorization_def n pp] using v.symm

theorem split_sources {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0 < padicValNat 2 n)
    (pp : z.Prime) (p2 : z ≠ 2) :
    let a := padicValNat 2 n
    let e := n.factorization z
    let w := padicValNat z (2^(z-1)-1)
    let U := ∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r)
    ((¬z ∣ 2^a+1) ∧ z^e ∣ U) ∨
    (z ∣ 2^a+1 ∧ w + padicValNat z a < e) ∨
    (z ∣ 2^a+1 ∧ w=1 ∧ e = 1 + padicValNat z a) ∨
    (z ∣ 2^a+1 ∧ 2 ≤ w ∧ e = w + padicValNat z a) := by
  dsimp only
  let : Fact z.Prime := ⟨pp⟩
  have eq := balance h ha pp p2
  dsimp only at eq
  by_cases hd : z ∣ 2^padicValNat 2 n + 1
  · have odd := plus_valuation pp p2 ha.ne' hd
    rw [odd] at eq
    have nd : ¬ z ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
    have ferm := Nat.ModEq.pow_totient ((pp.coprime_iff_not_dvd.mpr nd).symm)
    rw [Nat.totient_prime pp] at ferm
    have zgt := pp.one_lt
    have nonzero : 2 ^ (z-1) - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by decide))
    have wp : 1 ≤ padicValNat z (2^(z-1)-1) := by
      apply (padicValNat_dvd_iff_le nonzero).mp
      simpa only [pow_one] using ferm.symm.dvd'
    by_cases lt : padicValNat z (2^(z-1)-1) + padicValNat z (padicValNat 2 n) < n.factorization z
    · exact Or.inr (Or.inl ⟨hd,lt⟩)
    · by_cases w1 : padicValNat z (2^(z-1)-1) = 1
      · exact Or.inr (Or.inr (Or.inl ⟨hd,w1,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hd,by omega,by omega⟩))
  · left
    rw [padicValNat.eq_zero_of_not_dvd hd,zero_add] at eq
    exact ⟨hd,(padicValNat_dvd_iff_le (Finset.prod_ne_zero_iff.mpr (fun r _ => by omega))).mpr eq.le⟩



theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2.H2 := by
  classical
  rintro ⟨K₁,b₁⟩ ⟨K₂,b₂⟩ ⟨K₃,b₃⟩ ⟨K₄,b₄⟩
  refine ⟨K₁+K₂+K₃+K₄,?_⟩
  intro D
  obtain ⟨A₁,h₁⟩ := b₁ D
  let A₂ (j : ℕ) := Classical.choose (b₂ D j)
  let A₃ (j : ℕ) := Classical.choose (b₃ D j)
  let A₄ (j : ℕ) := Classical.choose (b₄ D j)
  refine ⟨max 1 (max A₁ (max ((range D).sup A₂) (max ((range D).sup A₃) ((range D).sup A₄)))),?_⟩
  intro n hn S hS hc hprod h3 heven hq hsrc hcert ha
  let a := padicValNat 2 n
  let U := ∏ r ∈ n.primeFactors.erase 2, (1+r^n.factorization r)
  let w := fun z : ℕ => padicValNat z (2^(z-1)-1)
  let T₁ := S.filter (fun z => z^n.factorization z ≤ D ∧ (¬ z ∣ 2^a+1) ∧ z^n.factorization z ∣ U)
  have bound₁ : T₁.card ≤ K₁ := h₁ n hn S hS hc hprod h3 heven hq hsrc hcert (by omega)
  let T₂ := S.filter (fun z => z^n.factorization z ≤ D ∧ z ∣ 2^a+1 ∧ w z + padicValNat z a < n.factorization z)
  have bound₂ : T₂.card ≤ K₂ := by
    by_cases level : padicValNat 2 a < D
    · have hs := Finset.le_sup (f := A₂) (Finset.mem_range.mpr level)
      apply Classical.choose_spec (b₂ D (padicValNat 2 a)) n hn S hS hc hprod h3 heven hq hsrc hcert _ rfl
      change A₂ (padicValNat 2 a) ≤ padicValNat 2 n
      omega
    · have empty : T₂ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzS,hd,hevenSource,_⟩ := mem_filter.mp hz
        obtain ⟨prime,ne2,sq⟩ := (hS z).mp hzS
        exact level (level_lt_window prime ne2 (by dsimp [a]; omega) hn.2.ne' sq hd hevenSource)
      simp [empty]
  let T₃ := S.filter (fun z => z^n.factorization z ≤ D ∧ z ∣ 2^a+1 ∧ w z=1 ∧ n.factorization z = 1 + padicValNat z a)
  have bound₃ : T₃.card ≤ K₃ := by
    by_cases level : padicValNat 2 a < D
    · have hs := Finset.le_sup (f := A₃) (Finset.mem_range.mpr level)
      apply Classical.choose_spec (b₃ D (padicValNat 2 a)) n hn S hS hc hprod h3 heven hq hsrc hcert _ rfl
      change A₃ (padicValNat 2 a) ≤ padicValNat 2 n
      omega
    · have empty : T₃ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzS,hd,hevenSource,_⟩ := mem_filter.mp hz
        obtain ⟨prime,ne2,sq⟩ := (hS z).mp hzS
        exact level (level_lt_window prime ne2 (by dsimp [a]; omega) hn.2.ne' sq hd hevenSource)
      simp [empty]
  let T₄ := S.filter (fun z => z^n.factorization z ≤ D ∧ z ∣ 2^a+1 ∧ 2 ≤ w z ∧ n.factorization z = w z + padicValNat z a)
  have bound₄ : T₄.card ≤ K₄ := by
    by_cases level : padicValNat 2 a < D
    · have hs := Finset.le_sup (f := A₄) (Finset.mem_range.mpr level)
      apply Classical.choose_spec (b₄ D (padicValNat 2 a)) n hn S hS hc hprod h3 heven hq hsrc hcert _ rfl
      change A₄ (padicValNat 2 a) ≤ padicValNat 2 n
      omega
    · have empty : T₄ = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzS,hd,hevenSource,_⟩ := mem_filter.mp hz
        obtain ⟨prime,ne2,sq⟩ := (hS z).mp hzS
        exact level (level_lt_window prime ne2 (by dsimp [a]; omega) hn.2.ne' sq hd hevenSource)
      simp [empty]
  have incl : S.filter (fun z => z^n.factorization z ≤ D) ⊆ ((T₁ ∪ T₂) ∪ T₃) ∪ T₄ := by
    intro z hz
    obtain ⟨hs,hd⟩ := mem_filter.mp hz
    obtain ⟨prime,odd,_⟩ := (hS z).mp hs
    rcases split_sources hn (by omega) prime odd with one | two | three | four
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs,hd,one⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs,hd,two⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs,hd,three⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,hd,four⟩)
  have hu₁ := card_union_le T₁ T₂
  have hu₂ := card_union_le (T₁ ∪ T₂) T₃
  have hu₃ := card_union_le ((T₁ ∪ T₂) ∪ T₃) T₄
  have hi := card_le_card incl
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R2_H2_R1
