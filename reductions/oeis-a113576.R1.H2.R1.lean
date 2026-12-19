import OMAReductions.R_oeis_a113576_R1

/-!
# A prime-power counting criterion for decimal palindromes

Put L = 2n-1. Inside the progression 1 modulo L, use the subprogression
3 modulo 4 to remove every square. A remaining nonprime prime power q^k
has q = 3 modulo 4, k odd and k ≥ 3. Encode it by (q/4, k/2) to obtain
a uniform upper bound on the number of exceptions below 10^L.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a113576_R1_H2_R1
open Finset OMA.S_oeis_a113576
open scoped Classical

/-- Lower bound for prime powers among the palindromes in the subprogression. -/
def H1 : Prop := ∀ n : ℕ, 100 < n →
    let L := 2*n-1
    (10^((L+2)/3)/4)*(2*L) < ((range (10^L)).filter fun x =>
      IsPrimePow x ∧ (Nat.digits 10 x).length=L ∧
      (Nat.digits 10 x).reverse=Nat.digits 10 x ∧ L∣x-1 ∧ x%4=3).card

/-- All nonprime prime powers in this mod-4 class, even without digit or
palindrome restrictions, fit into a cube-root-sized rectangle. -/
def H2 : Prop := ∀ L : ℕ,
    ((range (10^L)).filter fun x => IsPrimePow x ∧ ¬x.Prime ∧ x%4=3).card ≤
    (10^((L+2)/3)/4)*(2*L)

/-- The class retained by the counting criterion is exactly 1+2L modulo 4L. -/
theorem subprogression {L x : ℕ} (hL : L%2=1) (hx : 1 ≤ x) :
    (L∣x-1 ∧ x%4=3) ↔ ∃ t : ℕ, x=1+L*(4*t+2) := by
  constructor
  · rintro ⟨⟨j,hj⟩,hr⟩
    have e : x=1+L*j := by omega
    have mod : (L%4)*(j%4)%4=2 := by
      rw [← Nat.mul_mod]
      omega
    have r : j%4=2 := by
      have lr : L%4=1 ∨ L%4=3 := by omega
      rcases lr with h | h <;> rw [h] at mod <;> omega
    exact ⟨j/4,by rwa [show 4*(j/4)+2=j by omega]⟩
  · rintro ⟨t,rfl⟩
    have eq : (1+L*(4*t+2))%4=3 := by
      have e : 1+L*(4*t+2)=4*(L*t)+(2*L+1) := by ring
      rw [e]
      omega
    exact ⟨by simp,eq⟩

/-- When 25 divides the digit length, the chosen progression forces the
last digits 51. A decimal palindrome must then start with 15. Digits in
Nat.digits are listed from the least significant position. -/
theorem boundary_digits {L x : ℕ} (h25 : 25 ∣ L) (hL : L ∣ x-1)
    (h4 : x%4=3) (hp : (Nat.digits 10 x).reverse = Nat.digits 10 x) :
    ∃ ds : List ℕ, Nat.digits 10 x = 1 :: 5 :: ds ∧
      Nat.digits 10 x = ds.reverse ++ [5,1] := by
  have dv := h25.trans hL
  have suffix : x%100=51 := by omega
  have d : Nat.digits 10 x = 1 :: 5 :: Nat.digits 10 (x/10/10) := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : x ≠ 0),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : x/10 ≠ 0)]
    rw [show x%10=1 by omega,show x/10%10=5 by omega]
  refine ⟨_,d,?_⟩
  calc
    Nat.digits 10 x = (Nat.digits 10 x).reverse := hp.symm
    _ = _ := by rw [d]; simp


theorem proper_power_parameters {x : ℕ} (hp : IsPrimePow x) (hn : ¬x.Prime)
    (hm : x%4=3) : ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ q%4=3 ∧ k%2=1 ∧ q^k=x := by
  obtain ⟨q,k,hq,hk,e⟩ := (isPrimePow_nat_iff x).mp hp
  have ns (a : ℕ) : a^2%4≠3 := by
    rw [pow_two,Nat.mul_mod]
    have b := Nat.mod_lt a (by decide : 0<4)
    interval_cases h : a%4 <;> decide
  have ko : k%2=1 := by
    by_contra! h
    have even : k=(k/2)*2 := by omega
    have eq : x=(q^(k/2))^2 := by rw [← pow_mul,←even,e]
    exact ns _ (eq ▸ hm)
  have k3 : 3 ≤ k := by
    by_contra! h
    have one : k=1 := by omega
    rw [one,pow_one] at e
    exact hn (e ▸ hq)
  have qo : q%2=1 := by
    by_contra! h
    have q2 : q=2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (by omega) |>.symm
    have dv : 2∣x := by rw [←e,q2]; exact dvd_pow_self 2 (by omega)
    omega
  have q3 : q%4=3 := by
    by_contra! h
    have q1 : q ≡ 1 [MOD 4] := by change q%4=1; omega
    have pow := q1.pow k
    rw [one_pow,e] at pow
    change x%4=1 at pow
    omega
  exact ⟨q,k,hq,k3,q3,ko,e⟩

theorem main : H1 → H2 → OMA.R_oeis_a113576_R1.H2 := by
  intro abundance errors n hn
  let L := 2*n-1
  have enough := abundance n hn
  have upper := errors L
  by_contra! none
  have sub : ((range (10^L)).filter fun x =>
      IsPrimePow x ∧ (Nat.digits 10 x).length=L ∧
      (Nat.digits 10 x).reverse=Nat.digits 10 x ∧ L∣x-1 ∧ x%4=3) ⊆
      ((range (10^L)).filter fun x => IsPrimePow x ∧ ¬x.Prime ∧ x%4=3) := by
    intro x hx
    obtain ⟨hlt,hp,hd,hr,hc,hm⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hlt,hp,fun hprime => none x ⟨hprime,hd,hr,hc⟩,hm⟩
  exact (Nat.not_lt_of_ge ((card_le_card sub).trans upper)) enough

end OMA.R_oeis_a113576_R1_H2_R1
