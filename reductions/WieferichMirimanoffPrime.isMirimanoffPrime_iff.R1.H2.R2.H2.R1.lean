import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-! # Shifted binomial coefficients at p = 3n+2

Starting from @Eloitor's unsigned Stirling criterion, expand the
rising factorial to any precision. The linear term gives a collision
law for all natural shifts. For p prime and n < p, either all residues
are 1 or the first p shifts enumerate every lift of 1 exactly once. -/

namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2_H2_R1

open Finset

/-- Truncation of the rising factorial with a natural remainder. -/
def H1 : Prop :=
  ∀ n x k : ℕ, ∃ r : ℕ,
    n.factorial * (x+n).choose n =
      (∑ j ∈ range k, Nat.stirlingFirst (n+1) (j+1) * x^j) + x^k * r

/-- Complete coverage of the lifts of 1 at the original cutoff. -/
def H2 : Prop :=
  ∀ n : ℕ, 970000000000000 ≤ 3*n+2 → (3*n+2).Prime →
    let p := 3*n+2
    (range p).image (fun a => (a*p+n).choose n % p^2) =
      (range p).image (fun b => 1+p*b)

lemma linear (expansion : H1) (n p a : ℕ) :
    n.factorial * (a*p+n).choose n ≡
      n.factorial + p * (a * Nat.stirlingFirst (n+1) 2) [MOD p^2] := by
  obtain ⟨r,hr⟩ := expansion n (a*p) 2
  simp only [sum_range_succ, sum_range_zero, Nat.stirlingFirst_one_right,
    pow_zero, pow_one, mul_one, zero_add] at hr
  rw [hr, show (a*p)^2*r = (a^2*r)*p^2 by ring,
    Nat.add_mul_modulus_modEq_iff, show Nat.stirlingFirst (n+1) 2 * (a*p) =
      p * (a * Nat.stirlingFirst (n+1) 2) by ring]

lemma collision (expansion : H1) {n p : ℕ} (hp : p.Prime) (hn : n < p) (a b : ℕ) :
    (a*p+n).choose n % p^2 = (b*p+n).choose n % p^2 ↔
      p ∣ Nat.stirlingFirst (n+1) 2 ∨ a ≡ b [MOD p] := by
  let c := Nat.stirlingFirst (n+1) 2
  have hf : (p^2).Coprime n.factorial := (hp.coprime_factorial_of_lt hn).pow_left 2
  have eq : (a*p+n).choose n ≡ (b*p+n).choose n [MOD p^2] ↔
      a*c ≡ b*c [MOD p] := by
    have ha := linear expansion n p a
    have hb := linear expansion n p b
    constructor
    · intro h
      have e := ha.symm.trans ((h.mul_left n.factorial).trans hb)
      rw [pow_two] at e
      exact Nat.ModEq.mul_left_cancel' hp.ne_zero (Nat.ModEq.add_left_cancel' _ e)
    · intro h
      have e := (h.mul_left' p).add_left n.factorial
      rw [← pow_two] at e
      exact Nat.ModEq.cancel_left_of_coprime hf (ha.trans (e.trans hb.symm))
  change (a*p+n).choose n ≡ (b*p+n).choose n [MOD p^2] ↔ p ∣ c ∨ a ≡ b [MOD p]
  rw [eq]
  constructor
  · intro h
    by_cases h0 : p ∣ c
    · exact Or.inl h0
    · exact Or.inr (Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr h0) h)
  · rintro (h | h)
    · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h a)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h b)).symm
    · exact h.mul_right _

lemma lift_one (expansion : H1) {n p : ℕ} (hp : p.Prime) (hn : n < p) (a : ℕ) :
    (a*p+n).choose n ≡ 1 [MOD p] := by
  have h := (linear expansion n p a).of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
  have e : n.factorial + p * (a * Nat.stirlingFirst (n+1) 2) ≡ n.factorial [MOD p] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_factorial_of_lt hn)
  rw [mul_one]
  exact h.trans e

lemma range_eq (expansion : H1) {n p : ℕ} (hp : p.Prime) (hn : n < p)
    (hc : ¬ p ∣ Nat.stirlingFirst (n+1) 2) :
    (range p).image (fun a => (a*p+n).choose n % p^2) =
      (range p).image (fun b => 1+p*b) := by
  have hi : Set.InjOn (fun a => (a*p+n).choose n % p^2) ↑(range p) := by
    intro a ha b hb h
    have e := ((collision expansion hp hn a b).mp h).resolve_left hc
    change a % p = b % p at e
    rwa [Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] at e
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    let y := (a*p+n).choose n % p^2
    have hy : y < p*p := by rw [← pow_two]; exact Nat.mod_lt _ (pow_pos hp.pos _)
    have hm : y % p = 1 := by
      unfold y
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0))]
      exact Eq.trans (lift_one expansion hp hn a) (Nat.mod_eq_of_lt hp.one_lt)
    refine mem_image.mpr ⟨y/p, mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr hy), ?_⟩
    rw [← hm]
    exact Nat.mod_add_div y p
  · rw [card_image_of_injOn hi]
    exact card_image_le

lemma constant (expansion : H1) {n p : ℕ} (hp : p.Prime) (hn : n < p)
    (hc : p ∣ Nat.stirlingFirst (n+1) 2) :
    (range p).image (fun a => (a*p+n).choose n % p^2) = {1} := by
  have h1 : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have all (a : ℕ) : (a*p+n).choose n % p^2 = 1 := by
    simpa only [zero_mul, zero_add, Nat.choose_self, Nat.mod_eq_of_lt h1] using
      (collision expansion hp hn a 0).mpr (Or.inl hc)
  ext x
  rw [mem_image, mem_singleton]
  constructor
  · rintro ⟨a,_,rfl⟩
    exact all a
  · rintro rfl
    exact ⟨0,mem_range.mpr hp.pos,all 0⟩

theorem necessary (expansion : H1) (h : OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2.H2) : H2 := by
  intro n hcut hp
  exact range_eq expansion hp (by omega : n < 3*n+2) (h n hcut hp)

theorem main : H1 → H2 → OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2.H2 := by
  intro expansion cover n hcut hp hc
  have e := (constant expansion hp (by omega : n < 3*n+2) hc).symm.trans (cover n hcut hp)
  have hit : 1+(3*n+2)*1 ∈ ({1} : Finset ℕ) := by
    rw [e]
    exact mem_image.mpr ⟨1,mem_range.mpr hp.one_lt,rfl⟩
  have := mem_singleton.mp hit
  omega

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2_H2_R1
