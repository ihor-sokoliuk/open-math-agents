import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2_H1_R1

/-! # The quadratic character and the lifted half power
Uses @Ethant35's order and concentration lemmas. -/
namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2_H1_R1
open Polynomial OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2

theorem nz_three {p : ℕ} (big : 5 < p) : (3 : ZMod p) ≠ 0 := by
  change ((3:ℕ):ZMod p) ≠ 0
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

theorem half_ne {p : ℕ} (big : 5 < p) (gen : orderOf (3:ZMod p)=p-1) :
    (3:ZMod p)^(p/2) ≠ 1 := by
  intro h
  have dv := orderOf_dvd_of_pow_eq_one h
  rw [gen] at dv
  have := Nat.le_of_dvd (by omega : 0 < p/2) dv
  omega

theorem nonsquare_classes {p : ℕ} (big : 5 < p) (hp : p.Prime) :
    (¬IsSquare (3:ZMod p)) ↔ p%12=5 ∨ p%12=7 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have nod : ¬3∣p := fun h => (by omega : 3≠p) ((Nat.dvd_prime_two_le hp (by decide : 2≤3)).mp h)
  have non : ¬IsSquare (2 : ZMod 3) := by
    rintro ⟨x,h⟩
    have tbl : ∀ i : ZMod 3, (2:ZMod 3)≠i*i := by decide
    exact tbl x h
  have pos : IsSquare (1 : ZMod 3) := ⟨1,by decide⟩
  have table : ∀ j : Fin 12, ((j.val%4=1 ∧ j.val%3=2) ∨ (j.val%4=3 ∧ j.val%3=1)) ↔
      (j.val=5 ∨ j.val=7) := by decide
  have crt : ((p%4=1 ∧ p%3=2) ∨ (p%4=3 ∧ p%3=1)) ↔ (p%12=5 ∨ p%12=7) := by
    have h := table ⟨p%12,Nat.mod_lt _ (by decide)⟩
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 4∣12),Nat.mod_mod_of_dvd _ (by decide : 3∣12)] using h
  rw [←crt]
  by_cases a : p%4=1
  · have q := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=3) a (by decide)
    norm_num only [Nat.cast_ofNat] at q
    rw [q,←ZMod.natCast_mod p 3]
    rcases (by omega : p%3=1 ∨ p%3=2) with b|b <;> simp [a,b,pos,non]
  · have b4 : p%4=3 := by omega
    have q := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p:=p) (q:=3) b4 (by decide) (by omega)
    norm_num only [Nat.cast_ofNat] at q
    rw [q,not_not,←ZMod.natCast_mod p 3]
    rcases (by omega : p%3=1 ∨ p%3=2) with b|b <;> simp [b4,b,pos,non]

theorem lift_minus {p : ℕ} (hp : p.Prime) (x : ℤ) (m : ℕ) (hx : ¬(p:ℤ)∣x-1) :
    ((p:ℤ)^m ∣ x^2-1) ↔ (p:ℤ)^m ∣ x+1 := by
  rw [show x^2-1=(x+1)*(x-1) by ring]
  exact ⟨(Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right m hx,
    fun d => dvd_mul_of_dvd_left d _⟩

theorem boundary_power {p : ℕ} (big : 5 < p) (hp : p.Prime) (gen : orderOf (3:ZMod p)=p-1) (m : ℕ) :
    ((p:ℤ)^m ∣ eval 3 (cyclotomic (p-1) ℤ)) ↔ (p:ℤ)^m ∣ (3:ℤ)^((p-1)/2)+1 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have hhalf : (p-1)/2=p/2 := by omega
  have double : p-1=(p-1)/2*2 := by omega
  have bad : ¬(p:ℤ) ∣ (3:ℤ)^((p-1)/2)-1 := by
    intro dvd
    have mod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd
    push_cast at mod
    exact half_ne big gen (by rw [←hhalf];exact sub_eq_zero.mp mod)
  have cf := concentrate (a:=3) hp (by simpa using nz_three big) m
  norm_num only [Nat.cast_ofNat] at cf
  rw [gen] at cf
  calc
    _ ↔ (p:ℤ)^m ∣ (3:ℤ)^(p-1)-1 := cf.symm
    _ ↔ _ := by
      conv_lhs => rw [double,pow_mul]
      exact lift_minus hp _ m bad

theorem characterization : H2 := by
  intro p big hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro dvd
    have first := (dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans dvd
    have g := (order_from_factor (a:=3) hp (by omega : 0 < p-1) (by omega) (by simpa using first)).1.symm
    norm_num only [Nat.cast_ofNat] at g
    have no := fun sq => half_ne big g ((ZMod.euler_criterion p (nz_three big)).mp sq)
    exact ⟨(nonsquare_classes big hp).mp no,g,(boundary_power big hp g 2).mp dvd⟩
  · rintro ⟨_,g,h⟩
    exact (boundary_power big hp g 2).mpr h

theorem equivalent : H1 ↔ OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2.H1 := by
  refine ⟨fun h => main h characterization,?_⟩
  intro parent n hn ne hp residues g d
  apply parent n hn ne hp
  apply (characterization (n+1) (by omega) hp).mpr
  simpa using And.intro residues (And.intro g d)

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2_H1_R1

theorem OMA.solution : OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2_H1_R1.H2 :=
  OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R2_H1_R1.characterization
