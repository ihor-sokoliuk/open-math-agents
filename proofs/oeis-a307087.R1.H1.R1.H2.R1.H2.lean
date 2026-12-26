import OMAReductions.R_oeis_a307087_R1_H1_R1_H2_R1

/-! # Spacing of small entries in the remainder recurrence

We use the recurrence from the [original statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a307087.lean).
The division quotient approximates the smaller input up to a factor of two
and an additive two. A congruence for the fourth entry bounds a large
intervening second entry when the first and fourth are both small.
-/
open OMA.S_oeis_a307087
namespace A307087Spacing

private abbrev r (a b : ℕ) := b*a%(b+a+1)
private abbrev q (a b : ℕ) := b*a/(b+a+1)

private theorem spacing (a b B : ℕ) (ha : 0<a) (hB : a≤B)
    (hsmall : r a b≤B ∨ r b (r a b)≤B) : b≤(B+2)^4+4*B := by
  by_contra! big
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  let D := t*(t+2)
  have hD : D≤(B+2)^2 := by
    dsimp [D]
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hD2 : D^2≤(B+2)^4 := by
    calc D^2 ≤ ((B+2)^2)^2 := Nat.pow_le_pow_left hD 2
         _ = _ := by ring
  have hD1 : D≤D^2 := by simpa [sq] using Nat.le_mul_self D
  let c := b-D
  have hcb : c+D=b := Nat.sub_add_cancel (by omega)
  have csmall : c < b+(t+1)+1 := by omega
  have split : b*(t+1)=c+(b+(t+1)+1)*t := by
    dsimp [D] at hcb
    nlinarith
  have cval : r (t+1) b=c := by
    change b*(t+1)%(b+(t+1)+1)=c
    rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt csmall]
  change r (t+1) b ≤ B ∨ r b (r (t+1) b) ≤ B at hsmall
  rw [cval] at hsmall
  rcases hsmall with hc | hd
  · omega
  let P := c+b+1
  have hsum : 4*(c*b)+D^2=(b+c)^2 := by
    rw [←hcb]
    ring
  have hpos : 1≤b+c := by omega
  have hprod : (b+c)^2 = 1+((b+c)-1)*P := by
    have hs := Nat.sub_add_cancel hpos
    dsimp [P]
    nlinarith [congrArg (fun x : ℕ => x*(b+c+1)) hs]
  have hmod : r b c ≡ c*b [MOD P] := Nat.mod_modEq _ _
  have hres : 4*(r b c)+D^2 ≡ 1 [MOD P] := by
    have hh := (hmod.mul_left 4).add_right (D^2)
    rw [hsum,hprod] at hh
    exact hh.trans (by change (1+((b+c)-1)*P)%P=1%P; simp)
  have hlt : 4*(r b c)+D^2 < P := by dsimp [P]; omega
  have hP : 1<P := by dsimp [P]; omega
  change (4*(r b c)+D^2)%P=1%P at hres
  rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hP] at hres
  by_cases z : t=0
  · simp [D,z] at hres
  · have ht : 1≤t := by omega
    have dlarge : 3≤D := by dsimp [D]; nlinarith
    omega

private theorem quotientOrdered (a b : ℕ) (hab : a≤b) :
    q a b≤a ∧ a≤2*q a b+2 := by
  let P := b+a+1
  have hp : 0<P := by dsimp [P]; omega
  have hqr : b*a=(b*a%P)+P*q a b := (Nat.mod_add_div _ _).symm
  have hr := Nat.mod_lt (b*a) hp
  have hup : b*a<(q a b+1)*P := by nlinarith
  have hmain : a*P≤2*(b*a)+P := by
    dsimp [P]
    nlinarith [Nat.mul_le_mul_left a hab]
  constructor
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    dsimp [P]
    nlinarith
  · have hmul : a*P<(2*q a b+3)*P := by nlinarith
    have hh := Nat.lt_of_mul_lt_mul_right hmul
    omega

private theorem quotient (a b : ℕ) :
    q a b ≤ min a b ∧ min a b ≤ 2*q a b+2 := by
  rcases le_total a b with h|h
  · simpa only [min_eq_left h] using quotientOrdered a b h
  · simpa only [min_eq_right h, q, Nat.mul_comm b a,Nat.add_comm b a] using quotientOrdered b a h

private theorem window (a b B : ℕ)
    (h : (a≤B ∧ (b≤B ∨ r a b≤B ∨ r b (r a b)≤B)) ∨
      (b≤B ∧ (r a b≤B ∨ r b (r a b)≤B)) ∨ (r a b≤B ∧ r b (r a b)≤B)) :
    ∃ i : ℕ, i≤3 ∧ (step^[i] (a,b)).1+(step^[i] (a,b)).2 ≤ (B+2)^4+5*B := by
  rcases h with ⟨ha,hb|hcd⟩ | ⟨hb,hc|hd⟩ | ⟨hc,hd⟩
  · exact ⟨0,by decide,by change a+b ≤ _; omega⟩
  · by_cases ha0 : a=0
    · subst a
      exact ⟨2,by decide,by change r 0 b+r b (r 0 b) ≤ _; simp [r]⟩
    · have bound := spacing a b B (by omega) ha hcd
      exact ⟨0,by decide,by change a+b ≤ _; omega⟩
  · exact ⟨1,by decide,by change b+r a b ≤ _; omega⟩
  · by_cases hb0 : b=0
    · subst b
      exact ⟨1,by decide,by change 0+r a 0 ≤ _; simp [r]⟩
    · have bound := spacing b (r a b) B (by omega) hb (Or.inl hd)
      exact ⟨1,by decide,by change b+r a b ≤ _; omega⟩
  · exact ⟨2,by decide,by change r a b+r b (r a b) ≤ _; omega⟩

/-- For every odd first entry at least three there is a window whose fourth entry
equals the first and whose second entry attains the quartic spacing scale. -/
theorem sharp_spacing (h : ℕ) :
    let a := 2*h+3
    ∃ b : ℕ, 2*b+2+a^2=a^4+4*a ∧
      (step^[2] (a,b)).2=a := by
  let a := 2*h+3
  let u := h^2+3*h+2
  let c := 8*u*(h^2+3*h+1)+6*u+4*h+5
  let b := c+4*u
  refine ⟨b,?_,?_⟩
  · dsimp [a,b,c,u]
    ring
  · have h1 : b*a=c+(b+a+1)*(2*h+2) := by dsimp [a,b,c,u]; ring
    have h2 : c*b=a+(c+b+1)*(4*u^2+2*h+2) := by dsimp [a,b,c,u]; ring
    have hc : c<b+a+1 := by dsimp [b]; omega
    have ha : a<c+b+1 := by dsimp [a,b,c]; omega
    have hval : r a b=c := by
      change b*a%(b+a+1)=c
      rw [h1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    change r b (r a b)=a
    rw [hval]
    change c*b%(c+b+1)=a
    rw [h2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

end A307087Spacing

theorem OMA.solution : OMA.R_oeis_a307087_R1_H1_R1_H2_R1.H2 :=
  ⟨A307087Spacing.spacing,A307087Spacing.quotient,A307087Spacing.window⟩

