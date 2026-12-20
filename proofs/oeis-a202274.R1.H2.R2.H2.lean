import OMAReductions.R_oeis_a202274_R1_H2_R2

/-!
# Binary roots and arbitrarily long finite runs

The power sums are isometries on odd inputs. Varying the exponent
at fixed base yields arbitrarily many consecutive unchanged bits.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a202274_R1_H2_R2
open Finset

/-- Divided differences of individual powers have the parity of the exponent. -/
theorem power_difference {a b : ℕ} (ao : Odd a) (bo : Odd b) (i : ℕ) :
    ∃ c : ℕ, a^i+b*c=b^i+a*c ∧ c%2=i%2 := by
  induction i with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨c,eq,hc⟩ := ih
    refine ⟨a*c+b^i,?_,?_⟩
    · rw [pow_succ,pow_succ]
      nlinarith only [congrArg (a*·) eq]
    · have ha := Nat.odd_iff.mp ao
      have hb := Nat.odd_iff.mp (bo.pow (n:=i))
      rw [Nat.add_mod,Nat.mul_mod,ha,hb,hc]; omega

theorem sum_difference {a b : ℕ} (ao : Odd a) (bo : Odd b) (l : ℕ) :
    ∃ c : ℕ, (∑ j ∈ range l, a^j)+b*c=(∑ j ∈ range l, b^j)+a*c ∧ c%2=(l/2)%2 := by
  induction l with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨c,hc,ec⟩ := ih
    obtain ⟨d,hd,ed⟩ := power_difference ao bo l
    refine ⟨c+d,?_,?_⟩
    · rw [sum_range_succ,sum_range_succ]; nlinarith only [hc,hd]
    · rw [Nat.add_mod,ec,ed]; omega

/-- Isometry on odd arguments, simultaneously for every power of two. -/
theorem isometry {e a b : ℕ} (he : e%4=2) (ao : Odd a) (bo : Odd b) (k : ℕ) :
    (1+(∑ j ∈ range (e+1), a^j) ≡ 1+(∑ j ∈ range (e+1), b^j) [MOD 2^k]) ↔
      a ≡ b [MOD 2^k] := by
  obtain ⟨c,eq,par⟩ := sum_difference ao bo (e+1)
  have odd : Odd c := Nat.odd_iff.mpr (by omega)
  have cp : Nat.Coprime (2^k) c := (Nat.coprime_two_left.mpr odd).pow_left k
  let A := ∑ j ∈ range (e+1), a^j
  let B := ∑ j ∈ range (e+1), b^j
  change (1+A ≡ 1+B [MOD 2^k]) ↔ a ≡ b [MOD 2^k]
  have h : A+b*c=B+a*c := eq
  constructor
  · intro hh
    have ab : A ≡ B [MOD 2^k] := Nat.ModEq.add_left_cancel' 1 hh
    have both : B+a*c ≡ B+b*c [MOD 2^k] := h ▸ ab.add_right (b*c)
    exact Nat.ModEq.cancel_right_of_coprime cp (Nat.ModEq.add_left_cancel' _ both)
  · intro hh
    have both : A+b*c ≡ B+b*c [MOD 2^k] := h ▸ (hh.mul_right c).add_left B
    exact (Nat.ModEq.add_right_cancel' _ both).add_left 1

/-- At an odd root modulo M exactly one of the two lifts is a root
modulo 2M. Here M is an even power of two. -/
theorem lift_step {e r k : ℕ} (he : e%4=2) (odd : Odd r)
    (known : 2^(k+1) ∣ 1+(∑ i ∈ range (e+1), r^i)) :
    let M := 2^(k+1)
    let F (x : ℕ) := 1+(∑ i ∈ range (e+1), x^i)
    (2*M ∣ F (r+M)) ↔ ¬ 2*M ∣ F r := by
  intro M F
  have em : Even M := by dsimp [M]; exact even_two.pow_of_ne_zero (by omega)
  obtain ⟨c,eq,hc⟩ := sum_difference (odd.add_even em) odd (e+1)
  have diff : F (r+M) = F r + M*c := by dsimp [F]; nlinarith only [eq]
  obtain ⟨t,ht⟩ := known
  change F r=M*t at ht
  have positive : 0<M := by positivity
  have factor (s : ℕ) : 2*M ∣ M*s ↔ 2 ∣ s := by
    rw [mul_comm 2 M,Nat.mul_dvd_mul_iff_left positive]
  rw [diff,ht,←Nat.mul_add,factor,factor]
  omega

theorem tower {e : ℕ} (he : e%4=2) :
    let F (x : ℕ) := 1+(∑ i ∈ range (e+1), x^i)
    let r : ℕ → ℕ := Nat.rec 1 (fun k z =>
      if 2^(k+2) ∣ F z then z else z+2^(k+1))
    ∀ k, Odd (r k) ∧ r k < 2^(k+1) ∧ 2^(k+1) ∣ F (r k) ∧
      ∀ x, Odd x → (2^(k+1) ∣ F x ↔ x ≡ r k [MOD 2^(k+1)]) := by
  intro F r
  have step (k : ℕ) : r (k+1)=if 2^(k+2) ∣ F (r k) then r k else r k+2^(k+1) := rfl
  have roots (k : ℕ) : Odd (r k) ∧ r k < 2^(k+1) ∧ 2^(k+1) ∣ F (r k) := by
    induction k with
    | zero =>
      change Odd 1 ∧ 1<2 ∧ 2 ∣ 1+∑ i ∈ range (e+1), (1:ℕ)^i
      simp; omega
    | succ k ih =>
      obtain ⟨odd,small,root⟩ := ih
      have md : 2^(k+2)=2*2^(k+1) := by ring
      have mpos : 0<2^(k+1) := by positivity
      have em : Even (2^(k+1)) := even_two.pow_of_ne_zero (by omega)
      rw [step]; split_ifs with h
      · exact ⟨odd,by rw [md]; omega,h⟩
      · refine ⟨odd.add_even em,by rw [md]; omega,?_⟩
        rw [md] at h ⊢
        exact (lift_step he odd root).mpr h
  intro k
  obtain ⟨odd,small,zero⟩ := roots k
  refine ⟨odd,small,zero,?_⟩
  intro x xo
  have z := Nat.modEq_zero_iff_dvd.mpr zero
  have iso := isometry he xo odd (k+1)
  change (F x ≡ F (r k) [MOD 2^(k+1)]) ↔ x ≡ r k [MOD 2^(k+1)] at iso
  exact ⟨fun hx => iso.mp ((Nat.modEq_zero_iff_dvd.mpr hx).trans z.symm),
    fun hx => Nat.modEq_zero_iff_dvd.mp ((iso.mpr hx).trans z)⟩

theorem geometric_shift (p l d : ℕ) :
    (∑ i ∈ range (l+d), p^i) =
      (∑ i ∈ range l, p^i) + p^l*(∑ i ∈ range d, p^i) := by
  rw [sum_range_add,Finset.mul_sum]
  simp only [pow_add]

/-- Every dyadic block has valuation exactly j when p is 1 modulo 4. -/
theorem geometric_block {p : ℕ} (hp : p%4=1) (j : ℕ) :
    ∃ u : ℕ, Odd u ∧ (∑ i ∈ range (2^j), p^i) = 2^j*u := by
  induction j with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ j ih =>
    obtain ⟨u,ou,eu⟩ := ih
    have cls : p ≡ 1 [MOD 4] := hp
    have pc : p^(2^j)%4=1 := by change p^(2^j) ≡ 1 [MOD 4]; simpa using cls.pow (2^j)
    let v := (1+p^(2^j))/2
    have ev : 1+p^(2^j)=2*v := by dsimp [v]; omega
    have ov : Odd v := Nat.odd_iff.mpr (by dsimp [v]; omega)
    refine ⟨u*v,ou.mul ov,?_⟩
    rw [show 2^(j+1)=2^j+2^j by ring,geometric_shift,eu]
    nlinarith only [congrArg ((2^j*u)*·) ev]

/-- At a fixed base, increasing e by 2^k toggles the next condition
while preserving every lower one. -/
theorem exponent_difference {p : ℕ} (hp : p%4=1) (e k : ℕ) :
    ∃ u : ℕ, Odd u ∧
      (1+∑ i ∈ range ((e+2^k)+1), p^i) =
        (1+∑ i ∈ range (e+1), p^i)+2^k*u := by
  obtain ⟨u,odd,eq⟩ := geometric_block hp k
  have po : Odd p := Nat.odd_iff.mpr (by omega)
  refine ⟨p^(e+1)*u,po.pow.mul odd,?_⟩
  rw [show e+2^k+1=(e+1)+2^k by omega,geometric_shift,eq]
  ring

/-- At a fixed base 1 modulo 4, arbitrarily high divisibility occurs as the
admissible exponent varies, already with e at least six. -/
theorem unbounded_precision {p : ℕ} (hp : p%4=1) (k : ℕ) :
    ∃ e : ℕ, 6≤e ∧ e%4=2 ∧ 2^(k+2) ∣ 1+∑ i ∈ range (e+1), p^i := by
  let F (e : ℕ) := 1+∑ i ∈ range (e+1), p^i
  induction k with
  | zero =>
    refine ⟨6,by decide,by decide,?_⟩
    have cls : p ≡ 1 [MOD 4] := hp
    have all : ∀ i ∈ range 7, p^i ≡ 1^i [MOD 4] := fun i _ => cls.pow i
    have z := (Nat.ModEq.sum all).add_left 1
    exact Nat.modEq_zero_iff_dvd.mp (z.trans (by decide))
  | succ k ih =>
    obtain ⟨e,lo,em,rt⟩ := ih
    let d := 2^(k+2)
    change d ∣ F e at rt
    have deq : 2^(k+1+2)=2*d := by dsimp [d]; ring
    by_cases even : 2*d ∣ F e
    · exact ⟨e,lo,em,deq ▸ even⟩
    obtain ⟨w,hw⟩ := rt
    have pos : 0<d := by positivity
    have oddw : ¬ 2 ∣ w := by
      intro ew; apply even; rw [hw,mul_comm 2 d,Nat.mul_dvd_mul_iff_left pos]; exact ew
    obtain ⟨u,ou,hu⟩ := exponent_difference hp e (k+2)
    change F (e+d)=F e + d*u at hu
    have d4 : 4 ∣ d := pow_dvd_pow 2 (show 2≤k+2 by omega)
    refine ⟨e+d,by omega,by omega,?_⟩
    change 2^(k+1+2) ∣ F (e+d)
    rw [deq,hu,hw,←Nat.mul_add,mul_comm 2 d,Nat.mul_dvd_mul_iff_left pos]
    have := Nat.odd_iff.mp ou
    omega

/-- No bound independent of e can control the length of a constant run
at a fixed p≡1 mod 4. This uses no conjecture. -/
theorem arbitrarily_long_runs {p h : ℕ} (hp : p%4=1) (hi : p<2^(h+1)) (L : ℕ) :
    ∃ e : ℕ, 6≤e ∧ e%4=2 ∧
      let F (x : ℕ) := 1+∑ i ∈ range (e+1), x^i
      let r : ℕ → ℕ := Nat.rec 1 (fun k z => if 2^(k+2) ∣ F z then z else z+2^(k+1))
      ∀ j, h≤j → j≤h+L → r j=p := by
  obtain ⟨e,lo,em,d⟩ := unbounded_precision hp (h+L)
  refine ⟨e,lo,em,?_⟩
  intro F r j hj bound
  obtain ⟨_,sm,_,classify⟩ := tower em j
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  have dj : 2^(j+1) ∣ F p := (pow_dvd_pow 2 (show j+1≤h+L+2 by omega)).trans d
  have eq := (classify p odd).mp dj
  have small : p<2^(j+1) := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  change p%2^(j+1) = r j%2^(j+1) at eq
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt sm] at eq
  exact eq.symm

end OMA.R_oeis_a202274_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a202274_R1_H2_R2.H2 := fun _ he => OMA.R_oeis_a202274_R1_H2_R2.tower he
