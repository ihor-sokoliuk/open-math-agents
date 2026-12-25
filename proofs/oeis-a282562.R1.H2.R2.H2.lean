import OMAReductions.R_oeis_a282562_R1_H2_R2

/-! Primitive rays on the A282562 conic and the exact square-multiple covering condition. -/
namespace OMA.R_oeis_a282562_R1_H2_R2

section
def A (m k : ℕ) := 2*k*(333*k-m)
def B (m k : ℕ) := m^2-9*k^2
def G (m k : ℕ) := (A m k).gcd (B m k)
def Z (m k : ℕ) := A m k/G m k
def W (m k : ℕ) := B m k/G m k
def S (m k : ℕ) := B m k+2*m*(333*k-m)
def Q (z w : ℕ) := 9*z^2+666*z*w+w^2

theorem b_le {m k : ℕ} (lo : 3*k ≤ m) : 9*k^2 ≤ m^2 := by
  nlinarith only [Nat.mul_self_le_mul_self lo]

theorem b_add {m k : ℕ} (lo : 3*k ≤ m) : B m k+9*k^2=m^2 :=
  Nat.sub_add_cancel (b_le lo)

theorem k_coprime_b {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) : k.Coprime (B m k) := by
  apply (Nat.coprime_add_iff_left (a:=k) (b:=B m k) (c:=9*k^2) ⟨9*k,by ring⟩).mp
  rw [b_add lo]
  exact hc.symm.pow_right 2

theorem divides_twice_difference {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) :
    G m k ∣ 2*(333*k-m) := by
  have cop := ((k_coprime_b hc lo).coprime_dvd_right (Nat.gcd_dvd_right (A m k) (B m k))).symm
  apply cop.dvd_of_dvd_mul_right
  simpa [A,mul_assoc,mul_left_comm,mul_comm,G] using Nat.gcd_dvd_left (A m k) (B m k)

/-- The common divisor of the two unnormalized coordinates divides a
single constant for every reduced slope, including the endpoints. -/
theorem divisor_bound {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) (hi : m≤333*k) :
    G m k ∣ 221760 := by
  have cop := ((k_coprime_b hc lo).coprime_dvd_right (Nat.gcd_dvd_right (A m k) (B m k))).symm
  apply (cop.pow_right 2).dvd_of_dvd_mul_right
  have hb : G m k∣B m k := Nat.gcd_dvd_right _ _
  
  have id : 221760*k^2 = 2*(333*k-m)*(333*k+m)+2*B m k := by
    zify [hi,b_le lo,B]
    ring
  rw [id]
  exact dvd_add (dvd_mul_of_dvd_left (divides_twice_difference hc lo) _) (dvd_mul_of_dvd_right hb _)

theorem g_pos {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) (hi : m≤333*k) :
    0 < G m k := Nat.pos_of_dvd_of_pos (divisor_bound hc lo hi) (by decide)

theorem rec_z (m k : ℕ) : Z m k*G m k=A m k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
theorem rec_w (m k : ℕ) : W m k*G m k=B m k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

theorem primitive {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) (hi : m≤333*k) :
    (Z m k).Coprime (W m k) := Nat.coprime_div_gcd_div_gcd (g_pos hc lo hi)

theorem root_integral {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) : G m k ∣ S m k := by
  apply dvd_add (Nat.gcd_dvd_right _ _)
  have d := dvd_mul_of_dvd_left (divides_twice_difference hc lo) m
  simpa [G,mul_assoc,mul_left_comm,mul_comm] using d

theorem root_raw {m k : ℕ} (lo : 3*k ≤ m) (hi : m≤333*k) :
    Q (A m k) (B m k)=(S m k)^2 := by
  unfold Q A S B
  zify [hi,b_le lo]
  ring

theorem scale (t z w : ℕ) : Q (t*z) (t*w)=t^2*Q z w := by unfold Q;ring

theorem root_normalized {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) (hi : m≤333*k) :
    Q (Z m k) (W m k)=(S m k/G m k)^2 := by
  have eq := root_raw lo hi
  rw [←rec_z,←rec_w,mul_comm (Z m k),mul_comm (W m k),scale] at eq
  have rs := Nat.div_mul_cancel (root_integral hc lo)
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (g_pos hc lo hi) 2)
  rw [eq]
  rw [← mul_pow, mul_comm (G m k),rs]

theorem ray_square {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) (hi : m≤333*k) (t : ℕ) :
    IsSquare (Q (t*Z m k) (t*W m k)) := by
  refine ⟨t*(S m k/G m k),?_⟩
  rw [scale,root_normalized hc lo hi];ring
end

section
theorem even_sum {m k : ℕ} (lo : 3*k ≤ m) (even : 2∣G m k) : 2∣333*k+m := by
  have ev : 2∣B m k := even.trans (Nat.gcd_dvd_right _ _)
  have eq := congrArg (fun j : ℕ => (j : ZMod 2)) (b_add lo)
  push_cast at eq
  have tiny : ∀ a b c : ZMod 2, c+9*b^2=a^2 → c=0 → 333*b+a=0 := by decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact tiny _ _ _ eq ((ZMod.natCast_eq_zero_iff _ _).mpr ev)

/-- This divisor bound is best possible: at slope 333/1 the common divisor
equals 333²−9. -/
theorem sharp_bound {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) (hi : m≤333*k) :
    G m k ∣ 110880 := by
  have cop := ((k_coprime_b hc lo).coprime_dvd_right (Nat.gcd_dvd_right (A m k) (B m k))).symm
  apply (cop.pow_right 2).dvd_of_dvd_mul_right
  have split : G m k∣(333*k-m)*(333*k+m) := by
    by_cases even : 2∣G m k
    · obtain ⟨j,hj⟩ := even_sum lo even
      rw [hj,show (333*k-m)*(2*j)=(2*(333*k-m))*j by ring]
      exact dvd_mul_of_dvd_left (divides_twice_difference hc lo) _
    · have odd := (Nat.prime_two.coprime_iff_not_dvd.mpr even).symm
      exact dvd_mul_of_dvd_left (odd.dvd_of_dvd_mul_left (divides_twice_difference hc lo)) _
  have id : 110880*k^2=(333*k-m)*(333*k+m)+B m k := by
    zify [hi,b_le lo,B]
    ring
  rw [id]
  exact dvd_add split (Nat.gcd_dvd_right _ _)

theorem attained : G 333 1=110880 := by decide
end

section
theorem slope_bounds {z w s : ℕ} (hz : 0 < z) (hs : s^2=Q z w) :
    w+3*z ≤ s ∧ s < w+333*z := by
  unfold Q at hs
  constructor
  · apply Nat.mul_self_le_mul_self_iff.mp
    nlinarith only [hs,Nat.zero_le (z*w)]
  · apply Nat.mul_self_lt_mul_self_iff.mp
    nlinarith only [hs,mul_pos hz hz]

theorem proportional {z w u v : ℕ} (positive : 0 < u) (cop : u.Coprime v)
    (cross : z*v=w*u) : ∃ t : ℕ, z=t*u ∧ w=t*v := by
  have dv := cop.dvd_of_dvd_mul_right (show u∣z*v by rw [cross];exact dvd_mul_left _ _)
  obtain ⟨t,ht⟩ := dv
  refine ⟨t,by simpa [mul_comm] using ht,?_⟩
  apply Nat.eq_of_mul_eq_mul_right positive
  rw [←cross,ht];ring

/-- Positive z determines the reduced slope; the remaining multiple is integral
by the coprimality of the normalized direction. -/
theorem recover {z w s : ℕ} (hz : 0 < z) (hs : s^2=Q z w) :
    ∃ m k t : ℕ, 0 < k ∧ m.Coprime k ∧ 3*k ≤ m ∧ m < 333*k ∧
      z=t*Z m k ∧ w=t*W m k := by
  have ⟨sl,su⟩ := slope_bounds hz hs
  let r := s-w
  let h := r.gcd z
  have hpos : 0 < h := (Nat.gcd_ne_zero_right hz.ne').bot_lt
  let m := r/h
  let k := z/h
  have hc : m.Coprime k := Nat.coprime_div_gcd_div_gcd hpos
  have mr : m*h=r := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have kz : k*h=z := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hk : 0 < k := by
    by_contra! hn
    have kk : k=0 := Nat.eq_zero_of_le_zero hn
    rw [kk,zero_mul] at kz
    omega
  have sr : w+m*h=s := by rw [mr];dsimp [r];omega
  have lo : 3*k ≤ m := by
    apply (Nat.mul_le_mul_right_iff hpos).mp
    rw [mul_assoc,kz,mr]
    dsimp [r];omega
  have hi : m < 333*k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=h)
    rw [mul_assoc,kz,mr]
    dsimp [r];omega
  have circle : (w+m*h)^2=9*(k*h)^2+666*(k*h)*w+w^2 := by rw [kz,sr];exact hs
  have line : h*B m k=2*w*(333*k-m) := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    zify [B,b_le lo,hi.le] at circle ⊢
    linear_combination circle
  have cross : z*B m k=w*A m k := by
    rw [←kz,mul_assoc,line];unfold A;ring
  have core : z*W m k=w*Z m k := by
    apply Nat.eq_of_mul_eq_mul_right (g_pos hc lo hi.le)
    rw [mul_assoc,mul_assoc,rec_w,rec_z]
    exact cross
  have apositive : 0 < A m k := by
    unfold A
    exact mul_pos (mul_pos (by decide) hk) (Nat.sub_pos_of_lt hi)
  have upos : 0 < Z m k := Nat.div_pos
    (Nat.le_of_dvd apositive (Nat.gcd_dvd_left _ _)) (g_pos hc lo hi.le)
  obtain ⟨t,zt,wt⟩ := proportional upos (primitive hc lo hi.le) core
  exact ⟨m,k,t,hk,hc,lo,hi,zt,wt⟩
end

section
theorem left_axis : Z 3 1=1 ∧ W 3 1=0 ∧ S 3 1/G 3 1=3 := by decide
theorem right_axis : Z 333 1=0 ∧ W 333 1=1 ∧ S 333 1/G 333 1=1 := by decide

theorem classify : H2 := by
  intro z w
  constructor
  · rintro ⟨s,hs⟩
    by_cases hzero : z=0
    · subst z
      refine ⟨333,1,w,by decide,by decide,by decide,by decide,by decide,?_,?_⟩
      · change 0=w*Z 333 1
        rw [right_axis.1,mul_zero]
      · change w=w*W 333 1
        rw [right_axis.2.1,mul_one]
    obtain ⟨m,k,t,hk,hc,lo,hi,zt,wt⟩ := recover (Nat.pos_of_ne_zero hzero)
      (show s^2=Q z w by simpa only [Q,sq] using hs.symm)
    exact ⟨m,k,t,hk,hc,lo,hi.le,sharp_bound hc lo hi.le,zt,wt⟩
  · rintro ⟨m,k,t,hk,hc,lo,hi,_,zt,wt⟩
    change z=t*Z m k at zt
    change w=t*W m k at wt
    rw [zt,wt]
    exact ray_square hc lo hi t

theorem converse : OMA.R_oeis_a282562_R1.H2 → H1 := by
  intro rep n hn
  obtain ⟨x,y,z,w,eq,hxy,conic⟩ := rep n hn
  obtain ⟨m,k,t,hk,hc,lo,hi,bound,zt,wt⟩ := (classify z w).mp conic
  refine ⟨x,y,m,k,t,hxy,hk,hc,lo,hi,bound,?_⟩
  change z=t*Z m k at zt
  change w=t*W m k at wt
  change n=x^2+y^2+t^2*((Z m k)^2+(W m k)^2)
  rw [eq,zt,wt];ring

theorem cover_iff : H1 ↔ OMA.R_oeis_a282562_R1.H2 := ⟨fun h => main h classify,converse⟩
end

section
theorem root_slope {m k : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) (hi : m≤333*k) :
    k*(S m k/G m k)=k*W m k+m*Z m k := by
  apply Nat.eq_of_mul_eq_mul_right (g_pos hc lo hi)
  rw [Nat.add_mul,mul_assoc,mul_assoc,mul_assoc,Nat.div_mul_cancel (root_integral hc lo),
    rec_w,rec_z]
  unfold S A
  ring

theorem point_slope {m k t z w s : ℕ} (hc : m.Coprime k) (lo : 3*k ≤ m) (hi : m≤333*k)
    (zt : z=t*Z m k) (wt : w=t*W m k) (hs : s^2=Q z w) :
    k*s=k*w+m*z := by
  rw [zt,wt,scale,root_normalized hc lo hi,←mul_pow] at hs
  have sr : s=t*(S m k/G m k) := (Nat.pow_left_inj (by decide : 2≠0)).mp hs
  rw [sr,wt,zt]
  linear_combination t*(root_slope hc lo hi)

theorem reduced_ratio {m k M K : ℕ} (hk : 0 < k) (h1 : m.Coprime k)
    (h2 : M.Coprime K) (eq : m*K=M*k) : m=M ∧ k=K := by
  have dk : k∣K := h1.symm.dvd_of_dvd_mul_left (by rw [eq];exact dvd_mul_left _ _)
  have dK : K∣k := h2.symm.dvd_of_dvd_mul_left (by rw [←eq];exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm dk dK
  exact ⟨Nat.eq_of_mul_eq_mul_right hk eq,rfl⟩

theorem unique_slope {m k M K z w s : ℕ} (hz : 0 < z) (hk : 0 < k)
    (h1 : m.Coprime k) (h2 : M.Coprime K) (r1 : k*s=k*w+m*z)
    (r2 : K*s=K*w+M*z) : m=M ∧ k=K := by
  apply reduced_ratio hk h1 h2
  apply Nat.eq_of_mul_eq_mul_right hz
  zify at r1 r2 ⊢
  linear_combination (k:ℤ)*r2-(K:ℤ)*r1
end

end OMA.R_oeis_a282562_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a282562_R1_H2_R2.H2 := OMA.R_oeis_a282562_R1_H2_R2.classify
