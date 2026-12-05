import OMAReductions.R_Erdos686_erdos_686_variants_square_R2

/-! Finite searches for the second and fourth columns, and also for the third
column at cube bases. Kummer bounds rule out additional columns for prime powers.
The explicit 4t+2 family appears in the Erdős Problems discussion for #686.
Credit: @ihor-sokoliuk. -/
namespace OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R2

private theorem twice_choose (n : ℕ) : 2 * (n.choose 2 : ℤ) = (n:ℤ)*((n:ℤ)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

theorem two_column_bounds {s a b : ℕ} (hs : 2 ≤ s) (ha : 2 ≤ a) (hb : a+2 ≤ b)
    (he : b.choose 2 = s^2*a.choose 2) : 4*a ≤ s+2 ∧ 4*b ≤ s^2 := by
  have eqn : (b:ℤ)*((b:ℤ)-1) = (s:ℤ)^2*(a:ℤ)*((a:ℤ)-1) := by
    rw [← twice_choose b, he]
    push_cast
    linear_combination (s:ℤ)^2 * twice_choose a
  let u : ℤ := s*(2*(a:ℤ)-1) - (2*(b:ℤ)-1)
  let v : ℤ := s*(2*(a:ℤ)-1) + (2*(b:ℤ)-1)
  have hp : u*v = (s:ℤ)^2-1 := by
    dsimp [u,v]
    linear_combination -4*eqn
  have hs' : (2:ℤ) ≤ s := by exact_mod_cast hs
  have ha' : (2:ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (a:ℤ)+2 ≤ b := by exact_mod_cast hb
  have hv : 0 < v := by dsimp [v]; nlinarith [mul_nonneg (by omega : 0 ≤ (s:ℤ)) (by omega : 0 ≤ 2*(a:ℤ)-1)]
  have hpos : 0 < u*v := by nlinarith
  have hu : 0 < u := pos_of_mul_pos_left hpos hv.le
  have hsum : u+v ≤ (s:ℤ)^2 := by nlinarith [mul_nonneg (by omega : 0 ≤ u-1) (by omega : 0 ≤ v-1)]
  have hsml : (s:ℤ) * (4*(a:ℤ)) ≤ s*((s:ℤ)+2) := by dsimp [u,v] at hsum; nlinarith
  have hA := le_of_mul_le_mul_left hsml (by omega : (0:ℤ)<s)
  have hB : 4*(b:ℤ) ≤ (s:ℤ)^2 := by
    dsimp [u] at hu
    nlinarith
  exact ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩

/-- Both bounds are attained simultaneously by the known family s=4t+2. -/
theorem sharp_family (t : ℕ) (ht : 1 ≤ t) :
    let s := 4*t+2
    let a := t+1
    let b := (2*t+1)^2
    2 ≤ a ∧ a+2 ≤ b ∧ b.choose 2 = s^2*a.choose 2 ∧ 4*a=s+2 ∧ 4*b=s^2 := by
  dsimp only
  refine ⟨by omega,by nlinarith,?_,by omega,by ring⟩
  have he : (((2*t+1)^2).choose 2 : ℤ) = ((4*t+2:ℕ):ℤ)^2 * ((t+1).choose 2:ℤ) := by
    have ha := twice_choose (t+1)
    have hb := twice_choose ((2*t+1)^2)
    push_cast at ha hb ⊢
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination hb - (4*(t:ℤ)+2)^2 * ha
  exact_mod_cast he

/-- Every prime power in the ratio times the prime part of the lower entry
must fit into the upper row, in every column. -/
theorem prime_part_bound {p s a b k : ℕ} (hs : 0 < s) (hka : k ≤ a) (hb : 0 < b)
    (he : b.choose k = s^2 * a.choose k) :
    p^(2 * s.factorization p + (a.choose k).factorization p) ≤ b := by
  have hl := Nat.pow_factorization_choose_le (p:=p) (k:=k) hb
  rw [he,Nat.factorization_mul (pow_ne_zero 2 hs.ne') (Nat.choose_ne_zero hka),
    Nat.factorization_pow] at hl
  simpa using hl

theorem no_prime_power_two {p e a b : ℕ} (hp : p.Prime) (he : 0 < e)
    (ha : 2 ≤ a) (hb : a+2 ≤ b) : b.choose 2 ≠ (p^e)^2 * a.choose 2 := by
  intro hh
  have hs : 2 ≤ p^e := le_trans hp.two_le (Nat.le_self_pow he.ne' _)
  have h := prime_part_bound (p:=p) (by omega : 0<p^e) ha (by omega : 0<b) hh
  have hf : (p^e).factorization p = e := by simp [Nat.factorization_pow,hp.factorization]
  rw [hf] at h
  have hlow : (p^e)^2 ≤ b := by
    rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right hp.pos (by omega)) h
  have hu := (two_column_bounds hs ha hb hh).2
  omega

private theorem six_choose (n : ℕ) : 6*(n.choose 3:ℤ) =
    (n:ℤ)*((n:ℤ)-1)*((n:ℤ)-2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    linear_combination ih + 3 * twice_choose n

private theorem four_choose (n : ℕ) : 24*(n.choose 4:ℤ) =
    ((n:ℤ)^2-3*(n:ℤ)+1)^2-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    linear_combination ih + 4 * six_choose n

/-- In column four the upper row is O(s), even without any primality assumption. -/
theorem four_column_bound {s a b : ℕ} (hs : 2 ≤ s) (ha : 4 ≤ a) (hb : a+4 ≤ b)
    (he : b.choose 4 = s^2 * a.choose 4) :
    2*((b:ℤ)^2-3*(b:ℤ)+1)+2 ≤ (s:ℤ)^2 := by
  let X := (a:ℤ)^2-3*(a:ℤ)+1
  let Y := (b:ℤ)^2-3*(b:ℤ)+1
  let u := (s:ℤ)*X-Y
  let v := (s:ℤ)*X+Y
  have hs' : (2:ℤ) ≤ s := by exact_mod_cast hs
  have ha' : (4:ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (a:ℤ)+4 ≤ b := by exact_mod_cast hb
  have hx : 0 < X := by dsimp [X]; nlinarith [mul_nonneg (by omega : 0 ≤ (a:ℤ)-3) (by omega : 0 ≤ (a:ℤ))]
  have hy : 0 < Y := by dsimp [Y]; nlinarith [mul_nonneg (by omega : 0 ≤ (b:ℤ)-3) (by omega : 0 ≤ (b:ℤ))]
  have hprod : u*v = (s:ℤ)^2-1 := by
    have hh := four_choose b
    rw [he] at hh
    push_cast at hh
    dsimp [u,v,X,Y]
    linear_combination hh - (s:ℤ)^2 * four_choose a
  have hv : 0 < v := by dsimp [v]; positivity
  have hu : 0 < u := pos_of_mul_pos_left (by nlinarith : 0<u*v) hv.le
  have huv : v ≤ u*v := by nlinarith [mul_nonneg (by omega : 0≤u-1) hv.le]
  have hdiff : v-u=2*Y := by dsimp [v,u]; ring
  change 2*Y+2 ≤ (s:ℤ)^2
  omega

theorem prime_power_row {p e k a b : ℕ} (hp : p.Prime) (hka : k ≤ a) (hb : 0 < b)
    (he : b.choose k = (p^e)^2 * a.choose k) : (p^e)^2 ≤ b := by
  have h := prime_part_bound (p:=p) (pow_pos hp.pos e) hka hb he
  have hf : (p^e).factorization p = e := by simp [Nat.factorization_pow,hp.factorization]
  rw [hf] at h
  rw [← pow_mul]
  exact le_trans (Nat.pow_le_pow_right hp.pos (by omega)) h

theorem no_prime_power_four {p e a b : ℕ} (hp : p.Prime) (he : 0 < e)
    (ha : 4 ≤ a) (hb : a+4 ≤ b) : b.choose 4 ≠ (p^e)^2 * a.choose 4 := by
  intro hh
  have hs := le_trans hp.two_le (Nat.le_self_pow he.ne' _)
  have h := four_column_bound hs ha hb hh
  have hlow := prime_power_row hp ha (by omega) hh
  have hl : ((p^e:ℕ):ℤ)^2 ≤ b := by exact_mod_cast hlow
  have hb' : (8:ℤ) ≤ b := by exact_mod_cast (show 8 ≤ b by omega)
  nlinarith [mul_nonneg (by omega : 0 ≤ (b:ℤ)-4) (by omega : 0 ≤ (b:ℤ))]

/-- Integer cube scaling in column three gives the strict bound a-1<r and b<=r(r-1). -/
theorem cube_ratio_bound {a b r : ℕ} (hr : 2 ≤ r) (ha : 3 ≤ a) (hb : a+3 ≤ b)
    (he : b.choose 3 = r^3 * a.choose 3) : a ≤ r ∧ b+r ≤ r^2 := by
  let A := (a:ℤ)-1
  let B := (b:ℤ)-1
  let R := (r:ℤ)
  let C := R*A
  have hA : 2 ≤ A := by dsimp [A]; omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hR : 2 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg (by omega : 0 ≤ R-1) (by omega : 0 ≤ A-1)]
  have hEq : B^3-B = C^3-R^3*A := by
    have hh := six_choose b
    rw [he] at hh
    push_cast at hh
    dsimp [A,B,C,R]
    linear_combination -(hh-(r:ℤ)^3*six_choose a)
  have hlarge : C < R^3*A := by
    dsimp [C]
    exact mul_lt_mul_of_pos_right (by nlinarith [mul_nonneg (sq_nonneg R) (by omega : 0≤R-2),sq_nonneg (R-1)]) (by omega)
  have hlt : B < C := by
    by_contra! h
    have hfac : 0 ≤ B^2+B*C+C^2-1 := by nlinarith [mul_nonneg (by omega : 0 ≤ B) (by omega : 0 ≤ C),sq_nonneg (B-1),sq_nonneg C]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hfac]
  have hfac : C^2 ≤ C^2+C*B+B^2 := by nlinarith [mul_nonneg (by omega : 0 ≤ C) (by omega : 0 ≤ B),sq_nonneg B]
  have hprod : C^2 ≤ (C-B)*(C^2+C*B+B^2) := by
    exact hfac.trans (le_mul_of_one_le_left (by positivity) (by omega))
  have hcmp : C^2 < R^3*A := by nlinarith
  have hAR : A < R := by
    by_contra! h
    have hge := mul_le_mul_of_nonneg_right h (show 0 ≤ R^2*A by positivity)
    dsimp [C] at hcmp
    nlinarith
  have hbr : B+1+R ≤ R^2 := by
    have h := mul_le_mul_of_nonneg_left (show A ≤ R-1 by omega) (show 0 ≤ R by omega)
    dsimp [C] at hlt
    nlinarith
  dsimp [A,R] at hAR
  dsimp [B,R] at hbr
  rw [sub_add_cancel] at hbr
  exact ⟨by omega, by exact_mod_cast hbr⟩

/-- A column-four ratio is impossible whenever a square of a prime-power
divisor of s is at least s. The upper row is strictly smaller than s. -/
theorem four_prime_divisor {s p e a b : ℕ} (hs : 2 ≤ s) (hp : p.Prime)
    (hd : p^e ∣ s) (ha : 4 ≤ a) (hb : a+4 ≤ b)
    (he : b.choose 4 = s^2 * a.choose 4) : (p^e)^2 < s := by
  have hlow := prime_part_bound (p:=p) (by omega : 0<s) ha (by omega : 0<b) he
  have hval := (hp.pow_dvd_iff_le_factorization (by omega : s≠0)).mp hd
  have hh : (p^e)^2 ≤ b := by
    rw [←pow_mul]
    exact le_trans (Nat.pow_le_pow_right hp.pos (by omega)) hlow
  apply lt_of_le_of_lt hh
  by_contra! hab
  have hsq := Nat.pow_le_pow_left hab 2
  have hnat : (s:ℤ)^2 ≤ (b:ℤ)^2 := by exact_mod_cast hsq
  have h := four_column_bound hs ha hb he
  have hbp : (8:ℤ) ≤ b := by exact_mod_cast (show 8 ≤ b by omega)
  nlinarith [mul_nonneg (by omega : 0 ≤ (b:ℤ)-6) (by omega : 0 ≤ (b:ℤ))]

theorem no_prime_cube_three {p e a b : ℕ} (hp : p.Prime) (he : 0 < e)
    (ha : 3 ≤ a) (hb : a+3 ≤ b) : b.choose 3 ≠ (p^(3*e))^2 * a.choose 3 := by
  intro hh
  have hlow := prime_power_row hp ha (by omega) hh
  have hr : 2 ≤ p^(2*e) := hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have heq : (p^(3*e))^2 = (p^(2*e))^3 := by rw [←pow_mul,←pow_mul]; congr 1; omega
  rw [heq] at hh hlow
  have h := (cube_ratio_bound hr ha hb hh).2
  have : (p^(2*e))^2 ≤ (p^(2*e))^3 := Nat.pow_le_pow_right (by omega) (by decide)
  omega


private theorem upper_four {a b s : ℕ} (hs : 2 ≤ s) (ha : 4 ≤ a) (hb : a+4 ≤ b)
    (he : b.choose 4 = s^2*a.choose 4) : b < s := by
  by_contra! h
  have hsq : (s:ℤ)^2 ≤ (b:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left h 2
  have hbound := four_column_bound hs ha hb he
  have hbp : (8:ℤ) ≤ b := by exact_mod_cast (show 8 ≤ b by omega)
  nlinarith [mul_nonneg (by omega : 0 ≤ (b:ℤ)-6) (by omega : 0 ≤ (b:ℤ))]

/-- For cube bases all three low columns are finite tests; only k>=5 remains. -/
def H1 : Prop := ∀ t : ℕ, 2 ≤ t →
  let s := t^3
  ¬ (∃ a b : ℕ, 2 ≤ a ∧ a+2 ≤ b ∧ 4*a ≤ s+2 ∧ 4*b ≤ s^2 ∧ b.choose 2 = s^2*a.choose 2) → ¬ (∃ a b : ℕ, 3 ≤ a ∧ a+3 ≤ b ∧ a ≤ t^2 ∧ b+t^2 ≤ (t^2)^2 ∧ b.choose 3 = s^2*a.choose 3) → ¬ (∃ a b : ℕ, 4 ≤ a ∧ a+4 ≤ b ∧ b < s ∧ b.choose 4 = s^2*a.choose 4) →
  ∃ k a b : ℕ, 5 ≤ k ∧ k ≤ a ∧ a+k ≤ b ∧ b.choose k=s^2*a.choose k

/-- At the remaining noncube bases, after two finite tests one needs column three or a column >=5. -/
def H2 : Prop := ∀ s : ℕ, 2 ≤ s → (¬ ∃ t : ℕ, s=t^3) → (s=2 ∨ s%4 ≠ 2) →
  ¬ (∃ a b : ℕ, 2 ≤ a ∧ a+2 ≤ b ∧ 4*a ≤ s+2 ∧ 4*b ≤ s^2 ∧ b.choose 2 = s^2*a.choose 2) → ¬ (∃ a b : ℕ, 4 ≤ a ∧ a+4 ≤ b ∧ b < s ∧ b.choose 4 = s^2*a.choose 4) →
  ∃ k a b : ℕ, (k=3 ∨ 5 ≤ k) ∧ k ≤ a ∧ a+k ≤ b ∧ b.choose k=s^2*a.choose k

theorem lossless (h : OMA.R_Erdos686_erdos_686_variants_square_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro t ht
    dsimp only
    intro no2 no3 no4
    have hs : 2 ≤ t^3 := by nlinarith [Nat.le_self_pow (by decide : 3≠0) t]
    obtain ⟨k,a,b,hk,ha,hb,he⟩ := h (t^3) hs
    refine ⟨k,a,b,?_,ha,hb,he⟩
    by_contra! hsmall
    interval_cases k
    · obtain ⟨hA,hB⟩ := two_column_bounds hs ha hb he
      exact no2 ⟨a,b,ha,hb,hA,hB,he⟩
    · have hr : 2 ≤ t^2 := ht.trans (Nat.le_self_pow (by decide) t)
      have cube : b.choose 3=(t^2)^3*a.choose 3 := by simpa only [←pow_mul] using he
      obtain ⟨hA,hB⟩ := cube_ratio_bound hr ha hb cube
      exact no3 ⟨a,b,ha,hb,hA,hB,he⟩
    · exact no4 ⟨a,b,ha,hb,upper_four hs ha hb he,he⟩
  · intro s hs _ _ no2 no4
    obtain ⟨k,a,b,hk,ha,hb,he⟩ := h s hs
    refine ⟨k,a,b,?_,ha,hb,he⟩
    by_cases h2 : k=2
    · subst k
      obtain ⟨hA,hB⟩ := two_column_bounds hs ha hb he
      exact (no2 ⟨a,b,ha,hb,hA,hB,he⟩).elim
    by_cases h4 : k=4
    · subst k
      exact (no4 ⟨a,b,ha,hb,upper_four hs ha hb he,he⟩).elim
    omega

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R2.H2 := by
  intro hcube hnon s hs
  by_cases h2 : (∃ a b : ℕ, 2 ≤ a ∧ a+2 ≤ b ∧ 4*a ≤ s+2 ∧ 4*b ≤ s^2 ∧ b.choose 2 = s^2*a.choose 2)
  · obtain ⟨a,b,ha,hb,_,_,he⟩ := h2
    exact ⟨2,a,b,by decide,ha,hb,he⟩
  by_cases h4 : (∃ a b : ℕ, 4 ≤ a ∧ a+4 ≤ b ∧ b < s ∧ b.choose 4 = s^2*a.choose 4)
  · obtain ⟨a,b,ha,hb,_,he⟩ := h4
    exact ⟨4,a,b,by decide,ha,hb,he⟩
  by_cases hC : ∃ t : ℕ, s=t^3
  · obtain ⟨t,rfl⟩ := hC
    have ht : 2 ≤ t := by
      by_contra! h
      interval_cases t <;> contradiction
    let s := t^3
    by_cases h3 : (∃ a b : ℕ, 3 ≤ a ∧ a+3 ≤ b ∧ a ≤ t^2 ∧ b+t^2 ≤ (t^2)^2 ∧ b.choose 3 = s^2*a.choose 3)
    · obtain ⟨a,b,ha,hb,_,_,he⟩ := h3
      exact ⟨3,a,b,by decide,ha,hb,he⟩
    obtain ⟨k,a,b,hk,ha,hb,he⟩ := hcube t ht h2 h3 h4
    exact ⟨k,a,b,by omega,ha,hb,he⟩
  · by_cases hf : s=2 ∨ s%4 ≠ 2
    · obtain ⟨k,a,b,hk,ha,hb,he⟩ := hnon s hs hC hf h2 h4
      exact ⟨k,a,b,by omega,ha,hb,he⟩
    · let t := s/4
      have ht : 1 ≤ t := by dsimp [t]; omega
      have hs' : s=4*t+2 := by dsimp [t]; omega
      obtain ⟨ha,hb,he,_,_⟩ := sharp_family t ht
      exact ⟨2,t+1,(2*t+1)^2,by decide,ha,hb,hs' ▸ he⟩

end OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R2
