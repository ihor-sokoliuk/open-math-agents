import OMAReductions.R_mse_2749067_R1_H1_R2

/-! Wilson reflection and complementary factorial square obstructions. -/
namespace OMA.R_mse_2749067_R1_H1_R2

section
/-- Complementary factorial reflection, reused from @ihor-sokoliuk's
companion for Erdos1072.erdos_1072.parts.i.R2.H2.R2.H2. -/
theorem reflection {p : ℕ} (hp : p.Prime) {n m : ℕ} (eqp : n+m+1=p) :
    (n.factorial : ZMod p)*((-1)^m*(m.factorial : ZMod p)) = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction m generalizing n with
  | zero =>
    have en : n=p-1 := by omega
    simp [en]
  | succ m ih =>
    have prev := ih (n := n+1) (by omega)
    have sum : (n:ZMod p)+1+((m:ZMod p)+1)=0 := by
      have h := congrArg (fun z : ℕ => (z:ZMod p)) eqp
      push_cast at h
      simpa [add_assoc,add_comm,add_left_comm] using h
    have neg : (n:ZMod p)+1 = -((m:ZMod p)+1) := eq_neg_of_add_eq_zero_left sum
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,neg] at prev
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    linear_combination prev

theorem square_scale {K : Type*} [Field K] (a f : K) (hf : f ≠ 0) :
    IsSquare a ↔ IsSquare (a * f^2) := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b*f, by ring⟩
  · rintro ⟨b,h⟩
    refine ⟨b/f,?_⟩
    field_simp
    linear_combination h

/-- Multiplying m!+1 by the nonzero square (r!)² gives an integer
depending only on r, reduced modulo p. -/
theorem tail_identity {m r p : ℕ} (hp : p.Prime) (e : m+r+1=p) :
    ((m.factorial : ZMod p)+1)*(r.factorial : ZMod p)^2 =
      (r.factorial : ZMod p)*(r.factorial+(-1)^(r+1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ref := reflection hp e
  have sign : (-1:ZMod p)^r * (-1)^r = 1 := by rw [← mul_pow]; simp
  let F : ZMod p := r.factorial
  let M : ZMod p := m.factorial
  have extracted : M*F = (-1)^(r+1) := calc
    M*F = (M*((-1)^r*F))*(-1)^r := by linear_combination -(M*F)*sign
    _ = (-1)^(r+1) := by rw [show M*((-1)^r*F) = -1 from ref,pow_succ]; ring
  change (M+1)*F^2=F*(F+(-1)^(r+1))
  linear_combination F*extracted

theorem tail_iff {m r p : ℕ} (hp : p.Prime) (e : m+r+1=p) :
    IsSquare ((m.factorial : ZMod p)+1) ↔
      IsSquare ((r.factorial : ZMod p)*(r.factorial+(-1)^(r+1))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hf : (r.factorial : ZMod p) ≠ 0 := by
    intro h
    have hh := reflection hp e
    rw [h,mul_zero,mul_zero] at hh
    exact (neg_ne_zero.mpr one_ne_zero) hh.symm
  rw [← tail_identity hp e]
  exact square_scale _ _ hf

theorem transfer : H2 := fun m r hp => tail_iff (m:=m) (r:=r) hp rfl
end

section
theorem small_nonzero {p d : ℕ} (hd : 0<d) (hlt : d<p) : (d:ZMod p) ≠ 0 := by
  intro he
  exact (not_le.mpr hlt) (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff _ _).mp he))

/-- Remove an exact integer square factor from the reversed-tail test. -/
theorem offset_kernel {m r p D d : ℕ} (hp : p.Prime) (e : m+r+1=p)
    (hd : 0<d) (hlt : d<p)
    (eqD : (r.factorial : ZMod p)*(r.factorial + (-1)^(r+1))=(D : ZMod p)*(d:ZMod p)^2) :
    IsSquare ((m.factorial : ZMod p)+1) ↔ IsSquare (D : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [tail_iff hp e,eqD]
  exact (square_scale _ _ (small_nonzero hd hlt)).symm

theorem shift_five {m q : ℕ} (hp : q.Prime) (eq : q=m+5) :
    IsSquare ((m.factorial : ZMod q)+1) ↔ IsSquare (138 : ZMod q) := by
  apply offset_kernel (r:=4) (D:=138) (d:=2) hp (by omega) (by decide) (by omega)
  norm_num [Nat.factorial]

theorem shift_seven {m q : ℕ} (hm : 20 ≤ m) (hp : q.Prime) (eq : q=m+7) :
    IsSquare ((m.factorial : ZMod q)+1) ↔ IsSquare (3595 : ZMod q) := by
  apply offset_kernel (r:=6) (D:=3595) (d:=12) hp (by omega) (by decide) (by omega)
  norm_num [Nat.factorial]

theorem shift_nine {m q : ℕ} (hm : 20 ≤ m) (hp : q.Prime) (eq : q=m+9) :
    IsSquare ((m.factorial : ZMod q)+1) ↔ IsSquare (2822330 : ZMod q) := by
  apply offset_kernel (r:=8) (D:=2822330) (d:=24) hp (by omega) (by decide) (by omega)
  norm_num [Nat.factorial]

theorem solution_square {m x : ℕ} (he : m.factorial=100*x^2+20*x) (p : ℕ) :
    IsSquare ((m.factorial : ZMod p)+1) := by
  refine ⟨10*(x:ZMod p)+1,?_⟩
  have hh := congrArg (fun k : ℕ => (k : ZMod p)) he
  push_cast at hh
  rw [hh]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem certificate_569 : (3595:ZMod 569) ≠ 0 ∧ (3595:ZMod 569)^(569/2:ℕ) ≠ 1 := by decide

/-- The known Wilson prime 563 gives index 562, ruled out at offset 7 by 569. -/
theorem exclude_562 (x : ℕ) : (562).factorial ≠ 100*x^2+20*x := by
  intro he
  have prime : Nat.Prime 569 := by norm_num
  let _ : Fact (Nat.Prime 569) := ⟨prime⟩
  have hs := (shift_seven (m:=562) (by decide) prime rfl).mp (solution_square he 569)
  have hn : (3595 : ZMod 569) ≠ 0 := certificate_569.1
  have contra := (ZMod.euler_criterion 569 hn).mp hs
  exact certificate_569.2 contra

/-- A simultaneous offset sieve is equivalent to the assigned residual;
its reverse implication uses only the original theorem's hypotheses. -/
theorem residual_iff : H1 ↔ OMA.R_mse_2749067_R1.H1 := by
  refine ⟨fun h => main h transfer,?_⟩
  intro h m x hm hp hw h8 _
  exact h m x hm hp hw h8
end

section
/-- A fixed arithmetic progression of witness primes at offset five.
No assumptions about the distribution of primes in pairs are used. -/
theorem nonsquare_138 {q : ℕ} (hq : q.Prime) (hr : q%552=185) :
    ¬ IsSquare (138 : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h4 : q%4=1 := by omega
  have h8 : q%8=1 := by omega
  have h3 : q%3=2 := by omega
  have h23 : q%23=1 := by omega
  have hpos : 46<q := by omega
  have ht : IsSquare (2 : ZMod q) :=
    (ZMod.exists_sq_eq_two_iff (by omega : q≠2)).mpr (Or.inl h8)
  have h23' : IsSquare (23 : ZMod q) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q:=23) h4 (by decide)).mpr
    rw [← ZMod.natCast_mod q 23,h23]
    exact ⟨1,by norm_num⟩
  have hn : ¬ IsSquare (3 : ZMod q) := by
    intro h
    have hbad := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q:=3) h4 (by decide)).mp h
    rw [← ZMod.natCast_mod q 3,h3] at hbad
    have contra := (ZMod.euler_criterion 3 (by decide : (2:ZMod 3)≠0)).mp hbad
    exact (by decide : ¬ (2:ZMod 3)^(3/2:ℕ)=1) contra
  have hs : IsSquare (46:ZMod q) := by
    rw [show (46:ZMod q)=2*23 by norm_num]
    exact ht.mul h23'
  obtain ⟨u,hu⟩ := hs
  have hu0 : u≠0 := by
    intro hz
    rw [hz,mul_zero] at hu
    exact (small_nonzero (d:=46) (by decide) hpos) (by exact_mod_cast hu)
  have h138 : (138:ZMod q)=3*u^2 := calc
    (138:ZMod q) = 3*46 := by norm_num
    _ = 3*u^2 := by rw [hu,pow_two]
  intro h
  rw [h138] at h
  exact hn ((square_scale 3 u hu0).mpr h)

theorem progression_exclusion {m q : ℕ} (hq : q.Prime) (e : q=m+5) (hr : q%552=185)
    (x : ℕ) : m.factorial ≠ 100*x^2+20*x := by
  intro he
  exact nonsquare_138 hq hr ((shift_five hq e).mp (solution_square he q))
end

section
/-- Both odd prime factors of 138 are 3 mod 4, so their reciprocity
signs cancel. The remaining character uses only residues modulo 8,3,23. -/
theorem symbol_138 {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) :
    let _ : Fact q.Prime := ⟨hp⟩
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
    legendreSym q 138 = ZMod.χ₈ q * legendreSym 3 q * legendreSym 23 q := by
  let _ : Fact q.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  change legendreSym q 138 = ZMod.χ₈ q * legendreSym 3 q * legendreSym 23 q
  have h3 := legendreSym.quadratic_reciprocity' (p:=3) (q:=q) (by decide) h2
  have h23 := legendreSym.quadratic_reciprocity' (p:=23) (q:=q) (by decide) h2
  norm_num [pow_mul] at h3 h23
  have hs : (-1 : ℤ)^(q/2)*(-1)^(q/2)=1 := by rw [← mul_pow]; simp
  rw [show (138:ℤ)=2*3*23 by norm_num,legendreSym.mul,legendreSym.mul,
    legendreSym.at_two h2,h3,h23]
  linear_combination (ZMod.χ₈ q * legendreSym 3 q * legendreSym 23 q) * hs
end

end OMA.R_mse_2749067_R1_H1_R2

theorem OMA.solution : OMA.R_mse_2749067_R1_H1_R2.H2 := OMA.R_mse_2749067_R1_H1_R2.transfer
