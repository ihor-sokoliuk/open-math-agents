import OMAReductions.R_Erdos368_erdos_368_lower_bound_R1

-- Credit: @ihor-sokoliuk
/-!
Squarefree Pell coordinates for consecutive integers.

Use the fundamental solution for the discriminant 4d, so all x-coordinates
are odd. A proper divisor of the exponent supplies a descent unless every
corresponding quotient fails to contribute a sufficiently large prime.
-/

namespace OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R2

open Erdos368 Pell Pell.Solution₁ Filter

theorem pell_coordinates (n : ℕ) (hn : 1 ≤ n) :
    ∃ (d : ℕ) (a : Solution₁ (4*(d:ℤ))) (k : ℕ),
      1 < d ∧ Squarefree d ∧ IsFundamental a ∧ 0 < k ∧
      (a^k).x = 2*(n:ℤ)+1 ∧ n*(n+1) = d*(a^k).y.natAbs^2 ∧
      F n = (d*(a^k).y.natAbs).maxPrimeFac := by
  obtain ⟨d,y,hd,hy,he,hs⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < n*(n+1) by exact Nat.mul_pos hn (Nat.succ_pos n))
  have eq : (2*(n:ℤ)+1)^2 - 4*d*(y:ℤ)^2 = 1 := by
    have e : (y:ℤ)^2 * d = (n:ℤ)*(n+1) := by exact_mod_cast he
    linarith
  let b := Solution₁.mk (2*(n:ℤ)+1) y eq
  have hb : 1 < b.x := by dsimp [b]; omega
  have hyb : 0 < b.y := by dsimp [b]; omega
  have hns := d_nonsquare_of_one_lt_x hb
  have hd' : 1 < d := by
    by_contra! h
    apply hns
    exact ⟨2,by omega⟩
  obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare (d_pos_of_one_lt_x hb) hns
  obtain ⟨k,hk⟩ := ha.eq_pow_of_nonneg (by omega : 0 < b.x) hyb.le
  have hk' : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hk
    rw [hk,y_one] at hyb
    omega
  refine ⟨d,a,k,hd',hs,ha,hk',?_,?_,?_⟩
  · rw [← hk]
    rfl
  · rw [← hk]
    simpa [b,mul_comm] using he.symm
  · rw [← hk,F,← he]
    simp only [b,y_mk,Int.natAbs_natCast]
    rw [Nat.maxPrimeFac_mul (pow_ne_zero _ hy.ne') hd.ne',
      Nat.maxPrimeFac_mul hd.ne' hy.ne',Nat.maxPrimeFac_pow (by decide : 2≠0),max_comm]

theorem x_power_bound {D : ℤ} (a : Solution₁ D) (ha : IsFundamental a) (k : ℕ) :
    (a^k).x ≤ (2*a.x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos := x_mul_pos (x_pow_pos ha.x_pos k)
      (show 0 < a⁻¹.x by rw [x_inv]; exact ha.x_pos)
    rw [x_mul,x_inv,y_inv] at pos
    rw [pow_succ,x_mul,pow_succ]
    have h := mul_le_mul_of_nonneg_right ih ha.x_pos.le
    linarith

theorem logarithmic_height {D : ℤ} (a : Solution₁ D) (ha : IsFundamental a)
    (n k : ℕ) (hn : 1 ≤ n) (he : (a^k).x = 2*(n:ℤ)+1) :
    Real.log (n:ℝ) ≤ (k:ℝ) * Real.log (2*(a.x:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : (n:ℝ) ≤ (2*(a.x:ℝ))^k := by
    exact_mod_cast (show (n:ℤ) ≤ (2*a.x)^k by linarith [x_power_bound a ha k])
  simpa only [Real.log_pow] using Real.log_le_log hn' h

theorem pell_quotient (d : ℕ) (a : Solution₁ (4*(d:ℤ))) (r : ℕ) :
    (a^r).x ≡ a.x^r [ZMOD (d:ℤ)*a.y] ∧
    ∃ q : ℤ, (a^r).y = a.y*q ∧ q*a.x ≡ (r:ℤ)*a.x^r [ZMOD (d:ℤ)*a.y] := by
  induction r with
  | zero =>
    refine ⟨by simp,0,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨hx,q,hq,hm⟩ := ih
    rw [pow_succ,x_mul,y_mul,pow_succ]
    constructor
    · refine Int.ModEq.trans ?_ (hx.mul_right a.x)
      rw [Int.modEq_iff_dvd]
      exact ⟨-4*(a^r).y,by ring⟩
    · refine ⟨(a^r).x + q*a.x,by rw [hq]; ring,?_⟩
      rw [add_mul]
      refine ((hx.mul_right a.x).add (hm.mul_right a.x)).trans ?_
      push_cast
      apply Int.modEq_iff_dvd.mpr
      exact ⟨0,by ring⟩

theorem quotient_gcd (d : ℕ) (a : Solution₁ (4*(d:ℤ))) (r : ℕ) (hy : 0 < a.y) :
    a.y.natAbs ∣ (a^r).y.natAbs ∧
    Nat.gcd (d*a.y.natAbs) ((a^r).y.natAbs/a.y.natAbs) ∣ r := by
  obtain ⟨_,q,hq,hm⟩ := pell_quotient d a r
  have hy' : 0 < a.y.natAbs := Int.natAbs_pos.mpr hy.ne'
  rw [hq,Int.natAbs_mul,Nat.mul_div_cancel_left _ hy']
  refine ⟨dvd_mul_right _ _,?_⟩
  let g := Nat.gcd (d*a.y.natAbs) q.natAbs
  have hgd : (g:ℤ) ∣ (d:ℤ)*a.y := Int.natCast_dvd.mpr (by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.gcd_dvd_left _ _)
  have hgq : (g:ℤ) ∣ q := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hxx : a.x^2 ≡ 1 [ZMOD (g:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact hgd.trans ⟨-4*a.y,by linarith [a.prop]⟩
  have he : (r:ℤ)*a.x^r ≡ 0 [ZMOD (g:ℤ)] :=
    (hm.of_dvd hgd).symm.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hgq _))
  have hf := he.mul_right (a.x^r)
  rw [zero_mul,mul_assoc,←sq,←pow_mul,mul_comm r, pow_mul] at hf
  have h := (((hxx.pow r).mul_left (r:ℤ)).symm.trans hf)
  rw [one_pow,mul_one,Int.modEq_zero_iff_dvd] at h
  exact Int.natCast_dvd_natCast.mp h

private theorem y_pos {D : ℤ} (a : Solution₁ D) (ha : IsFundamental a) {j : ℕ}
    (hj : 0 < j) : 0 < (a^j).y := by
  cases j with
  | zero => omega
  | succ j => exact y_pow_succ_pos ha.x_pos ha.2.1 j

theorem power_factorization (d : ℕ) (hd : 1 < d) (a : Solution₁ (4*(d:ℤ)))
    (ha : IsFundamental a) (j r : ℕ) (hj : 0 < j) (hr : 0 < r) :
    let Y := (a^j).y.natAbs
    let Z := (a^(j*r)).y.natAbs
    Y ∣ Z ∧ Nat.gcd (d*Y) (Z/Y) ∣ r ∧
    (d*Z).maxPrimeFac = max (d*Y).maxPrimeFac (Z/Y).maxPrimeFac := by
  dsimp only
  have h := quotient_gcd d (a^j) r (y_pos a ha hj)
  rw [← pow_mul] at h
  refine ⟨h.1,h.2,?_⟩
  have hY := Int.natAbs_pos.mpr (y_pos a ha hj).ne'
  have hZ := Int.natAbs_pos.mpr (y_pos a ha (Nat.mul_pos hj hr)).ne'
  have hQ : (a^(j*r)).y.natAbs/(a^j).y.natAbs ≠ 0 := by
    intro e
    have hz := Nat.mul_div_cancel' h.1
    rw [e,mul_zero] at hz
    omega
  rw [← Nat.maxPrimeFac_mul (by positivity) hQ,mul_assoc,Nat.mul_div_cancel' h.1]

theorem inherited (d : ℕ) (hd : 1 < d) (a : Solution₁ (4*(d:ℤ))) (ha : IsFundamental a)
    (k : ℕ) (hk : 0 < k) :
    (d*a.y.natAbs).maxPrimeFac ≤ (d*(a^k).y.natAbs).maxPrimeFac := by
  have e := (power_factorization d hd a ha 1 k one_pos hk).2.2
  rw [one_mul,pow_one] at e
  exact e.symm ▸ le_max_left _ _

private theorem transfer (c : ℝ) (hc1 : c ≤ 1)
    (d : ℕ) (hd : 1 < d) (a : Solution₁ (4*(d:ℤ))) (ha : IsFundamental a)
    (base : c * Real.log (2*(a.x:ℝ)) ^ 2 ≤ ((d*a.y.natAbs).maxPrimeFac : ℝ))
    (record : ∀ k : ℕ, 1 < k →
      let w := (k:ℝ) * Real.log (2*(a.x:ℝ))
      ((d*a.y.natAbs).maxPrimeFac : ℝ) < w^2 →
      (∀ j r : ℕ, 0 < j → 1 < r → j*r=k →
        ((a^k).y.natAbs / (a^j).y.natAbs).maxPrimeFac < r^2*(d*(a^j).y.natAbs).maxPrimeFac) →
      c * w^2 ≤ ((d*(a^k).y.natAbs).maxPrimeFac : ℝ)) (k : ℕ) (hk : 0 < k) :
    c * ((k:ℝ) * Real.log (2*(a.x:ℝ)))^2 ≤ ((d*(a^k).y.natAbs).maxPrimeFac : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases he : k = 1
    · simpa [he] using base
    by_cases small : ((d*a.y.natAbs).maxPrimeFac : ℝ) <
        ((k:ℝ) * Real.log (2*(a.x:ℝ)))^2
    · by_cases hrec : ∀ j r : ℕ, 0 < j → 1 < r → j*r=k →
          ((a^k).y.natAbs / (a^j).y.natAbs).maxPrimeFac < r^2*(d*(a^j).y.natAbs).maxPrimeFac
      · exact record k (by omega) small hrec
      push Not at hrec
      obtain ⟨j,r,hj,hr,rfl,hq⟩ := hrec
      have hlo := ih j (lt_mul_of_one_lt_right hj hr) hj
      have hfac := (power_factorization d hd a ha j r hj (by omega)).2.2
      have hg : r^2*(d*(a^j).y.natAbs).maxPrimeFac ≤ (d*(a^(j*r)).y.natAbs).maxPrimeFac :=
        hq.trans ((le_max_right _ _).trans hfac.ge)
      calc
        _ = (r:ℝ)^2 * (c * ((j:ℝ) * Real.log (2*(a.x:ℝ)))^2) := by push_cast; ring
        _ ≤ (r:ℝ)^2 * ((d*(a^j).y.natAbs).maxPrimeFac:ℝ) :=
          mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
        _ ≤ _ := by exact_mod_cast hg
    · exact (mul_le_of_le_one_left (sq_nonneg _) hc1).trans
        ((le_of_not_gt small).trans (by exact_mod_cast inherited d hd a ha k hk))

/-- Failure of the quotient threshold is exactly a strict drop relative
to each proper divisor after normalization by the square of the index. -/
theorem record_iff (d : ℕ) (hd : 1 < d) (a : Solution₁ (4*(d:ℤ))) (ha : IsFundamental a)
    (j r : ℕ) (hj : 0 < j) (hr : 1 < r) :
    ((a^(j*r)).y.natAbs / (a^j).y.natAbs).maxPrimeFac < r^2*(d*(a^j).y.natAbs).maxPrimeFac ↔
      (d*(a^(j*r)).y.natAbs).maxPrimeFac < r^2*(d*(a^j).y.natAbs).maxPrimeFac := by
  have hY := Int.natAbs_pos.mpr (y_pos a ha hj).ne'
  have hm : 1 < d*(a^j).y.natAbs := hd.trans_le (Nat.le_mul_of_pos_right _ hY)
  have hp := (Nat.prime_maxPrimeFac_of_one_lt _ hm).pos
  have hlt := lt_mul_of_one_lt_left hp (one_lt_pow₀ hr (by decide : 2 ≠ 0))
  rw [(power_factorization d hd a ha j r hj (by omega)).2.2,max_lt_iff]
  exact ⟨fun h => ⟨hlt,h⟩,fun h => h.2⟩

/-- The fundamental-solution case, with only one unit per squarefree parameter. -/
def H1 : Prop := ∃ A : ℝ, 0 < A ∧ ∀ d : ℕ, 1 < d → Squarefree d →
    ∀ a : Solution₁ (4*(d:ℤ)), IsFundamental a →
    A * Real.log (2*(a.x:ℝ)) ^ 2 ≤ ((d*a.y.natAbs).maxPrimeFac : ℝ)

/-- Only indices where the inherited prime is too small and every quotient
misses the square of its index multiplier times the preceding prime. -/
def H2 : Prop := ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, 1 < d → Squarefree d →
    ∀ a : Solution₁ (4*(d:ℤ)), IsFundamental a → ∀ k : ℕ, 1 < k →
    let w := (k:ℝ) * Real.log (2*(a.x:ℝ))
    ((d*a.y.natAbs).maxPrimeFac : ℝ) < w^2 →
    (∀ j r : ℕ, 0 < j → 1 < r → j*r=k →
      ((a^k).y.natAbs / (a^j).y.natAbs).maxPrimeFac < r^2*(d*(a^j).y.natAbs).maxPrimeFac) →
    B * w^2 ≤ ((d*(a^k).y.natAbs).maxPrimeFac : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos368_erdos_368_lower_bound_R1.H1 := by
  rintro ⟨A,hA,base⟩ ⟨B,hB,recbound⟩
  let c := min 1 (min A B)
  have hc : 0 < c := lt_min zero_lt_one (lt_min hA hB)
  have hcA : c ≤ A := (min_le_right _ _).trans (min_le_left _ _)
  have hcB : c ≤ B := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,Eventually.of_forall fun n hn => ?_⟩
  obtain ⟨d,a,k,hd,hs,ha,hk,hx,_,hF⟩ := pell_coordinates n hn
  rw [hF]
  have hlog := logarithmic_height a ha n k hn hx
  have hnn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog 2) hc.le)
  apply transfer c (min_le_left _ _) d hd a ha _ _ k hk
  · exact (mul_le_mul_of_nonneg_right hcA (sq_nonneg _)).trans (base d hd hs a ha)
  · intro i hi w hsmall hrec
    exact (mul_le_mul_of_nonneg_right hcB (sq_nonneg w)).trans
      (recbound d hd hs a ha i hi hsmall hrec)

end OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R2
