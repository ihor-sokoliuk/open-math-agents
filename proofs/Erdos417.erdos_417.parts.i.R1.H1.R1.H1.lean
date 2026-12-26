import OMAReductions.R_Erdos417_erdos_417_parts_i_R1_H1_R1

-- Credit: @ihor-sokoliuk
/-!
# Two contractions suffice for compact uniform convergence

The logarithmic subgroup is dense because no positive power of two can
equal a power of three. The argument is independent of the counting function.
-/

open Set Filter OMA.R_Erdos417_erdos_417_parts_i_R1_H1_R1
open scoped Topology

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_i_R1_H1_R1.H1 := by
  have dense : Dense
      (AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    rintro ⟨r,hr⟩
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
    rw [Rat.cast_def] at hr
    have eq := (div_eq_div_iff hd.ne' h3.ne').mp hr
    have hp : 0 ≤ (r.num:ℝ) := by
      by_contra! h
      have bad := mul_neg_of_neg_of_pos h h3
      rw [eq] at bad
      exact (mul_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hd).not_ge bad.le
    have hn : 0 ≤ r.num := by exact_mod_cast hp
    have cast : (r.num.toNat:ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg hn
    have powers : (2:ℝ)^r.den = 3^r.num.toNat := by
      apply Real.log_injOn_pos
      · exact pow_pos (by norm_num : (0:ℝ) < 2) r.den
      · exact pow_pos (by norm_num : (0:ℝ) < 3) r.num.toNat
      rw [Real.log_pow, Real.log_pow, cast, eq, mul_comm]
    have hn' : (2:ℕ)^r.den = 3^r.num.toNat := by exact_mod_cast powers
    have hdiv : 2 ∣ (3:ℕ)^r.num.toNat := hn' ▸ dvd_pow_self 2 r.den_pos.ne'
    exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hdiv)
  intro V mono pos half third
  apply uniform_grid (fun x t => V (t*x) / V x) _ (all_scales dense V mono pos half third)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  refine ⟨fun _ _ h => div_le_div_of_nonneg_right
    (mono (mul_le_mul_of_nonneg_right h hx)) (pos x hx).le, ?_⟩
  exact div_nonneg (pos _ (by simp)).le (pos x hx).le
