import OMAReductions.R_oeis_a248008_R1_H3_R1

/-!
Arithmetic for the largest prime power in A248008.
Credit: @ihor-sokoliuk
The linear specialization generalizes the divisor observation in team note 2321881 by @MBimrose.
-/

namespace SigmaSearch

open ArithmeticFunction

lemma expand_sigma {a h n p : ℕ} (b e : ℕ) (hn : n = h * p ^ b) (hp : p.Prime)
    (ha : ¬ p ∣ a) (hh : ¬ p ∣ h) :
    sigma 1 (a * p ^ (e+1) * n) =
      sigma 1 (a*h) * ((p ^ (e+1+b+1) - 1) / (p-1)) := by
  have hc : Nat.Coprime (a*h) (p ^ (e+1+b)) :=
    (hp.coprime_iff_not_dvd.mpr (fun d => (hp.dvd_mul.mp d).elim ha hh)).symm.pow_right _
  rw [show a * p ^ (e+1) * n = (a*h) * p ^ (e+1+b) by rw [hn, pow_add p (e+1) b]; ring,
    isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp,
    ← geom_sum_mul_of_one_le hp.one_le, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

lemma linear_sum {p : ℕ} (hp : p.Prime) :
    (p ^ (0+1+0+1) - 1) / (p-1) = p+1 := by
  rw [← geom_sum_mul_of_one_le hp.one_le, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]
  simp [Finset.sum_range_succ, add_comm]

lemma divisor_step {p a n C e b : ℕ} (hp : p.Prime)
    (hw : a * p ^ (e+1) + n ∣ C * ((p ^ (e+1+b+1) - 1) / (p-1))) :
    a * p ^ (e+1) + n ∣ C * (n * p ^ (b+1) + a) := by
  let D := a * p ^ (e+1) + n
  have hd : D ∣ a * (C * (p ^ (e+1+b+1) - 1)) := by
    apply dvd_mul_of_dvd_right _ a
    refine hw.trans (Nat.mul_dvd_mul_left C ?_)
    exact Nat.div_dvd_of_dvd (by
      rw [← geom_sum_mul_of_one_le hp.one_le]
      exact dvd_mul_left _ _)
  have ident : C * (n * p ^ (b+1) + a) + a * (C * (p ^ (e+1+b+1) - 1)) =
      C * p ^ (b+1) * D := by
    have hpos : 1 ≤ p ^ (e+1+b+1) := Nat.one_le_pow _ _ hp.pos
    calc
      _ = C * n * p ^ (b+1) + a * C * ((p ^ (e+1+b+1) - 1) + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hpos, add_assoc (e+1) b, pow_add p (e+1) (b+1)]; unfold D; ring
  apply (Nat.dvd_add_iff_left hd).mpr
  rw [ident]
  exact dvd_mul_left _ _

lemma linear_step {p a n C : ℕ} (hw : a * p + n ∣ C * (p+1)) :
    a * p + n ∣ C * Nat.dist a n := by
  have hl : a * p + n ∣ C * (a*p + a) := by
    rw [show C * (a*p+a) = a * (C * (p+1)) by ring]
    exact dvd_mul_of_dvd_right hw a
  have hr : a * p + n ∣ C * (a*p+n) := dvd_mul_left _ _
  rw [← Nat.dist_add_add_left (a*p) a n, ← Nat.dist_mul_left, Nat.dist]
  exact dvd_add (Nat.dvd_sub hl hr) (Nat.dvd_sub hr hl)

lemma full_payment {p a n C e b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a)
    (hw : a * p ^ (e+1) + n ∣ C * (n * p ^ (b+1) + a)) :
    p ^ ((a * p ^ (e+1) + n).factorization p) ∣ C := by
  have hd : p ∣ n * p ^ (b+1) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ n * p ^ (b+1) + a from
    fun h => ha ((Nat.dvd_add_iff_right hd).mpr h))
  exact (hc.pow_left _).dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ p).trans hw)

lemma power_bound {a n p C e b : ℕ} (hp : p.Prime) (hn : 0 < n) (hC : 0 < C)
    (hw : a * p ^ (e+1) + n ∣ C * (n * p ^ (b+1) + a)) :
    a * p ^ e < C * (n * p ^ b + a) := by
  have hpp := hp.pos
  have hpw := Nat.le_of_dvd (show 0 < C * (n * p ^ (b+1) + a) by positivity) hw
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
  calc
    a * p ^ e * p = a * p ^ (e+1) := by rw [pow_succ, mul_assoc]
    _ < a * p ^ (e+1) + n := Nat.lt_add_of_pos_right hn
    _ ≤ C * (n * p ^ (b+1) + a) := hpw
    _ ≤ C * (n * p ^ b + a) * p := by
      rw [mul_assoc C, add_mul, mul_assoc n, ← pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hpp) _)

lemma prime_bound {a n p C e b : ℕ} (ha : 0 < a) (hn : 0 < n) (hp : p.Prime) (hC : 0 < C)
    (hbn : p ^ b ≤ n)
    (he : a * p ^ e < C * (n * n + a))
    (hl : e = 0 ∧ b = 0 → a * p + n ∣ C * Nat.dist a n) :
    p ≤ C * (n * n + a) ∨ e = 0 ∧ b = 0 ∧ a = n := by
  by_cases h0 : e = 0
  · by_cases hb : b = 0
    · by_cases han : a = n
      · exact Or.inr ⟨h0, hb, han⟩
      left
      have hd : 0 < Nat.dist a n := Nat.pos_of_ne_zero (fun h => han (Nat.eq_of_dist_eq_zero h))
      refine le_trans (Nat.le_mul_of_pos_left p ha) ?_
      refine le_trans (Nat.le_add_right _ n) ?_
      refine le_trans (Nat.le_of_dvd (Nat.mul_pos hC hd) (hl ⟨h0, hb⟩)) ?_
      apply Nat.mul_le_mul_left
      have hh := Nat.le_mul_of_pos_right n hn
      unfold Nat.dist
      omega
    · left
      have hp' : p ≤ p ^ b := Nat.le_of_dvd (pow_pos hp.pos b) (dvd_pow_self p hb)
      exact hp'.trans (hbn.trans (((Nat.le_mul_of_pos_right n hn).trans (Nat.le_add_right _ a)).trans
        (Nat.le_mul_of_pos_left _ hC)))
  · have hp' : p ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.pos e) (dvd_pow_self p h0)
    exact Or.inl (hp'.trans ((Nat.le_mul_of_pos_left _ ha).trans he.le))

lemma compressed_iff {a n p C e b : ℕ} (ha : 0 < a) (hn : 0 < n) (hp : p.Prime)
    (hpa : ¬ p ∣ a) (hC : 0 < C) (hbn : p ^ b ≤ n) :
    let D := a * p ^ (e+1) + n
    let S := (p ^ (e+1+b+1) - 1) / (p-1)
    let K := C * (n * n + a)
    let Q := if e = 0 ∧ b = 0 then Nat.dist a n else n * p ^ (b+1) + a
    D ∣ C * S ↔
      (p ≤ K ∨ e = 0 ∧ b = 0 ∧ a = n) ∧ e ≤ Nat.log p ((K - 1) / a) ∧
      a * p ^ e < C * (n * p ^ b + a) ∧ p ^ (D.factorization p) ∣ C ∧
      D ∣ C * Nat.gcd S Q := by
  intro D S K Q
  constructor
  · intro hw
    have hq := divisor_step hp hw
    have hpow := power_bound hp hn hC hq
    have hK : a * p ^ e < K :=
      hpow.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbn) _))
    have hlog : e ≤ Nat.log p ((K-1)/a) := by
      apply Nat.le_log_of_pow_le hp.one_lt
      rw [Nat.le_div_iff_mul_le ha, mul_comm]
      omega
    have hl : e = 0 ∧ b = 0 → a * p + n ∣ C * Nat.dist a n := by
      rintro ⟨rfl, rfl⟩
      apply linear_step
      unfold D S at hw
      rw [linear_sum hp] at hw
      simpa only [zero_add, pow_one] using hw
    refine ⟨prime_bound ha hn hp hC hbn hK hl, hlog, hpow, full_payment hp hpa hq, ?_⟩
    rw [← Nat.gcd_mul_left]
    refine Nat.dvd_gcd hw ?_
    by_cases he : e = 0 ∧ b = 0
    · rw [show Q = Nat.dist a n from if_pos he]
      simpa only [D, he.1, zero_add, pow_one] using hl he
    · rw [show Q = n * p ^ (b+1) + a from if_neg he]
      exact hq
  · rintro ⟨_, _, _, _, hd⟩
    exact hd.trans (Nat.mul_dvd_mul_left C (Nat.gcd_dvd_left S Q))

end SigmaSearch

open SigmaSearch ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a248008_R1_H3_R1.H2 := by
  intro a h n p b e ha hn hn' hp hpa hph
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hn'; omega)
  have hbn : p ^ b ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left _ hh
  dsimp only
  rw [expand_sigma b e hn' hp hpa hph]
  exact compressed_iff ha hn hp hpa (sigma_pos_iff.mpr (Nat.mul_pos ha hh)) hbn

