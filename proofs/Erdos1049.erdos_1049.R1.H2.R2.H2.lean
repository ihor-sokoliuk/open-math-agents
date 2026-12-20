import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R2

/-!
# Exact denominator factor and exponential obstruction for Clausen truncation

The standard Clausen telescoping and corner upper bound are credited to
@i-qedaudit (problem note 1343835). The coprime numerator recursion below
identifies the base-supported part of the reduced denominators. This gives
an exponential lower bound on the cleared *actual* error, hence a shifted
integer-detector test. The final lemmas prove necessity and show a strict
finite improvement at fixed cutoff and denominator.
-/

namespace OMA.R_Erdos1049_erdos_1049_R1_H2_R2

/-- Rational Clausen clausenSum sums obtained by adding one square layer at a time. -/
def clausenSum (a b : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => clausenSum a b n +
      ((b : ℚ) ^ ((n+1)^2) * (a^(n+1)+b^(n+1))) /
      ((a : ℚ)^((n+1)^2) * (a^(n+1)-b^(n+1)))

def lower (a b n : ℕ) : ℚ := ((b : ℚ)/a)^((n+1)^2)
def upper (a b n : ℕ) : ℚ := lower a b n/(1-((b:ℚ)/a)^(n+1))^2
noncomputable def series (a b : ℕ) : ℝ := ∑' j : ℕ+, 1/(((a:ℝ)/b)^(j:ℕ)-1)

/-- The first numerator on the denominator-d grid allowed by the
denominator-growth lower bound, computed using rational arithmetic. -/
def firstNumerator (a b n d : ℕ) : ℤ :=
  ⌈(d:ℚ) * clausenSum a b n + (d:ℚ)*b^n/(clausenSum a b n).den⌉


/-- Identify the executable recurrence with the literal finite sum in H2. -/
theorem cut_eq_sum (a b n : ℕ) : clausenSum a b n = ∑ j ∈ Finset.range n, ((b:ℚ)^((j+1)^2)*(a^(j+1)+b^(j+1))) /
    ((a:ℚ)^((j+1)^2)*(a^(j+1)-b^(j+1))) := by
  induction n with
  | zero => simp [clausenSum]
  | succ n ih => rw [clausenSum,Finset.sum_range_succ,ih]

theorem certificate_sound {a b n d : ℕ} (hd : 0 < d)
    (bound : (b:ℝ)^n ≤ (clausenSum a b n).den*(series a b-(clausenSum a b n : ℝ)) ∧
      series a b-(clausenSum a b n : ℝ) ≤ (upper a b n : ℝ))
    (test : (d:ℚ)*(clausenSum a b n + upper a b n) < firstNumerator a b n d)
    (z : ℤ) : series a b ≠ (z:ℝ)/d :=
  detector_sound hd bound test z

/-- The auxiliary common-denominator factor, coprime to the numerator of the base. -/
def factor (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => factor a b n * (a^(n+1)-b^(n+1))

/-- Numerator after clearing the denominator by a^(n²) times factor a b n. -/
def scaled (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scaled a b n * a^(2*n+1) * (a^(n+1)-b^(n+1)) +
      b^((n+1)^2) * (a^(n+1)+b^(n+1)) * factor a b n

theorem factor_pos {a b : ℕ} (hab : b<a) (n : ℕ) : 0 < factor a b n := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    exact Nat.mul_pos ih (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hab (by omega)))

theorem factor_coprime {a b : ℕ} (hab : b<a) (cop : a.Coprime b) (n : ℕ) :
    a.Coprime (factor a b n) := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    refine ih.mul_right ?_
    have c := (Nat.coprime_self_sub_right (Nat.pow_lt_pow_left hab (n := n+1) (by omega)).le).mpr
      ((cop.pow_left (n+1)).pow_right (n+1))
    exact c.coprime_dvd_left (dvd_pow_self a (by omega : n+1 ≠ 0))

theorem numerator_coprime {a b : ℕ} (hab : b<a) (cop : a.Coprime b) (n : ℕ) :
    a.Coprime (scaled a b (n+1)) := by
  rw [scaled, Nat.coprime_add_iff_right]
  · apply Nat.Coprime.mul_right _ (factor_coprime hab cop n)
    apply (cop.pow_right _).mul_right
    exact (Nat.coprime_add_iff_right (dvd_pow_self a (by omega : n+1 ≠ 0))).mpr (cop.pow_right _)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self a (by omega : 2*n+1 ≠ 0)) _) _

theorem partial_ratio {a b : ℕ} (hab : b<a) (n : ℕ) :
    clausenSum a b n = (scaled a b n : ℚ) / ((a : ℚ)^(n^2) * factor a b n) := by
  have ha : (0:ℚ)<a := by exact_mod_cast (show 0<a by omega)
  induction n with
  | zero => simp [clausenSum,scaled,factor]
  | succ n ih =>
    have fac : (0:ℚ)<factor a b n := by exact_mod_cast factor_pos hab n
    have less := Nat.pow_lt_pow_left hab (n := n+1) (by omega)
    have pos : (0:ℚ)<(a : ℚ)^(n+1)-b^(n+1) := by
      exact sub_pos.mpr (by exact_mod_cast less)
    rw [clausenSum,ih,scaled,factor]
    push_cast [Nat.cast_sub less.le]
    have e : (n+1)^2=n^2+(2*n+1) := by ring
    rw [e,pow_add,pow_add]
    field_simp
    ring

theorem partial_den_dvd {a b : ℕ} (hab : b<a) (cop : a.Coprime b) (n : ℕ) :
    a^(n^2) ∣ (clausenSum a b n).den := by
  cases n with
  | zero => simp
  | succ n =>
    let x := clausenSum a b (n+1)
    have ha : (0:ℚ)<a := by exact_mod_cast (show 0<a by omega)
    have fac : (0:ℚ)<factor a b (n+1) := by exact_mod_cast factor_pos hab _
    have eqn := (Rat.num_div_den x).trans (partial_ratio hab (n+1))
    have cross := (div_eq_div_iff (by exact_mod_cast x.den_ne_zero)
      (ne_of_gt (mul_pos (pow_pos ha _) fac))).mp eqn
    have nn : 0≤x.num := Rat.num_nonneg.mpr (by
      change 0≤clausenSum a b (n+1)
      rw [partial_ratio hab]; positivity)
    have cr : x.num.toNat * (a^((n+1)^2)*factor a b (n+1)) = scaled a b (n+1)*x.den := by
      have castNum : (x.num.toNat:ℚ) = x.num := by
        exact_mod_cast Int.toNat_of_nonneg nn
      exact_mod_cast (show (x.num.toNat:ℚ)*((a:ℚ)^((n+1)^2)*factor a b (n+1)) =
        (scaled a b (n+1):ℚ)*x.den by rw [castNum]; exact cross)
    apply ((numerator_coprime hab cop n).pow_left ((n+1)^2)).dvd_of_dvd_mul_left
    rw [← cr]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- The entire base-supported part of the reduced denominator is exactly a^(n²). -/
theorem exact_cofactor {a b : ℕ} (hab : b<a) (cop : a.Coprime b) (n : ℕ) :
    ∃ k : ℕ, k ∣ factor a b n ∧ a.Coprime k ∧ (clausenSum a b n).den=a^(n^2)*k := by
  obtain ⟨k,hk⟩ := partial_den_dvd hab cop n
  have id : clausenSum a b n = Rat.divInt (scaled a b n) (a^(n^2)*factor a b n : ℕ) := by
    rw [partial_ratio hab,Rat.divInt_eq_div]; push_cast; rfl
  have d : (clausenSum a b n).den ∣ a^(n^2)*factor a b n := by
    have t := Rat.den_dvd (scaled a b n) ((a^(n^2)*factor a b n : ℕ):ℤ)
    rw [←id] at t
    exact_mod_cast t
  rw [hk] at d
  have kf := (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0<a) _)).mp d
  exact ⟨k,kf,(factor_coprime hab cop n).symm.coprime_dvd_left kf |>.symm,hk⟩

noncomputable def row (r : ℝ) (m k : ℕ) : ℝ := r^(m*(m+k))/(1-r^(m+k))

noncomputable def quadrant (r : ℝ) (m : ℕ) : ℝ := ∑' k, row r m k

theorem row_le {r : ℝ} (hr : 0 < r) (hs : r < 1) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    row r m k ≤ (r^(m*m)/(1-r^m))*(r^m)^k := by
  have lt := pow_lt_one₀ hr.le hs (by omega : m≠0)
  have mono : r^(m+k) ≤ r^m := by
    rw [pow_add]; exact mul_le_of_le_one_right (pow_nonneg hr.le _) (pow_le_one₀ hr.le hs.le)
  simp only [row,Nat.mul_add,pow_add,pow_mul]
  have d : 0 < 1-r^m := by linarith
  have dk : 0 < 1-r^(m+k) := by linarith
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) d (by simpa [pow_add] using sub_le_sub_left mono 1)

theorem row_sum {r : ℝ} (hr : 0 < r) (hs : r < 1) {m : ℕ} (hm : 0 < m) :
    Summable (row r m) := by
  have lt := pow_lt_one₀ hr.le hs (by omega : m≠0)
  apply Summable.of_nonneg_of_le _ (row_le hr hs hm)
    ((summable_geometric_of_lt_one (pow_nonneg hr.le m) lt).mul_left _)
  intro k
  apply div_nonneg (pow_nonneg hr.le _)
  exact sub_nonneg.mpr (pow_le_one₀ hr.le hs.le)

theorem quadrant_bounds {r : ℝ} (hr : 0 < r) (hs : r < 1) {m : ℕ} (hm : 0 < m) :
    r^(m^2) ≤ quadrant r m ∧ quadrant r m ≤ r^(m^2)/(1-r^m)^2 := by
  have lt := pow_lt_one₀ hr.le hs (by omega : m≠0)
  have s := row_sum hr hs hm
  have nonneg (k) : 0 ≤ row r m k :=
    div_nonneg (pow_nonneg hr.le _) (sub_nonneg.mpr (pow_le_one₀ hr.le hs.le))
  constructor
  · calc
      r^(m^2) ≤ row r m 0 := by
        simp only [row,Nat.add_zero, sq]
        apply (le_div_iff₀ (by linarith : 0 < 1-r^m)).mpr
        nlinarith [mul_nonneg (pow_nonneg hr.le (m*m)) (pow_nonneg hr.le m)]
      _ ≤ quadrant r m := s.le_tsum 0 (fun k _ => nonneg k)
  · have h := s.tsum_le_tsum (row_le hr hs hm)
      ((summable_geometric_of_lt_one (pow_nonneg hr.le m) lt).mul_left _)
    rw [tsum_mul_left,tsum_geometric_of_lt_one (pow_nonneg hr.le m) lt] at h
    simpa [quadrant,sq,div_eq_mul_inv,mul_assoc] using h

theorem quadrant_step {r : ℝ} (hr : 0 < r) (hs : r < 1) {m : ℕ} (hm : 0 < m) :
    quadrant r m = r^(m^2)*(1+r^m)/(1-r^m) + quadrant r (m+1) := by
  let g := fun k : ℕ => r^(m*(m+1))*(r^m)^k
  have lt := pow_lt_one₀ hr.le hs (by omega : m≠0)
  have geom : Summable g := (summable_geometric_of_lt_one (pow_nonneg hr.le m) lt).mul_left _
  have step (k : ℕ) : row r m (k+1) = g k + row r (m+1) k := by
    have jk : m+(k+1)=m+1+k := by omega
    have d : 0 < 1-r^(m+1+k) := sub_pos.mpr (pow_lt_one₀ hr.le hs (by omega))
    simp only [row,g,jk]
    rw [←pow_mul,←pow_add,show m*(m+1)+m*k=m*(m+1+k) by ring]
    rw [show (m+1)*(m+1+k)=m*(m+1+k)+(m+1+k) by ring,
      pow_add r (m*(m+1+k)) (m+1+k)]
    field_simp [d.ne']
    ring
  rw [quadrant,(row_sum hr hs hm).tsum_eq_zero_add,tsum_congr step,
    geom.tsum_add (row_sum hr hs (by omega : 0 < m+1))]
  simp only [g,tsum_mul_left,tsum_geometric_of_lt_one (pow_nonneg hr.le m) lt,row,Nat.add_zero]
  change r^(m*m)/(1-r^m)+ (r^(m*(m+1))*(1-r^m)⁻¹ + quadrant r (m+1)) = _
  rw [show m*(m+1)=m*m+m by ring,pow_add,sq]
  field_simp
  ring

theorem initial_quadrant {t : ℝ} (ht : 1 < t) :
    (∑' n : ℕ+, 1/(t^(n:ℕ)-1)) = quadrant t⁻¹ 1 := by
  rw [←Equiv.pnatEquivNat.symm.tsum_eq]
  apply tsum_congr
  intro k
  change 1/(t^(k+1)-1) = (t⁻¹)^(1*(1+k))/(1-(t⁻¹)^(1+k))
  rw [one_mul, Nat.add_comm 1 k, inv_pow]
  have hn : t^(k+1)≠0 := pow_ne_zero _ (by linarith)
  have ht1 : 1 < t^(k+1) := one_lt_pow₀ ht (by omega)
  field_simp

theorem square_decomposition {a b : ℕ} (hb : 0 < b) (hab : b<a) (n : ℕ) :
    series a b = (clausenSum a b n : ℝ) + quadrant ((b:ℝ)/a) (n+1) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have ha' : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have hr : 0 < (b:ℝ)/a := div_pos hb' ha'
  have hs : (b:ℝ)/a < 1 := (div_lt_one ha').mpr (by exact_mod_cast hab)
  induction n with
  | zero =>
    simp only [clausenSum,Rat.cast_zero,zero_add]
    have h := initial_quadrant (show 1 < (a:ℝ)/b from (one_lt_div hb').mpr (by exact_mod_cast hab))
    simpa [series,inv_div] using h
  | succ n ih =>
    rw [ih,quadrant_step hr hs (by omega : 0 < n+1),clausenSum]
    push_cast
    have lt : (b:ℝ)^(n+1) < (a:ℝ)^(n+1) := by exact_mod_cast Nat.pow_lt_pow_left hab (by omega : n+1≠0)
    have aa : (a:ℝ)^(n+1)≠0 := ne_of_gt (pow_pos ha' _)
    have a2 : (a:ℝ)^((n+1)^2)≠0 := ne_of_gt (pow_pos ha' _)
    have diff : (a:ℝ)^(n+1) - b^(n+1)≠0 := ne_of_gt (sub_pos.mpr lt)
    have id {A B C D : ℝ} (ac : C≠0) (ad : D≠0) (dd : D-B≠0) :
        (A/C)*(1+B/D)/(1-B/D) = A*(D+B)/(C*(D-B)) := by
      rw [one_sub_div ad,one_add_div ad]
      field_simp
    rw [div_pow,div_pow,id a2 aa diff]
    ring

theorem enclosure {a b : ℕ} (hb : 0 < b) (hab : b<a) (n : ℕ) :
    (lower a b n : ℝ) ≤ series a b - (clausenSum a b n : ℝ) ∧
      series a b - (clausenSum a b n : ℝ) ≤ (upper a b n : ℝ) := by
  rw [square_decomposition hb hab,add_sub_cancel_left]
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have ha' : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have bound := quadrant_bounds (div_pos hb' ha') ((div_lt_one ha').mpr (by exact_mod_cast hab))
    (by omega : 0 < n+1)
  simpa [lower,upper] using bound

theorem scaled_lower_bound {a b : ℕ} (hb : 1 < b) (hab : b<a) (cop : a.Coprime b) (n : ℕ) :
    (b:ℝ)^((n+1)^2)/(a:ℝ)^(2*n+1) ≤
      (clausenSum a b n).den * (series a b - (clausenSum a b n : ℝ)) := by
  have ha : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have bound := (enclosure (by omega : 0 < b) hab n).1
  have denom := Nat.le_of_dvd (Rat.den_pos _) (partial_den_dvd hab cop n)
  have denom' : (a:ℝ)^(n^2) ≤ (clausenSum a b n).den := by exact_mod_cast denom
  calc
    _ = (a:ℝ)^(n^2) * (lower a b n : ℝ) := by
      simp only [lower,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,div_pow]
      have exp : (n+1)^2=n^2+(2*n+1) := by ring
      rw [exp,pow_add (a:ℝ)]
      field_simp
      simp [pow_add, mul_comm]
    _ ≤ _ := mul_le_mul denom' bound (by unfold lower; positivity) (by positivity)

/-- From n ≥ 2a+1 the denominator times the true positive error grows at least like b^n. -/
theorem exponential_obstruction {a b : ℕ} (hb : 1 < b) (hab : b<a) (cop : a.Coprime b)
    {n : ℕ} (hn : 2*a+1≤n) :
    (b:ℝ)^n ≤ (clausenSum a b n).den * (series a b - (clausenSum a b n : ℝ)) := by
  apply le_trans _ (scaled_lower_bound hb hab cop n)
  have p : a ≤ b^a := (Nat.lt_pow_self hb).le
  have idx : n+a*(2*n+1)≤(n+1)^2 := by
    nlinarith [Nat.mul_le_mul_right n hn]
  have v : b^n * a^(2*n+1) ≤ b^((n+1)^2) := calc
    _ ≤ b^n * (b^a)^(2*n+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _)
    _ = b^(n+a*(2*n+1)) := by rw [pow_add b n,pow_mul b a]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) idx
  exact (le_div_iff₀ (pow_pos (by exact_mod_cast (show 0<a by omega)) _)).mpr (by exact_mod_cast v)

theorem upper_tends_zero {a b : ℕ} (hb : 0 < b) (hab : b < a) :
    Filter.Tendsto (fun n => (upper a b n : ℝ)) Filter.atTop (nhds 0) := by
  let r := (b:ℝ)/a
  have ha : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have h0 : 0 < r := div_pos (by exact_mod_cast hb) ha
  have h1 : r < 1 := (div_lt_one ha).mpr (by exact_mod_cast hab)
  have geom := tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
  have lim : Filter.Tendsto (fun n : ℕ => r^n/(1-r)^2) Filter.atTop (nhds 0) := by
    simpa using geom.div_const ((1-r)^2)
  apply squeeze_zero (fun n => by unfold upper lower; positivity) _ lim
  intro n
  simp only [upper,lower,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one]
  change r^((n+1)^2)/(1-r^(n+1))^2 ≤ r^n/(1-r)^2
  have num : r^((n+1)^2) ≤ r^n := pow_le_pow_of_le_one h0.le h1.le (by nlinarith)
  have mono : r^(n+1) ≤ r := by
    simpa using (pow_le_pow_of_le_one h0.le h1.le (show 1 ≤ n+1 by omega))
  exact div_le_div₀ (pow_nonneg h0.le _) num (sq_pos_of_pos (sub_pos.mpr h1))
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

/-- If the series misses the fixed denominator-d grid, the rational comparison
succeeds at every sufficiently large cutoff, hence beyond any prescribed cutoff. -/
theorem eventual_certificate {a b d : ℕ} (hb : 1 < b) (hab : b<a) (hd : 0 < d)
    (avoid : ∀ z : ℤ, (d:ℝ)*series a b ≠ z) :
    ∀ᶠ n in Filter.atTop, (d:ℚ)*(clausenSum a b n+upper a b n) < firstNumerator a b n d := by
  let F := series a b
  let k : ℤ := ⌊(d:ℝ)*F⌋
  have dl : (k:ℝ) < d*F := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (avoid k))
  have dh : (d:ℝ)*F < k+1 := Int.lt_floor_add_one _
  have small : Filter.Tendsto (fun n => (d:ℝ)*(upper a b n : ℝ)) Filter.atTop (nhds 0) := by
    simpa using (upper_tends_zero (by omega : 0 < b) hab).const_mul (d:ℝ)
  filter_upwards [small.eventually_lt_const (sub_pos.mpr dl),small.eventually_lt_const (sub_pos.mpr dh)]
    with n s1 s2
  have e := enclosure (by omega : 0 < b) hab n
  let x := clausenSum a b n
  have p : 0 ≤ (lower a b n : ℝ) := by unfold lower; positivity
  have low : 0 ≤ F-(x:ℝ) := le_trans p e.1
  have high : F-(x:ℝ) ≤ (upper a b n : ℝ) := e.2
  have dd : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have pos : (0:ℝ) ≤ (d:ℝ)*b^n/x.den := by positivity
  have l : (k:ℝ) < d*(x:ℝ)+(d:ℝ)*b^n/x.den := by
    nlinarith [mul_le_mul_of_nonneg_left high dd]
  have lq : (k:ℚ) < d*x+(d:ℚ)*b^n/x.den := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast; exact l
  have next : k+1 ≤ firstNumerator a b n d := by
    exact Int.add_one_le_iff.mpr (Int.lt_ceil.mpr lq)
  have h : (d:ℝ)*((x:ℝ)+(upper a b n : ℝ)) < (k:ℝ)+1 := by
    nlinarith [mul_nonneg dd low]
  have hq : (d:ℚ)*(x+upper a b n) < ((k+1:ℤ):ℚ) := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast; exact h
  exact lt_of_lt_of_le hq (by exact_mod_cast next)

/-- For a reduced nonintegral base, the finite window test at arbitrarily large cutoffs
is equivalent to missing the denominator-d grid. -/
theorem grid_iff {a b d : ℕ} (hb : 1 < b) (hab : b<a) (cop : a.Coprime b) (hd : 0 < d) :
    (∀ z : ℤ, (d:ℝ)*series a b ≠ z) ↔ ∃ n, 2*a+1 ≤ n ∧
      (d:ℚ)*(clausenSum a b n+upper a b n) < firstNumerator a b n d := by
  constructor
  · intro miss
    exact ((Filter.eventually_ge_atTop (2*a+1)).and (eventual_certificate hb hab hd miss)).exists
  · rintro ⟨n,hn,test⟩ z h
    apply certificate_sound hd ⟨exponential_obstruction hb hab cop hn,(enclosure (by omega) hab n).2⟩ test z
    exact (eq_div_iff (by exact_mod_cast (Nat.ne_of_gt hd))).mpr (by linarith)

/-- At base 5/2 and n=11, the previous interval (L_n,L_n+E_n] still contains
a denominator-d grid point, while the growth-shifted interval contains none. -/
theorem strict_improvement :
    let d : ℕ := 123953435375275653069048946025868077581426986406771590995
    let z : ℤ := 120108915359229441619254145555437983561238663248959614619
    (d:ℚ)*clausenSum 5 2 11 < z ∧
      (z:ℚ) ≤ (d:ℚ)*(clausenSum 5 2 11+upper 5 2 11) ∧
      (d:ℚ)*(clausenSum 5 2 11+upper 5 2 11) < firstNumerator 5 2 11 d := by
  decide +kernel


end OMA.R_Erdos1049_erdos_1049_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R2.H2 := by
  intro a b hb hab cop n hn
  dsimp only
  rw [←OMA.R_Erdos1049_erdos_1049_R1_H2_R2.cut_eq_sum]
  exact ⟨OMA.R_Erdos1049_erdos_1049_R1_H2_R2.exponential_obstruction hb hab cop hn,(OMA.R_Erdos1049_erdos_1049_R1_H2_R2.enclosure (by omega) hab n).2⟩
