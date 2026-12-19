import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H1_R1

/-!
# Compressing the squarefree weights of a powerful triple

The square factor lost by replacing the three weights by one squarefree
kernel is controlled by the three gaps.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R1_H1_R1

open Nat

/-- Small square cofactor. A single polynomial height estimate suffices here. -/
def H1 : Prop :=
  ∃ l M : ℕ, ∀ a b c r v : ℕ,
    0 < a → a < b → b < c → c ≤ 2 * a → a + c ≠ 2 * b →
    a.Powerful → b.Powerful → c.Powerful →
    Squarefree r → a*b*c = r^3 * v^2 → v ≤ 8 * (c-a)^3 →
    a ≤ M * (c-a)^l

/-- Large cofactor. Bound denominators only for close upper approximations
to the irrational cube root of 27 v² arising from these products. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ l M : ℕ, ∀ a b c r v : ℕ,
    0 < a → a < b → b < c → c ≤ 2 * a → a + c ≠ 2 * b →
    a.Powerful → b.Powerful → c.Powerful →
    Squarefree r → a*b*c = r^3 * v^2 → 8 * (c-a)^3 < v → (¬ ∃ t : ℕ, v = t^3) →
    let m := a+b+c
    12*r*(c-a)^2 < m → 27*(r^3*v^2) < m^3 →
    2*r*(m^3 - 27*(r^3*v^2)) < m^2 →
    r^k ≤ M * v * (c-a)^l

theorem cube_form {a x s : ℕ} (ha : 0 < a) (hp : a.Powerful)
    (hs : Squarefree s) (hx : x ^ 2 * s = a) : ∃ w : ℕ, a = s ^ 3 * w ^ 2 := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx; omega
  have hsx : s ∣ x := by
    apply (Nat.factorization_le_iff_dvd hs.ne_zero hx0).mp
    intro p
    by_cases hpr : p.Prime
    · by_cases hd : p ∣ s
      · have hpa : p ∣ a := hx ▸ dvd_mul_of_dvd_right hd (x ^ 2)
        have hsq : p ^ 2 ∣ a := hp p (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha.ne'⟩)
        have hval := (hpr.pow_dvd_iff_le_factorization ha.ne').mp hsq
        rw [← hx, Nat.factorization_mul (pow_ne_zero _ hx0) hs.ne_zero,
          Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hval
        have := hs.natFactorization_le_one p
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hpr]
  obtain ⟨w, rfl⟩ := hsx
  exact ⟨w, by rw [← hx]; ring⟩

theorem shared_divisor {s t u g : ℕ} (hs : Squarefree s) (ht : Squarefree t)
    (hu : Squarefree u) (hg : 0 < g) (hd : g ^ 2 ∣ s * t * u) :
    g ∣ Nat.gcd s t * Nat.gcd t u * Nat.gcd s u := by
  have hs0 := hs.ne_zero
  have ht0 := ht.ne_zero
  have hu0 := hu.ne_zero
  have hst : Nat.gcd s t ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left t (Nat.pos_of_ne_zero hs0))
  have htu : Nat.gcd t u ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left u (Nat.pos_of_ne_zero ht0))
  have hsu : Nat.gcd s u ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left u (Nat.pos_of_ne_zero hs0))
  apply (Nat.factorization_le_iff_dvd hg.ne' (mul_ne_zero (mul_ne_zero hst htu) hsu)).mp
  intro p
  have hval := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hg.ne')
    (mul_ne_zero (mul_ne_zero hs0 ht0) hu0)).mpr hd p
  rw [Nat.factorization_pow, Nat.factorization_mul (mul_ne_zero hs0 ht0) hu0,
    Nat.factorization_mul hs0 ht0, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
    Finsupp.add_apply] at hval
  rw [Nat.factorization_mul (mul_ne_zero hst htu) hsu, Nat.factorization_mul hst htu,
    Nat.factorization_gcd hs0 ht0, Nat.factorization_gcd ht0 hu0, Nat.factorization_gcd hs0 hu0]
  simp only [Finsupp.add_apply, Finsupp.inf_apply]
  have h1 := hs.natFactorization_le_one p
  have h2 := ht.natFactorization_le_one p
  have h3 := hu.natFactorization_le_one p
  omega

theorem compress {a b c s t u x y z : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hpa : a.Powerful) (hpb : b.Powerful) (hpc : c.Powerful)
    (hs : Squarefree s) (ht : Squarefree t) (hu : Squarefree u)
    (hx : x ^ 2 * s = a) (hy : y ^ 2 * t = b) (hz : z ^ 2 * u = c) :
    ∃ g r v : ℕ, 0 < g ∧ 0 < r ∧ Squarefree r ∧ g ^ 2 * r = s * t * u ∧
      g ^ 3 ∣ (b-a) * (c-b) * (c-a) ∧ g ≤ c-a ∧ a * b * c = r ^ 3 * v ^ 2 := by
  obtain ⟨X, hX⟩ := cube_form ha hpa hs hx
  obtain ⟨Y, hY⟩ := cube_form (ha.trans hab) hpb ht hy
  obtain ⟨Z, hZ⟩ := cube_form (ha.trans (hab.trans hbc)) hpc hu hz
  obtain ⟨r, g, hr, hg, hgr, hsf⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < s * t * u from Nat.pos_of_ne_zero
      (mul_ne_zero (mul_ne_zero hs.ne_zero ht.ne_zero) hu.ne_zero))
  have hga := shared_divisor hs ht hu hg (show g ^ 2 ∣ s * t * u from ⟨r, hgr.symm⟩)
  have hs3 : s ^ 3 ∣ a := ⟨X ^ 2, hX⟩
  have ht3 : t ^ 3 ∣ b := ⟨Y ^ 2, hY⟩
  have hu3 : u ^ 3 ∣ c := ⟨Z ^ 2, hZ⟩
  have hgd : g ^ 3 ∣ (b-a) * (c-b) * (c-a) := by
    refine (pow_dvd_pow_of_dvd hga 3).trans ?_
    rw [mul_pow, mul_pow]
    refine mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_
    · exact Nat.dvd_sub ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 3).trans ht3)
        ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 3).trans hs3)
    · exact Nat.dvd_sub ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 3).trans hu3)
        ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 3).trans ht3)
    · exact Nat.dvd_sub ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 3).trans hu3)
        ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 3).trans hs3)
  refine ⟨g, r, X * Y * Z * g ^ 3, hg, hr, hsf, hgr, hgd, ?_, ?_⟩
  · have hb : 0 < b-a := by omega
    have hc : 0 < c-b := by omega
    have he : 0 < c-a := by omega
    have hle := Nat.le_of_dvd (by positivity) hgd
    have hpow : g ^ 3 ≤ (c-a) ^ 3 := by
      refine hle.trans ?_
      rw [pow_succ, sq]
      gcongr
    exact le_of_not_gt (fun h ↦ hpow.not_gt (Nat.pow_lt_pow_left h (by decide)))
  · calc
      _ = (s * t * u) ^ 3 * (X * Y * Z) ^ 2 := by rw [hX, hY, hZ]; ring
      _ = _ := by rw [← hgr]; ring

theorem centered_gap {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (_hc : c ≤ 2 * a) :
    let m := a+b+c
    let D := c-a
    27 * (a*b*c) < m ^ 3 ∧ m ^ 3 ≤ 27 * (a*b*c) + 5 * m * D ^ 2 := by
  intro m D
  let h := b-a
  let j := c-b
  have hh : 0 < h := by unfold h; omega
  have hj : 0 < j := by unfold j; omega
  have hD : D = h+j := by unfold D h j; omega
  have hm : m = 3*a + 2*h + j := by unfold m h j; omega
  have he : b = a+h := by unfold h; omega
  have hf : c = a+h+j := by unfold h j; omega
  rw [hm, hD, he, hf]
  constructor
  · have hid : (3*a+2*h+j)^3 = 27*(a*(a+h)*(a+h+j)) +
        (9*a*h^2 + 9*a*h*j + 9*a*j^2 + 8*h^3 + 12*h^2*j + 6*h*j^2 + j^3) := by ring
    rw [hid]
    exact Nat.lt_add_of_pos_right (by positivity)
  · have hid :
        27*(a*(a+h)*(a+h+j)) + 5*(3*a+2*h+j)*(h+j)^2 =
        (3*a+2*h+j)^3 +
          (6*a*h^2 + 21*a*h*j + 6*a*j^2 + 2*h^3 + 13*h^2*j + 14*h*j^2 + 4*j^3) := by ring
    rw [hid]
    omega

theorem large_cofactor {a b c r v : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ 2 * a) (hr : 0 < r) (he : a*b*c = r^3*v^2)
    (hv : 8*(c-a)^3 < v) :
    let m := a+b+c
    let D := c-a
    12*r*D^2 < m ∧ 27*(r^3*v^2) < m^3 ∧
      2*r*(m^3 - 27*(r^3*v^2)) < m^2 ∧ ¬ ∃ t : ℕ, v = t^3 := by
  intro m D
  obtain ⟨hlo, hhi⟩ := centered_gap ha hab hbc hc
  rw [he] at hlo hhi
  have hm : 0 < m := by unfold m; omega
  have hmc : 12*r*D^2 < m := by
    have h1 : (12*r*D^2)^3 < m^3 := by
      calc
        _ = 27 * (r ^ 3 * (8*D^3)^2) := by ring
        _ < 27 * (r^3 * v^2) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hv (by decide)) (by positivity))
            (by decide)
        _ < _ := hlo
    exact lt_of_not_ge (fun h ↦ h1.not_ge (Nat.pow_le_pow_left h 3))
  have hδ : 2*r*(m^3 - 27*(r^3*v^2)) < m^2 := by
    have hle : m^3 - 27*(r^3*v^2) ≤ 5*m*D^2 := Nat.sub_le_iff_le_add'.mpr hhi
    calc
      _ ≤ 2*r*(5*m*D^2) := Nat.mul_le_mul_left _ hle
      _ ≤ 12*r*D^2*m := by nlinarith [Nat.zero_le (r*D^2*m)]
      _ < m*m := Nat.mul_lt_mul_of_pos_right hmc hm
      _ = _ := by ring
  refine ⟨hmc, hlo, hδ, ?_⟩
  rintro ⟨t, rfl⟩
  have hid : 27*(r^3*(t^3)^2) = (3*r*t^2)^3 := by ring
  rw [hid] at hlo hδ
  have hlt : 3*r*t^2 < m := lt_of_not_ge (fun h ↦ hlo.not_ge (Nat.pow_le_pow_left h 3))
  let w := 3*r*t^2
  have hle : w^3 ≤ w*m^2 := by
    rw [pow_succ' w 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt.le 2)
  have hgap : m^2 ≤ m^3 - w^3 := by
    have h1 := Nat.mul_le_mul_right (m^2) (show w+1 ≤ m from hlt)
    rw [pow_succ' m 2]
    rw [add_mul, one_mul] at h1
    omega
  exact hδ.not_ge (hgap.trans (Nat.le_mul_of_pos_left _ (by positivity)))

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨l, M, hsmall⟩ := h1
  obtain ⟨j, N, hlarge⟩ := h2 (2*k) (by omega)
  let L := l*k + j
  let K := (2*M)^k + 4*N
  refine ⟨2*k + L, K, ?_⟩
  intro a b c s t u x y z ha hab hbc hc hne hpa hpb hpc hs ht hu _ _ _ hx hy hz
  obtain ⟨g, r, v, hg, hr, hsf, hgr, _, hgd, he⟩ :=
    compress ha hab hbc hpa hpb hpc hs ht hu hx hy hz
  let D := c-a
  have hD : 1 ≤ D := by unfold D; omega
  have hvB : v ≤ 4 * a^2 := by
    have h1 : v^2 ≤ (4 * a^2)^2 := by
      calc
        _ ≤ r^3*v^2 := Nat.le_mul_of_pos_left _ (by positivity)
        _ = a*b*c := he.symm
        _ ≤ a*(2*a)*(2*a) := by gcongr; omega
        _ = 4 * a^3 := by ring
        _ ≤ 4 * a^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (by decide))
        _ ≤ _ := by rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ (by decide)
    exact le_of_not_gt (fun h ↦ h1.not_gt (Nat.pow_lt_pow_left h (by decide)))
  have hrB : r^k ≤ K * a * D^L := by
    by_cases hvs : v ≤ 8*D^3
    · have hsa : a ≤ M * D^l := hsmall a b c r v ha hab hbc hc hne hpa hpb hpc hsf he hvs
      have hv : 0 < v := by
        by_contra! hv
        rw [show v = 0 by omega] at he
        have hb : 0 < b := by omega
        have hc' : 0 < c := by omega
        have hh : 0 < a*b*c := by positivity
        rw [he] at hh
        simp at hh
      have hrc : r ≤ c := by
        have hpow : r^3 ≤ c^3 := by
          calc
            _ ≤ r^3*v^2 := Nat.le_mul_of_pos_right _ (by positivity)
            _ = a*b*c := he.symm
            _ ≤ c*c*c := by gcongr; omega
            _ = c^3 := by ring
        exact le_of_not_gt (fun h ↦ hpow.not_gt (Nat.pow_lt_pow_left h (by decide)))
      calc
        _ ≤ (2*M*D^l)^k := Nat.pow_le_pow_left (by rw [mul_assoc]; omega) k
        _ = (2*M)^k * D^(l*k) := by rw [mul_pow, pow_mul]
        _ ≤ _ := Nat.mul_le_mul
          ((show (2*M)^k ≤ K by unfold K; omega).trans (Nat.le_mul_of_pos_right _ ha))
          (Nat.pow_le_pow_right hD (by unfold L; omega))
    · obtain ⟨hcm, hlo, hδ, hnc⟩ := large_cofactor ha hab hbc hc hr he (lt_of_not_ge hvs)
      have hle : r^(2*k) ≤ N*v*D^j :=
        hlarge a b c r v ha hab hbc hc hne hpa hpb hpc hsf he (lt_of_not_ge hvs) hnc hcm hlo hδ
      have hsq : (r^k)^2 ≤ (K * a * D^L)^2 := by
        calc
          _ = r^(2*k) := by rw [← pow_mul, Nat.mul_comm k]
          _ ≤ N*v*D^j := hle
          _ ≤ N*(4*a^2)*D^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hvB)
          _ = 4*N*a^2*D^j := by ring
          _ ≤ K^2*a^2*D^(L*2) := Nat.mul_le_mul
            (Nat.mul_le_mul_right _ ((show 4*N ≤ K by unfold K; omega).trans
              (Nat.le_self_pow (by decide : 2 ≠ 0) K)))
            (Nat.pow_le_pow_right hD (by unfold L; omega))
          _ = _ := by rw [mul_pow, mul_pow, pow_mul]
      exact le_of_not_gt (fun h ↦ hsq.not_gt (Nat.pow_lt_pow_left h (by decide)))
  rw [← hgr, mul_pow, ← pow_mul]
  calc
    _ ≤ D^(2*k) * (K * a * D^L) := Nat.mul_le_mul (Nat.pow_le_pow_left hgd _) hrB
    _ = _ := by change _ = K * a * D^(2*k+L); rw [pow_add]; ring

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H1_R1_H1_R1

