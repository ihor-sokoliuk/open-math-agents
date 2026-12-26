import OMAReductions.R_mse_3286093_R1_H2_R1

-- Reduction mse-3286093.R1.H2.R1.H2.R1 of step mse-3286093.R1.H2.R1.H2
-- Credit: @ihor-sokoliuk

/-!
A local restriction on @Alewawa's common-factor case. At a prime dividing
both bases, the two remaining numbers can both be units. In that case
one may reduce the common exponent g all the way to gcd(g,p−1) while
losing at most v_p(g) digits of precision, with a sign choice at 2.
A common positive valuation can also be removed before this argument.
-/

namespace OMA.R_mse_3286093_R1_H2_R1_H2_R1

/-- Exponent reduction for two units, including a possible plus sign at 2. -/
def H1 : Prop :=
  ∀ p g x y : ℕ, p.Prime → p ∣ g → 0 < g → 0 < y → y < x → ¬p ∣ x → ¬p ∣ y →
    let e := Nat.gcd g (p - 1)
    let r := padicValNat p (x ^ g - y ^ g) - padicValNat p g
    p ^ r ∣ x ^ e - y ^ e ∨ (p = 2 ∧ p ^ r ∣ x ^ e + y ^ e)

/-- The residual collision must pass these simultaneous tests for every
prime dividing the common exponent. N is the minimum leading valuation.
When the two tail valuations differ, both must be high. When they agree,
the reduced exponents constrain the valuations themselves and there is
a divisibility and size test on smaller powers. -/
def H2 : Prop :=
  ∀ a m n : ℕ, 2 ≤ a → a < m → m < n →
    (∀ k l : ℕ, k ≠ 0 ∨ l ≠ 0 → a ^ k ≠ m ^ l) →
    let g := Nat.gcd a m
    let b := Nat.log a (m ^ n) + 1
    1 < g → g ^ n < n ^ m → Nat.ModEq (g ^ n) (b ^ a) (n ^ m) →
    let A := a / g
    let M := m / g
    let X := n ^ M
    let Y := b ^ A
    0 < Y → Y < X →
    (∀ p : ℕ, p.Prime → p ∣ g →
      let I := b * padicValNat p a
      let J := n * padicValNat p m
      let N := min I J
      let u := M * padicValNat p n
      let v := A * padicValNat p b
      let e := Nat.gcd g (p - 1)
      let t := e * u + (N - g * u - padicValNat p g)
      (p ∣ n ↔ p ∣ b) ∧
      ((u ≠ v ∧ N ≤ g * min u v ∧ (I = J ∨ N = g * min u v)) ∨
       (u = v ∧ A ∣ padicValNat p n ∧ M ∣ padicValNat p b ∧
        (I = J ∨ g * u ≤ N) ∧
        (p ^ t ∣ X ^ e - Y ^ e ∨ (p = 2 ∧ p ^ t ∣ X ^ e + Y ^ e)) ∧
        p ^ t < 2 * X ^ e))) →
    a ^ b - m ^ n ≠ n ^ m - b ^ a

/-- Equality in the valuation lower bound unless the inputs are tied. -/
theorem difference {p x y : ℕ} [Fact p.Prime] (hy : 0 < y) (h : y < x) :
    min (padicValNat p x) (padicValNat p y) ≤ padicValNat p (x - y) ∧
    (padicValNat p x = padicValNat p y ∨
      padicValNat p (x - y) = min (padicValNat p x) (padicValNat p y)) := by
  have hx := hy.trans h
  have hd := Nat.sub_pos_of_lt h
  have a : min (padicValNat p x) (padicValNat p y) ≤ padicValNat p (x - y) :=
    (padicValNat_dvd_iff_le hd.ne').mp (Nat.dvd_sub
      ((padicValNat_dvd_iff_le hx.ne').mpr (min_le_left _ _))
      ((padicValNat_dvd_iff_le hy.ne').mpr (min_le_right _ _)))
  have b : min (padicValNat p (x - y)) (padicValNat p y) ≤ padicValNat p x := by
    apply (padicValNat_dvd_iff_le hx.ne').mp
    have h' : p ^ min (padicValNat p (x - y)) (padicValNat p y) ∣ (x-y)+y := dvd_add
      ((padicValNat_dvd_iff_le hd.ne').mpr (min_le_left _ _))
      ((padicValNat_dvd_iff_le hy.ne').mpr (min_le_right _ _))
    rwa [Nat.sub_add_cancel h.le] at h'
  have c : min (padicValNat p x) (padicValNat p (x - y)) ≤ padicValNat p y := by
    apply (padicValNat_dvd_iff_le hy.ne').mp
    have he : x - (x - y) = y := by omega
    have h' : p ^ min (padicValNat p x) (padicValNat p (x-y)) ∣ x-(x-y) := Nat.dvd_sub
      ((padicValNat_dvd_iff_le hx.ne').mpr (min_le_left _ _))
      ((padicValNat_dvd_iff_le hd.ne').mpr (min_le_right _ _))
    rwa [he] at h'
  omega

theorem strip {p X u : ℕ} [Fact p.Prime] (hX : 0 < X) (hu : padicValNat p X = u) :
    ∃ x : ℕ, X = p ^ u * x ∧ 0 < x ∧ ¬p ∣ x := by
  obtain ⟨x, hx⟩ := (padicValNat_dvd_iff_le hX.ne').mpr hu.ge
  refine ⟨x, hx, Nat.pos_of_ne_zero ?_, ?_⟩
  · intro h
    rw [h, mul_zero] at hx
    omega
  · intro h
    have hd : p ^ (u+1) ∣ X := by
      rw [hx, pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    have := (padicValNat_dvd_iff_le hX.ne').mp hd
    omega

/-- Strip the tied valuation, apply the unit result, and restore the
common factor at the *reduced* exponent. -/
theorem tied (units : H1) {p g X Y N u : ℕ} (hp : p.Prime) (hd : p ∣ g)
    (hg : 0 < g) (hy : 0 < Y) (hxy : Y < X)
    (hu : padicValNat p X = u) (hv : padicValNat p Y = u)
    (hN : N ≤ padicValNat p (X ^ g - Y ^ g)) :
    let e := Nat.gcd g (p - 1)
    let t := e * u + (N - g * u - padicValNat p g)
    (p ^ t ∣ X ^ e - Y ^ e ∨ (p = 2 ∧ p ^ t ∣ X ^ e + Y ^ e)) ∧ p ^ t < 2 * X ^ e := by
  intro e t
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, ex, _, hx⟩ := strip (hy.trans hxy) hu
  obtain ⟨y, ey, py, hy'⟩ := strip hy hv
  have lt : y < x := by
    rw [ex, ey] at hxy
    exact lt_of_not_ge fun h => hxy.not_ge (Nat.mul_le_mul_left _ h)
  have eq : X ^ g - Y ^ g = (p ^ u) ^ g * (x ^ g - y ^ g) := by
    rw [ex, ey, mul_pow, mul_pow, Nat.mul_sub]
  have hpos := hp.pos
  rw [eq, padicValNat.mul (by positivity)
    (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left lt hg.ne')),
    padicValNat.pow, padicValNat.prime_pow] at hN
  have sub : N - g * u - padicValNat p g ≤
      padicValNat p (x ^ g - y ^ g) - padicValNat p g := by omega
  have div : p ^ t ∣ X ^ e - Y ^ e ∨ (p = 2 ∧ p ^ t ∣ X ^ e + Y ^ e) := by
    have ht : p ^ t = (p ^ u) ^ e * p ^ (N - g * u - padicValNat p g) := by
      rw [show t = e * u + (N - g * u - padicValNat p g) from rfl,
        pow_add, Nat.mul_comm e u, pow_mul]
    rw [ht, ex, ey, mul_pow, mul_pow, ← Nat.mul_sub, ← Nat.mul_add]
    rcases units p g x y hp hd hg py lt hx hy' with h | ⟨he, h⟩
    · exact Or.inl (Nat.mul_dvd_mul_left _ ((Nat.pow_dvd_pow p sub).trans h))
    · exact Or.inr ⟨he, Nat.mul_dvd_mul_left _ ((Nat.pow_dvd_pow p sub).trans h)⟩
  refine ⟨div, ?_⟩
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ hg
  have less := Nat.pow_lt_pow_left hxy he.ne'
  rcases div with h | ⟨_, h⟩
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt less) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

theorem main : H1 → H2 → OMA.R_mse_3286093_R1_H2_R1.H2 := by
  intro units excludeBad
  unfold OMA.R_mse_3286093_R1_H2_R1.H2
  intro a m n ha ham hmn hind g b hg hsize hmod heq
  have hlead : m ^ n < a ^ b := Nat.lt_pow_succ_log_self (by omega) _
  have htail : b ^ a < n ^ m := by omega
  have hb : 0 < b := Nat.succ_pos _
  have hpG : 0 < g := by omega
  let A := a / g
  let M := m / g
  let X := n ^ M
  let Y := b ^ A
  have hA : A * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a m)
  have hM : M * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right a m)
  have cop : Nat.Coprime A M := Nat.coprime_div_gcd_div_gcd hpG
  have ex : X ^ g = n ^ m := by rw [show X = n ^ M from rfl, ← pow_mul, hM]
  have ey : Y ^ g = b ^ a := by rw [show Y = b ^ A from rfl, ← pow_mul, hA]
  have hy : 0 < Y := pow_pos hb _
  have hxy : Y < X := by
    rw [← ex, ← ey] at htail
    exact lt_of_not_ge fun h => htail.not_ge (Nat.pow_le_pow_left h _)
  refine excludeBad a m n ha ham hmn hind hg hsize hmod hy hxy ?_ heq
  intro p hp hd I J N u v e t
  have : Fact p.Prime := ⟨hp⟩
  have hu : padicValNat p X = u := padicValNat.pow _ _
  have hv : padicValNat p Y = v := padicValNat.pow _ _
  have hgn : p ∣ g ^ n := dvd_pow hd (by omega)
  have both : p ∣ n ↔ p ∣ b := by
    have h := hmod.dvd_iff hgn
    exact ⟨fun hpn => hp.dvd_of_dvd_pow (h.mpr (dvd_pow hpn (by omega))),
      fun hpb => hp.dvd_of_dvd_pow (h.mp (dvd_pow hpb (by omega)))⟩
  refine ⟨both, ?_⟩
  have d1 := difference (p := p) (show 0 < m ^ n from pow_pos (by omega) n) hlead
  rw [heq, ← ex, ← ey, padicValNat.pow a b, padicValNat.pow m n] at d1
  have d2 := difference (p := p) (pow_pos hy g) (Nat.pow_lt_pow_left hxy hpG.ne')
  rw [padicValNat.pow X g, padicValNat.pow Y g, hu, hv, ← mul_min_of_nonneg _ _ (Nat.zero_le g)] at d2
  let z := padicValNat p (X ^ g - Y ^ g)
  change N ≤ z ∧ (I = J ∨ z = N) at d1
  change g * min u v ≤ z ∧ (g * u = g * v ∨ z = g * min u v) at d2
  by_cases tie : u = v
  · right
    have dvA : A ∣ padicValNat p n :=
      cop.dvd_of_dvd_mul_left (show A ∣ M * padicValNat p n from ⟨padicValNat p b, tie⟩)
    have dvM : M ∣ padicValNat p b :=
      cop.symm.dvd_of_dvd_mul_left (show M ∣ A * padicValNat p b from ⟨padicValNat p n, tie.symm⟩)
    have low : g * u ≤ z := by simpa only [← tie, min_self] using d2.1
    exact ⟨tie, dvA, dvM, d1.2.imp id (fun he => low.trans he.le),
      tied units hp hd hpG hy hxy hu (hv.trans tie.symm) d1.1⟩
  · have neq : g * u ≠ g * v := fun he => tie (Nat.eq_of_mul_eq_mul_left hpG he)
    have dz := d2.2.resolve_left neq
    exact Or.inl ⟨tie, d1.1.trans dz.le, d1.2.imp id (fun he => he.symm.trans dz)⟩

end OMA.R_mse_3286093_R1_H2_R1_H2_R1
