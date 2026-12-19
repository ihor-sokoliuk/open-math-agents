import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
# A subset-sum obstruction for primitive odd weird multiples of 2055966525

The eight smallest selected divisors give a central interval of subset sums.
A short sequence of further divisors forces a maximal such interval to expand,
first on the fixed core and then after scaling by successive factors.
The excess is smaller than the interval endpoint by deficiency of n/3.
Congruences rule out the five small gaps in the initial interval.
-/

-- Credit: @ihor-sokoliuk

namespace Core470

open Finset

/-- The initial eight divisors cover a central interval with only five small exceptions. -/
def seed : Finset ℕ := {1, 3, 5, 9, 15, 25, 41, 43}

set_option maxHeartbeats 4000000 in
theorem seed_reps (k : ℕ) (hk : k ≤ 105) (h : k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 11 ∧ k ≠ 22 ∧ k ≠ 36) :
    ∃ t ⊆ seed, ∑ d ∈ t, d = k := by
  have H : ∀ i : Fin 106, i.val ≠ 2 → i.val ≠ 7 → i.val ≠ 11 → i.val ≠ 22 → i.val ≠ 36 →
      ∃ t ∈ seed.powerset, ∑ d ∈ t, d = i.val := by decide +kernel
  obtain ⟨t, ht, ht'⟩ := H ⟨k, by omega⟩ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  exact ⟨t, mem_powerset.mp ht, ht'⟩

/-- Descending divisors with each entry controlled by the preceding smaller terms. -/
def valid : List ℕ → Bool
  | [] => true
  | a :: l => decide (a ∣ 2055966525 ∧ a < 2055966525 ∧ a ∉ l ∧
      (a ≤ 68 ∨ a + 74 ≤ l.sum)) && valid l

def chain : List ℕ :=
  [228440725, 137064435, 82238661, 50145525, 28957275, 16715175, 10029105, 5791455,
   3343035, 2005821, 1166175, 706275, 396675, 235425, 141255, 79335, 47085, 28251,
   16425, 9675, 5475, 3285, 1935, 1095, 657, 387, 225, 129, 75, 45, 43, 41, 25]

theorem valid_chain : valid chain = true ∧ chain.sum = 567571205 := by decide +kernel

theorem list_mass {s : Finset ℕ} {v : ℕ} (hv : 0 < v) {l : List ℕ} (hl : l.Nodup)
    (hin : ∀ a ∈ l, a * v ∈ s) : l.sum * v ≤ ∑ d ∈ s, d := by
  have sub : l.toFinset.image (fun a => a * v) ⊆ s := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    exact hin a (List.mem_toFinset.mp ha)
  have hh := sum_le_sum_of_subset sub (f := fun d => d)
  rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hv h),
    ← sum_mul, List.sum_toFinset _ hl] at hh
  simpa using hh

/-- A set closed under all admissible insertions absorbs every scaled entry. -/
theorem absorb {n v : ℕ} {s : Finset ℕ} (hv : 0 < v) (hd : 2055966525 * v ∣ n)
    (hn : 0 < n) (hbase : 68 * v + 74 ≤ ∑ d ∈ s, d)
    (hc : ∀ a ∈ n.properDivisors, a + 74 ≤ ∑ d ∈ s, d → a ∈ s)
    (l : List ℕ) (hl : valid l = true) : l.Nodup ∧ ∀ a ∈ l, a * v ∈ s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨ha, hlt, hnot, hstep⟩, hvalid⟩ := hl
    obtain ⟨hnd, hin⟩ := ih hvalid
    refine ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · apply hc
      · exact Nat.mem_properDivisors.mpr ⟨(Nat.mul_dvd_mul_right ha v).trans hd,
          (Nat.mul_lt_mul_of_pos_right hlt hv).trans_le (Nat.le_of_dvd hn hd)⟩
      · rcases hstep with hs | hs
        · exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right v hs) 74) hbase
        · have h1 := Nat.mul_le_mul_right v hs
          rw [Nat.add_mul] at h1
          have h2 := list_mass hv hnd hin
          omega
    · exact hin b hb

theorem boost {n v : ℕ} {s : Finset ℕ} (hv : 0 < v) (hd : 2055966525 * v ∣ n)
    (hn : 0 < n) (hbase : 68 * v + 74 ≤ ∑ d ∈ s, d)
    (hc : ∀ a ∈ n.properDivisors, a + 74 ≤ ∑ d ∈ s, d → a ∈ s) :
    567571205 * v ≤ ∑ d ∈ s, d := by
  obtain ⟨hnd, hin⟩ := absorb hv hd hn hbase hc chain valid_chain.1
  rw [← valid_chain.2]
  exact list_mass hv hnd hin

theorem propagate {n v : ℕ} {s : Finset ℕ}
    (hn : 0 < n) (hc : ∀ a ∈ n.properDivisors, a + 74 ≤ ∑ d ∈ s, d → a ∈ s)
    (l : List ℕ) (hl : ∀ a ∈ l, 0 < a ∧ a ≤ 1200000)
    (hv : 0 < v) (hbase : 68 * v + 74 ≤ ∑ d ∈ s, d)
    (he : n = 2055966525 * v * l.prod) : n ≤ 4 * ∑ d ∈ s, d := by
  induction l generalizing v with
  | nil =>
    simp only [List.prod_nil, mul_one] at he
    have h := boost hv (dvd_of_eq he.symm) hn hbase hc
    omega
  | cons a l ih =>
    obtain ⟨ha, hA⟩ := hl a (by simp)
    have h := boost hv (show 2055966525 * v ∣ n from ⟨_, he⟩) hn hbase hc
    refine ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) (Nat.mul_pos hv ha) ?_ ?_
    · have hh := Nat.mul_le_mul_left v hA
      rw [Nat.mul_comm v 1200000] at hh
      omega
    · rw [he, List.prod_cons]
      ring

def rich (s : Finset ℕ) : Prop := 142 ≤ ∑ d ∈ s, d ∧
  ∀ k : ℕ, 37 ≤ k → k + 37 ≤ ∑ d ∈ s, d → ∃ t ⊆ s, ∑ d ∈ t, d = k

theorem extend {s : Finset ℕ} {a : ℕ} (hs : rich s) (ha : a ∉ s)
    (h : a + 74 ≤ ∑ d ∈ s, d) : rich (insert a s) := by
  obtain ⟨hsum, hrep⟩ := hs
  unfold rich
  rw [sum_insert ha]
  refine ⟨by omega, ?_⟩
  intro k hk htop
  by_cases hc : k + 37 ≤ ∑ d ∈ s, d
  · obtain ⟨t, ht, he⟩ := hrep k hk hc
    exact ⟨t, ht.trans (subset_insert _ _), he⟩
  · obtain ⟨t, ht, he⟩ := hrep (k-a) (by omega) (by omega)
    refine ⟨insert a t, insert_subset_insert a ht, ?_⟩
    rw [sum_insert (fun hm => ha (ht hm)), he]
    omega

theorem cover {n : ℕ} (hn : 0 < n) (l : List ℕ)
    (hl : ∀ a ∈ l, 0 < a ∧ a ≤ 1200000) (he : n = 2055966525 * l.prod)
    (k : ℕ) (hk : 6*k < n) (hex : k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 11 ∧ k ≠ 22 ∧ k ≠ 36) :
    ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = k := by
  have hd : 2055966525 ∣ n := ⟨_, he⟩
  have hlarge := Nat.le_of_dvd hn hd
  have hsub : seed ⊆ n.properDivisors := by
    intro d hm
    have H : ∀ a ∈ seed, a ∣ 2055966525 ∧ a < 2055966525 := by decide +kernel
    exact Nat.mem_properDivisors.mpr ⟨(H d hm).1.trans hd, (H d hm).2.trans_le hlarge⟩
  by_cases hsmall : k ≤ 105
  · obtain ⟨t, ht, heq⟩ := seed_reps k hsmall hex
    exact ⟨t, ht.trans hsub, heq⟩
  classical
  let F := n.properDivisors.powerset.filter rich
  have hseed : seed ∈ F := by
    have hsum : ∑ d ∈ seed, d = 142 := by decide +kernel
    refine mem_filter.mpr ⟨mem_powerset.mpr hsub, le_of_eq hsum.symm, ?_⟩
    intro j hj hj'
    exact seed_reps j (by omega) (by omega)
  obtain ⟨s, hs, hmax⟩ := F.exists_max_image (fun u => ∑ d ∈ u, d) ⟨seed, hseed⟩
  obtain ⟨hs', hr⟩ := mem_filter.mp hs
  have hss := mem_powerset.mp hs'
  have hc : ∀ a ∈ n.properDivisors, a + 74 ≤ ∑ d ∈ s, d → a ∈ s := by
    intro a ha h
    by_contra hnot
    have hi : insert a s ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ha hss), extend hr hnot h⟩
    have hh := hmax _ hi
    rw [sum_insert hnot] at hh
    have hp := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp ha).1 hn
    omega
  have hw := propagate hn hc l hl (by decide : 0 < 1) hr.1 (by simpa using he)
  obtain ⟨t, ht, ht'⟩ := hr.2 k (by omega) (by omega)
  exact ⟨t, ht.trans hss, ht'⟩

/-- Remove a coprime, fixed divisor to obtain a congruence on the divisor sum. -/
theorem sigma_factor {n c b r u : ℕ} (he : n = c * (b * r))
    (hb : c.Coprime b) (hr : c.Coprime r) (hu : ∑ d ∈ c.divisors, d = u) :
    u ∣ ∑ d ∈ n.divisors, d := by
  rw [he, (hb.mul_right hr).sum_divisors_mul, hu]
  exact dvd_mul_right _ _

theorem sigma_square {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ 2).divisors, d = 1 + p + p ^ 2 := by
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [sum_range_succ]

theorem sigmul {a b s t : ℕ} (hc : Nat.Coprime a b)
    (ha : ∑ d ∈ a.divisors, d = s) (hb : ∑ d ∈ b.divisors, d = t) :
    ∑ d ∈ (a*b).divisors, d = s*t := by
  rw [hc.sum_divisors_mul, ha, hb]

theorem sigma_big : ∑ d ∈ Nat.divisors 5984918554275, d = 11559805117432 := by
  have H1 := sigmul (by decide : Nat.Coprime 9 25)
    (by decide +kernel : ∑ d ∈ Nat.divisors 9, d = 13)
    (by decide +kernel : ∑ d ∈ Nat.divisors 25, d = 31)
  have H2 := sigmul (by decide : Nat.Coprime (41^2) 43)
    (sigma_square (by decide : Nat.Prime 41))
    (by decide +kernel : ∑ d ∈ Nat.divisors 43, d = 44)
  have H3 := sigmul (by decide : Nat.Coprime (71^2) 73)
    (sigma_square (by decide : Nat.Prime 71))
    (by decide +kernel : ∑ d ∈ Nat.divisors 73, d = 74)
  have H4 := sigmul (by decide : Nat.Coprime (9*25) (41^2*43)) H1 H2
  have hx := sigmul (by decide : Nat.Coprime (9*25*(41^2*43)) (71^2*73)) H4 H3
  rw [show 9*25*(41^2*43)*(71^2*73) = (5984918554275 : ℕ) by decide] at hx
  exact hx

theorem gap {b a T : ℕ} (q : ℕ) (h₁ : b*q < a) (h₂ : a+400000000 < b*(q+1))
    (ht : T < 200000000) (hd : b ∣ 2*T + a) : False := by
  obtain ⟨z, hz⟩ := hd
  rcases le_or_gt z q with h | h
  · have := Nat.mul_le_mul_left b h
    omega
  · have := Nat.mul_le_mul_left b (show q+1 ≤ z by omega)
    omega

set_option maxHeartbeats 1000000 in
theorem small_exclude {n D T k : ℕ}
    (he : n = 2055966525 * (D * T)) (ho : Odd n) (hD : D < 13500)
    (hu : ¬ 2 ∣ D) (hv : ¬ 3 ∣ D)
    (hcop : Nat.Coprime 5984918554275 T) (hlim : n < 10^21)
    (hs : ∑ d ∈ n.divisors, d = 2*n + k) :
    k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 11 ∧ k ≠ 22 ∧ k ≠ 36 := by
  by_cases hexc : D = 2911
  · subst D
    have he' : n = 5984918554275 * T := by rw [he]; ring
    have ht : T < 200000000 := by omega
    have hh : 11559805117432 ∣ 2 * (5984918554275 * T) + k := by
      rw [← he', ← hs, he', hcop.sum_divisors_mul, sigma_big]
      exact dvd_mul_right _ _
    have hmod : 11559805117432 ∣ 2*T + 5558367457259*k := by
      have h1 := dvd_mul_of_dvd_right hh 5558367457259
      rw [show 5558367457259 * (2 * (5984918554275 * T) + k) =
        11559805117432 * (5755525493464*T) + (2*T + 5558367457259*k) by ring] at h1
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact gap 0 (by decide) (by decide) ht hmod
    · rintro rfl
      exact gap 3 (by decide) (by decide) ht hmod
    · rintro rfl
      exact gap 5 (by decide) (by decide) ht hmod
    · rintro rfl
      exact gap 10 (by decide) (by decide) ht hmod
    · rintro rfl
      exact gap 17 (by decide) (by decide) ht hmod
  have h12 : 12 ∣ ∑ d ∈ n.divisors, d := by
    by_cases h71 : 71 ∣ D
    · have h41 : ¬41 ∣ D := by
        intro h
        have hdiv : 2911 ∣ D := (by decide : Nat.Coprime 41 71).mul_dvd_of_dvd_of_dvd h h71
        obtain ⟨z, hz⟩ := hdiv
        clear * - hz hD hu hv hexc
        have hz' : z ≤ 4 := by omega
        subst D
        interval_cases z <;> first | exact hu (by decide) | exact hv (by decide) | exact hexc rfl
      have ha := (by decide : Nat.Prime 41).coprime_iff_not_dvd.mpr h41
      by_cases h43 : 43 ∣ D
      · have h73 : ¬73 ∣ D := by
          intro h
          have hdiv : 3053 ∣ D := (by decide : Nat.Coprime 43 71).mul_dvd_of_dvd_of_dvd h43 h71
          have hdiv' : 222869 ∣ D := (by decide : Nat.Coprime 3053 73).mul_dvd_of_dvd_of_dvd hdiv h
          have hpos : 0 < D := Nat.pos_of_ne_zero (fun hzero => hu (hzero.symm ▸ dvd_zero _))
          exact (Nat.not_lt_of_ge (Nat.le_of_dvd hpos hdiv')) (lt_trans hD (by decide))
        have hb := (by decide : Nat.Prime 73).coprime_iff_not_dvd.mpr h73
        have hh : Nat.Coprime (41*73) (D*T) :=
          (ha.mul_left hb).mul_right (Nat.Coprime.of_dvd_left (by decide) hcop)
        apply dvd_trans (by decide : 12 ∣ 42*74)
        exact sigma_factor (c:=41*73) (b:=686925) (by rw [he]; ring) (by decide) hh
          (by rw [(by decide : Nat.Coprime 41 73).sum_divisors_mul]; decide +kernel)
      · have hb := (by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr h43
        have hh : Nat.Coprime (41*43) (D*T) :=
          (ha.mul_left hb).mul_right (Nat.Coprime.of_dvd_left (by decide) hcop)
        apply dvd_trans (by decide : 12 ∣ 42*44)
        exact sigma_factor (c:=41*43) (b:=1166175) (by rw [he]; ring) (by decide) hh
          (by rw [(by decide : Nat.Coprime 41 43).sum_divisors_mul]; decide +kernel)
    · have hh : Nat.Coprime 71 (D*T) :=
        ((by decide : Nat.Prime 71).coprime_iff_not_dvd.mpr h71).mul_right
          (Nat.Coprime.of_dvd_left (by decide) hcop)
      exact dvd_trans (by decide : 12 ∣ 72)
        (sigma_factor (c:=71) (b:=28957275) (by rw [he]; ring) (by decide) hh (by decide +kernel))
  have h3 : 3 ∣ n := by rw [he]; exact dvd_mul_of_dvd_left (by decide) _
  rw [hs] at h12
  have hk : 3 ∣ k := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3 2)).mp
    (dvd_trans (by decide : 3 ∣ 12) h12)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact (by decide : ¬ 3 ∣ 2) hk
  · rintro rfl; exact (by decide : ¬ 3 ∣ 7) hk
  · rintro rfl; exact (by decide : ¬ 3 ∣ 11) hk
  · rintro rfl; exact (by decide : ¬ 3 ∣ 22) hk
  · rintro rfl
    have hh : 2*2 ∣ 2*n := (Nat.dvd_add_left (by decide : 2*2 ∣ 36)).mp
      (dvd_trans (by decide : 2*2 ∣ 12) h12)
    exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr ho))
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hh)

/-- At a primitive abundant n with 3-adic order two, the excess is below n/6. -/
theorem excess_bound {n m k : ℕ} (hn : 0 < n) (he : n = 9*m)
    (hcop : Nat.Coprime 3 m) (hs : ∑ d ∈ n.divisors, d = 2*n + k)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) : 6*k < n := by
  have hd : 3*m ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨3, by rw [he]; ring⟩, by omega⟩
  have hdef := hprim _ hd
  unfold Nat.Deficient at hdef
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=3*m)
  rw [hcop.sum_divisors_mul, (by decide : ∑ d ∈ Nat.divisors 3, d = 4)] at h
  have hcop' : Nat.Coprime 9 m := hcop.pow_left 2
  rw [he, hcop'.sum_divisors_mul, (by decide : ∑ d ∈ Nat.divisors 9, d = 13)] at hs
  omega

theorem close_core {n D T : ℕ} (he : n = 2055966525 * (D*T))
    (hD : D < 13500) (hu : ¬ 2 ∣ D) (hv : ¬ 3 ∣ D) (ho : Odd n)
    (hcop : Nat.Coprime 5984918554275 T)
    (l : List ℕ) (hl : ∀ a ∈ l, 0 < a ∧ a ≤ 1200000) (hp : D*T = l.prod)
    (hlim : n < 10^21) (hw : n.Weird) (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  have hn := hw.1.pos
  let k := (∑ d ∈ n.properDivisors, d) - n
  have hab := hw.1
  unfold Nat.Abundant at hab
  have hs : ∑ d ∈ n.divisors, d = 2*n + k := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hco : Nat.Coprime 3 (228440725 * (D*T)) := Nat.Coprime.mul_right (by decide)
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hv).mul_right
      (Nat.Coprime.of_dvd_left (by decide) hcop))
  have hk := excess_bound hn (m:=228440725 * (D*T)) (by rw [he]; ring) hco hs hprim
  have hex := small_exclude he ho hD hu hv hcop hlim hs
  obtain ⟨t, ht, ht'⟩ := cover hn l hl (by rw [he, hp]) k hk hex
  apply hw.2
  refine ⟨hn, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hsum := sum_sdiff ht (f:=fun d => d)
  omega

theorem tail_coprime {p : ℕ} (h : Nat.Prime p) (hp : 75 ≤ p) :
    Nat.Coprime 5984918554275 p := by
  have h3 := (Nat.coprime_of_lt_prime (by decide : 3 ≠ 0) (by omega) h).symm
  have h5 := (Nat.coprime_of_lt_prime (by decide : 5 ≠ 0) (by omega) h).symm
  have h41 := (Nat.coprime_of_lt_prime (by decide : 41 ≠ 0) (by omega) h).symm
  have h43 := (Nat.coprime_of_lt_prime (by decide : 43 ≠ 0) (by omega) h).symm
  have h71 := (Nat.coprime_of_lt_prime (by decide : 71 ≠ 0) (by omega) h).symm
  have h73 := (Nat.coprime_of_lt_prime (by decide : 73 ≠ 0) (by omega) h).symm
  exact (((h3.pow_left 2).mul_left (h5.pow_left 2)).mul_left
    ((h41.pow_left 2).mul_left h43)).mul_left ((h71.pow_left 2).mul_left h73)

theorem tail_bounds {n D p q r s : ℕ} (he : n = 2055966525 * (D*(p*q*r*s)))
    (hD : 0 < D) (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hlim : n < 10^21) : D < 13500 ∧ s ≤ 1200000 := by
  have h1 := Nat.mul_le_mul hp (by omega : 77 ≤ q)
  have h2 := Nat.mul_le_mul h1 (by omega : 79 ≤ r)
  have h3 := Nat.mul_le_mul h2 (by omega : 81 ≤ s)
  have h4 := Nat.mul_le_mul_left D h3
  have h5 := Nat.mul_le_mul (show 1 ≤ D from hD) (Nat.mul_le_mul_right s h2)
  rw [Nat.mul_comm D (75*77*79*81)] at h4
  omega

set_option maxHeartbeats 700000 in
theorem ten {p q r s b c d e f g i j k : ℕ}
    (hp : 75 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (os : Odd s)
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hg : 0 < g) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    let n := 3^2 * (5^b * (41^c * (43^d * (71^e * (73^f * (p^g * (q^i * (r^j * s^k))))))))
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g from hg)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
  intro n hlim hw hprim
  let D := 5^b * 41^c * 43^d * 71^e * 73^f * p^g * q^i * r^j * s^k
  have H : n = 2055966525 * (D*(p*q*r*s)) := by
    unfold n D
    simp only [pow_add, pow_one]
    ring
  have hco : Nat.Coprime 6 D := by
    unfold D
    repeat' apply Nat.Coprime.mul_right
    all_goals apply Nat.Coprime.pow_right
    all_goals first
      | decide
      | exact (Nat.coprime_of_lt_prime (by decide) (by omega) pp).symm
      | exact (Nat.coprime_of_lt_prime (by decide) (by omega) pq).symm
      | exact (Nat.coprime_of_lt_prime (by decide) (by omega) pr).symm
      | exact (Nat.coprime_of_lt_prime (by decide) (by omega) ps).symm
  have hu := Nat.Coprime.of_dvd_left (by decide : 2 ∣ 6) hco
  have hv := Nat.Coprime.of_dvd_left (by decide : 3 ∣ 6) hco
  have hT : Nat.Coprime 5984918554275 (p*q*r*s) :=
    (((tail_coprime pp hp).mul_right (tail_coprime pq (by omega))).mul_right
      (tail_coprime pr (by omega))).mul_right (tail_coprime ps (by omega))
  have hn : Odd n := by
    rw [H]
    exact (by decide : Odd 2055966525).mul
      ((Nat.coprime_two_left.mp hu).mul (((op.mul oq).mul orr).mul os))
  have hD : 0 < D := by
    have := pp.pos
    have := pq.pos
    have := pr.pos
    have := ps.pos
    unfold D
    positivity
  obtain ⟨hbound, htop⟩ := tail_bounds H hD hp hq hr hs hlim
  refine close_core H hbound (Nat.prime_two.coprime_iff_not_dvd.mp hu)
    (Nat.prime_three.coprime_iff_not_dvd.mp hv) hn hT [D,p,q,r,s] ?_ ?_ hlim hw hprim
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega
  · simp [Nat.mul_assoc]

end Core470

open Core470

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro xs ys hdata _
  obtain ⟨hx, hy, hlen⟩ := hdata
  obtain ⟨⟨x₃,a⟩, xs1, h3, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨x₅,b⟩, xs2, h5, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨⟨x₄₁,c⟩, xs3, h41, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  obtain ⟨⟨x₄₃,d⟩, xs4, h43, hx4, rfl⟩ := List.forall₂_cons_left_iff.mp hx3
  obtain ⟨⟨x₇₁,e⟩, xs5, h71, hx5, rfl⟩ := List.forall₂_cons_left_iff.mp hx4
  obtain ⟨⟨x₇₃,f⟩, xs6, h73, hx6, rfl⟩ := List.forall₂_cons_left_iff.mp hx5
  have hnil := List.forall₂_nil_left_iff.mp hx6
  subst xs6
  dsimp only at h3 h5 h41 h43 h71 h73
  obtain ⟨_, rfl, _, h3⟩ := h3
  have heqa : 2 = a := h3 rfl
  subst a
  obtain ⟨_, rfl, hb, _⟩ := h5
  obtain ⟨_, rfl, hc, _⟩ := h41
  obtain ⟨_, rfl, hd, _⟩ := h43
  obtain ⟨_, rfl, he, _⟩ := h71
  obtain ⟨_, rfl, hf, _⟩ := h73
  obtain ⟨⟨p,g⟩, ys1, rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro h; simp [h] at hlen)
  obtain ⟨⟨q,i⟩, ys2, rfl⟩ := List.exists_cons_of_ne_nil (show ys1 ≠ [] by
    intro h; simp [h] at hlen)
  obtain ⟨⟨r,j⟩, ys3, rfl⟩ := List.exists_cons_of_ne_nil (show ys2 ≠ [] by
    intro h; simp [h] at hlen)
  obtain ⟨⟨s,k⟩, ys4, rfl⟩ := List.exists_cons_of_ne_nil (show ys3 ≠ [] by
    intro h; simp [h] at hlen)
  simp at hlen
  subst ys4
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp, _, pp, op, hg, hq, _, pq, oq, hi, hr, _, pr, orr, hj, hs, _, ps, os, hk, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  intro hlim hw hprim
  exact ten hp hq hr hs pp pq pr ps op oq orr os hb hc hd he hf hg hi hj hk hlim hw hprim

