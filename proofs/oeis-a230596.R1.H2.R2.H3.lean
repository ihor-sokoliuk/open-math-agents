import OMAReductions.R_oeis_a230596_R1_H2_R2

/-!
# A second representation for 1 + 12S²

Use the auxiliary form u²+3v² with the root 2S. The short-vector
rectangle gives a multiple of q below 4q. The multiple 2q is impossible,
and a multiple 3q can be rotated and divided to recover norm q.
The resulting conjugation preserves the required even imaginary coordinate.

The related coefficient-6 short-vector and conjugation approach occurs
in oeis-a230596.R1.H3.R1, lines 223–412. The argument below works with
coefficient 3 and uses the double argument to obtain coefficient 12.
Credit: @ihor-sokoliuk
-/

namespace OMA.A230596Twelve

lemma box_size (q : ℕ) :
    q < ((2*q).sqrt+1)*((q/2).sqrt+1) := by
  have h1 := Nat.lt_succ_sqrt' (2*q)
  have h2 := Nat.lt_succ_sqrt' (q/2)
  rw [Nat.succ_eq_add_one] at h2
  have h3 : q < 2*((q/2).sqrt+1)^2 := by omega
  have hp := Nat.mul_lt_mul_of_lt_of_lt h1 h3
  simp only [Nat.succ_eq_add_one] at hp
  by_contra! h
  nlinarith only [hp, Nat.pow_le_pow_left h 2]

lemma diff_bound {m : ℕ} (x y : Fin (m.sqrt + 1)) :
    ((x.val : ℤ)-y.val)^2 ≤ (m : ℤ) := by
  have h1 : x.val ≤ m.sqrt := by omega
  have h2 : y.val ≤ m.sqrt := by omega
  have hb : ((x.val : ℤ)-y.val).natAbs ≤ (m.sqrt : ℤ).natAbs := by omega
  exact (Int.natAbs_le_iff_sq_le.mp hb).trans (by exact_mod_cast Nat.sqrt_le' m)

lemma short_vector (q S : ℕ) (hq : 0 < q) :
    ∃ u v : ℤ, (q : ℤ) ∣ v - 2*S*u ∧
      0 < u^2+3*v^2 ∧ u^2+3*v^2 < 4*(q : ℤ) := by
  let : NeZero q := ⟨hq.ne'⟩
  let f := fun x : Fin ((2*q).sqrt+1) × Fin ((q/2).sqrt+1) =>
    (x.2.val : ZMod q) - 2*S*x.1.val
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact box_size q)
  let u := (x.1.val : ℤ)-y.1.val
  let v := (x.2.val : ℤ)-y.2.val
  refine ⟨u,v,?_,?_,?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    unfold u v
    push_cast
    unfold f at he
    linear_combination he
  · have h : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! h
      apply hne
      apply Prod.ext <;> apply Fin.ext <;> unfold u v at h <;> omega
    rcases h with hu | hv
    · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg u]
  · have hu : u^2 ≤ ((2*q : ℕ) : ℤ) := diff_bound x.1 y.1
    have hv : v^2 ≤ ((q/2 : ℕ) : ℤ) := diff_bound x.2 y.2
    omega

lemma cancels_three {q S w : ℤ} (h : q ∣ 1+12*S^2) (hd : q ∣ 3*w) : q ∣ w := by
  have h1 := dvd_mul_of_dvd_left h w
  have h2 := dvd_mul_of_dvd_left hd (4*S^2)
  rw [show w = (1+12*S^2)*w - (3*w)*(4*S^2) by ring]
  exact dvd_sub h1 h2

lemma root_other {q S u v : ℤ} (h : q ∣ 1+12*S^2) (hr : q ∣ v-2*S*u) :
    q ∣ u+6*S*v := by
  rw [show u+6*S*v = (1+12*S^2)*u + (v-2*S*u)*(6*S) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h u) (dvd_mul_of_dvd_left hr (6*S))

lemma sq_mod_four (u : ℤ) : u^2%4 = 0 ∨ u^2%4 = 1 := by
  rw [sq, Int.mul_emod]
  have h := Int.emod_nonneg u (by decide : (4:ℤ) ≠ 0)
  have hh := Int.emod_lt_of_pos u (by decide : (0:ℤ)<4)
  interval_cases u%4 <;> norm_num

lemma factor (q S : ℕ) (hq : 0 < q) (h : (q : ℤ) ∣ 1+12*(S : ℤ)^2) :
    ∃ u v : ℤ, u^2+3*v^2 = q ∧ (q : ℤ) ∣ v-2*S*u := by
  obtain ⟨u,v,hr,hlo,hhi⟩ := short_vector q S hq
  have ho := root_other h hr
  have hd : (q : ℤ) ∣ u^2+3*v^2 := by
    rw [show u^2+3*v^2 = (u+6*S*v)*u + (v-2*S*u)*(3*v) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ho u) (dvd_mul_of_dvd_left hr (3*v))
  obtain ⟨k,hk⟩ := hd
  have hkpos : 0 < k := pos_of_mul_pos_right (hk ▸ hlo : 0 < (q : ℤ)*k) (by positivity)
  have hklt : k < 4 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < (q : ℤ) by positivity)).mp
    linarith
  interval_cases k
  · exact ⟨u,v,by linarith,hr⟩
  · have hodd : (q : ℤ) % 2 = 1 := by
      by_contra he
      have heven : (2:ℤ) ∣ q := by omega
      have := heven.trans h
      omega
    have hu := sq_mod_four u
    have hv := sq_mod_four v
    omega
  · have hd3 : (3:ℤ) ∣ u := by
      apply (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow (n:=2)
      omega
    obtain ⟨w,hw⟩ := hd3
    subst u
    refine ⟨v,-w,by nlinarith,?_⟩
    apply cancels_three h
    rw [show 3*(-w-2*S*v) = -(3*w+6*S*v) by ring]
    exact dvd_neg.mpr ho


lemma nontrivial {q S u v a : ℤ} (hq : 1 < q) (hproper : q < 1+12*S^2)
    (h : q ∣ 1+12*S^2) (hn : u^2+3*v^2 = q) (hr : q ∣ v-2*S*u)
    (ha : u^2-3*v^2+12*S*u*v = q*a) : 1 < a.natAbs := by
  have ho := root_other h hr
  have hsq : ¬ q^2 ∣ q := by
    intro hd
    have hh := Int.le_of_dvd (by omega : 0 < q) hd
    nlinarith
  have hu : u ≠ 0 := by
    intro e
    subst u
    simp at hr
    apply hsq
    conv_rhs => rw [← hn]
    simpa using dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hr 2) (3:ℤ)
  have hv : v ≠ 0 := by
    intro e
    subst v
    simp at ho
    apply hsq
    conv_rhs => rw [← hn]
    simpa using pow_dvd_pow_of_dvd ho 2
  have hap : a ≠ 1 := by
    intro e
    rw [e] at ha
    have he : v*(v-2*S*u) = 0 := by nlinarith
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hv)
    have hqeq : q = (1+12*S^2)*u^2 := by rw [← hn,hx]; ring
    have hge : 1 ≤ u^2 := by have := sq_pos_of_ne_zero hu; omega
    have hle := le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 1+12*S^2) hge
    omega
  have ham : a ≠ -1 := by
    intro e
    rw [e] at ha
    have he : u*(u+6*S*v) = 0 := by nlinarith
    have hx := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left hu)
    have hqeq : q = (1+12*S^2)*(3*v^2) := by rw [← hn,hx]; ring
    have hge : 1 ≤ 3*v^2 := by have := sq_pos_of_ne_zero hv; omega
    have hle := le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 1+12*S^2) hge
    omega
  have haz : a ≠ 0 := by
    intro e
    rw [e,mul_zero] at ha
    have hn' : q = 6*v^2-12*S*u*v := by linarith
    have hd2 : (2:ℤ) ∣ q := by rw [hn']; exact ⟨3*v^2-6*S*u*v,by ring⟩
    have := hd2.trans h
    omega
  omega

lemma flip {q S u v : ℤ} (hq : 1 < q) (hproper : q < 1+12*S^2)
    (h : q ∣ 1+12*S^2) (hn : u^2+3*v^2 = q) (hr : q ∣ v-2*S*u) :
    ∃ a b : ℤ, 1 < a.natAbs ∧ a^2+12*b^2 = 1+12*S^2 := by
  have ho := root_other h hr
  have hA : q ∣ u^2-3*v^2+12*S*u*v := by
    rw [show u^2-3*v^2+12*S*u*v = (u+6*S*v)*u - (v-2*S*u)*(3*v) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ho u) (dvd_mul_of_dvd_left hr (3*v))
  have hB : q ∣ S*(u^2-3*v^2)-u*v := by
    let w := S*(u^2-3*v^2)-u*v
    have hw : q ∣ 2*w := by
      rw [show 2*w = -((v-2*S*u)*u + (u+6*S*v)*v) by unfold w; ring]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hr u) (dvd_mul_of_dvd_left ho v))
    change q ∣ w
    rw [show w = (1+12*S^2)*w - 2*w*(6*S^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left h w) (dvd_mul_of_dvd_left hw (6*S^2))
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  refine ⟨a,b,nontrivial hq hproper h hn hr ha,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (show q ≠ 0 by omega))
  calc
    q^2*(a^2+12*b^2) = (q*a)^2+12*(q*b)^2 := by ring
    _ = (u^2+3*v^2)^2*(1+12*S^2) := by rw [← ha,← hb]; ring
    _ = _ := by rw [hn]

end OMA.A230596Twelve

open OMA.A230596Twelve

theorem OMA.solution : OMA.R_oeis_a230596_R1_H2_R2.H3 := by
  intro S hS hc
  let N := 1+12*S^2
  let q := N.minFac
  have hn : 2 ≤ N := by unfold N; nlinarith
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hl : q < N := (Nat.not_prime_iff_minFac_lt hn).mp hc
  have hd : (q : ℤ) ∣ 1+12*(S : ℤ)^2 := by
    exact_mod_cast (Nat.minFac_dvd N)
  obtain ⟨u,v,huv,hroot⟩ := factor q S hp.pos hd
  have hlt : (q : ℤ) < 1+12*(S : ℤ)^2 := by exact_mod_cast hl
  obtain ⟨a,b,ha,he⟩ := flip (by exact_mod_cast hp.one_lt) hlt hd huv hroot
  refine ⟨a.natAbs,b.natAbs,ha,?_⟩
  zify
  simpa only [Int.natCast_natAbs, sq_abs] using he
