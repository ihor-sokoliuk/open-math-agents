import OMAReductions.R_oeis_a188672_R1_H2_R2

-- Credit: @ihor-sokoliuk

/-- Divide out the entire common factor, which must be a power of the base.
A hit on the reduced window has positive exponent because d ≥ 2 and n ≥ 1. -/
theorem OMA.solution : OMA.R_oeis_a188672_R1_H2_R2.H1 := by
  intro n r j p a hn hj hjr hp
  constructor
  · intro ha
    let g := r.gcd j
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hj
    have hgr : g ∣ r := Nat.gcd_dvd_left r j
    have hgj : g ∣ j := Nat.gcd_dvd_right r j
    have hga : g ∣ p^a := by
      rw [ha]
      exact dvd_add (dvd_mul_of_dvd_left hgr n) hgj
    obtain ⟨b,hba,hb⟩ := (Nat.dvd_prime_pow hp).mp hga
    obtain ⟨d,hd⟩ := hgr
    obtain ⟨t,ht⟩ := hgj
    have hpos : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hj : 0 < g*t)
    have hlt : t < d := (Nat.mul_lt_mul_left hg).mp (by rw [← ht,← hd]; exact hjr)
    have hco : d.Coprime t := by
      have h : Nat.gcd (g*d) (g*t) = g := by rw [← hd,← ht]
      rw [Nat.gcd_mul_left] at h
      exact Nat.eq_of_mul_eq_mul_left hg (h.trans (mul_one g).symm)
    have heq : p^(a-b) = d*n+t := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * p^(a-b) = p^a := by rw [hb,← pow_add,Nat.add_sub_of_le hba]
        _ = g * (d*n+t) := by rw [ha,hd,ht]; ring
    have he : 0 < a-b := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,pow_zero] at heq
      have := Nat.le_mul_of_pos_right d hn
      omega
    have hpn : ¬ p ∣ d := by
      intro hpd
      have hpt : p ∣ t := by
        apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hpd n)).mp
        rw [← heq]
        exact dvd_pow_self _ he.ne'
      have h := Nat.dvd_gcd hpd hpt
      rw [hco.gcd_eq_one] at h
      exact hp.ne_one (Nat.eq_one_of_dvd_one h)
    refine ⟨d,t,a-b,b,by omega,hpos,hlt,hco,hpn,he,heq,?_,?_,hb,by omega⟩
    · rw [hd,hb,mul_comm]
    · rw [ht,hb,mul_comm]
  · rintro ⟨d,t,e,b,_,_,_,_,_,_,he,hr,hj',_,ha⟩
    rw [ha,pow_add,he,hr,hj']
    ring
