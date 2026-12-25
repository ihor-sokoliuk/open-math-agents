import OMAReductions.R_oeis_a191363_R1_H1_R2_H1_R2

-- Credit: @ihor-sokoliuk
-- The geometric-sum calculation builds on
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a191363.R1.H1.R2.lean

open ArithmeticFunction

private lemma odd_geom {q : ℕ} (ho : Odd q) (e : ℕ) :
    (∑ i ∈ Finset.range e, q^i) % 2 = e % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (show Odd (q^e) from ho.pow)]
    omega

theorem OMA.solution : OMA.R_oeis_a191363_R1_H1_R2_H1_R2.H1 := by
  intro a q e ha hq hqo he hc hu
  let s := ∑ i ∈ Finset.range e, q^i
  have hs : 1 ≤ s := by
    have h : (∑ i ∈ Finset.range 1, q^i) ≤ s :=
      Finset.sum_le_sum_of_subset (Finset.range_mono he)
    simpa using h
  have hpred : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
  have hgeom := geom_sum_mul_add (q-1) e
  rw [hpred] at hgeom
  change s*(q-1)+1 = q^e at hgeom
  have hsum : s+q^e = q*s+1 := by
    nlinarith only [hgeom, congrArg (fun x => s*x) hpred]
  have hsig : sigma 1 (q^e) = s+q^e := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ]
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e), hsig] at hu
  have hdef : sigma 1 a < 2*a := by
    by_contra! h
    nlinarith only [hu, Nat.mul_le_mul_left (q^e) h, Nat.zero_le (s*sigma 1 a)]
  let d := 2*a - sigma 1 a
  have hd : d + sigma 1 a = 2*a := by unfold d; omega
  have key : q*d*s + d = 2*a*s + 2 := by
    nlinarith only [hu, congrArg (fun x => (s+q^e)*x) hd, congrArg (fun x => d*x) hsum]
  rcases lt_trichotomy (q*d) (2*a) with hlt | heq | hgt
  · right
    let g := 2*a - q*d
    have hg : 0 < g := Nat.sub_pos_of_lt hlt
    have heq : g + q*d = 2*a := by unfold g; omega
    have hds : d = g*s + 2 := by
      nlinarith only [key, congrArg (fun x => x*s) heq]
    have hcoef : 2*a = g*sigma 1 (q^e) + 2*q := by
      rw [hsig, hsum]
      nlinarith only [heq, congrArg (fun x => q*x) hds]
    have hrel : sigma 1 a = g*q^e + 2*(q-1) := by
      rw [hsig] at hcoef
      nlinarith only [hd, hcoef, hds, hpred]
    refine ⟨g, hg, hcoef, hrel, ?_⟩
    intro hev
    have ho : Odd (sigma 1 (q^e)) := by
      rw [sigma_one_apply_prime_pow hq, Nat.odd_iff, odd_geom hqo]
      obtain ⟨j, hj⟩ := hev
      omega
    have h4 : 4 ∣ g*sigma 1 (q^e) := by
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hqo
      omega
    exact ((Nat.coprime_two_left.mpr ho).pow_left 2).dvd_of_dvd_mul_right h4
  · have hd2 : d = 2 := by rw [heq] at key; omega
    rw [hd2] at heq
    have hqa : q = a := by omega
    exact (hq.coprime_iff_not_dvd.mp hc (hqa ▸ dvd_refl q)).elim
  · left
    have hd1 : d = 1 := by
      have hi := Nat.mul_le_mul_right s (show 2*a+1 ≤ q*d from hgt)
      nlinarith only [hi, key, hs, hd, hdef]
    rw [hd1, mul_one] at key hgt
    have hs1 : s = 1 := by
      nlinarith only [key, hs, Nat.mul_le_mul_right s (show 2*a+1 ≤ q from hgt)]
    rw [hs1] at key
    refine ⟨?_, by omega, by omega⟩
    by_contra! hne
    have h : (∑ i ∈ Finset.range 2, q^i) ≤ s :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    simp [Finset.sum_range_succ] at h
    have := hq.two_le
    omega
