import OMAReductions.R_oeis_a027854_R1_H2_R1

/-!
# Least-factor decomposition

Use the parent reduction's Corneth.shift_prod on a prime followed by the full
factor list of the cofactor. Increasing each member of a nonempty list of
primes strictly increases the product.
-/
-- Credit: @ihor-sokoliuk

open OMA.S_oeis_a027854 (shift successorPrime)

theorem OMA.factor_list_growth (l : List ℕ) (hp : ∀ q ∈ l, Nat.Prime q) :
    0 < l.prod ∧ l.prod ≤ (l.map successorPrime).prod ∧
      (l ≠ [] → l.prod < (l.map successorPrime).prod) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h := hp p (by simp)
    obtain ⟨hl, hle, _⟩ := ih (fun q hq => hp q (by simp [hq]))
    have hgt := (Corneth.successor_spec h.pos).2.1
    have hlt := (Nat.mul_lt_mul_of_pos_right hgt hl).trans_le
      (Nat.mul_le_mul_left (successorPrime p) hle)
    exact ⟨Nat.mul_pos h.pos hl, hlt.le, fun _ => hlt⟩

theorem OMA.solution : OMA.R_oeis_a027854_R1_H2_R1.H3 := by
  intro c hc hcomp
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime hc.ne'
  obtain ⟨v, hv⟩ := Nat.minFac_dvd c
  change c = p * v at hv
  have hlt : p < c := (Nat.not_prime_iff_minFac_lt hc).mp hcomp
  have hv1 : 1 < v := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p h
    rw [mul_one] at hh
    omega
  have hpv : p ≤ v := Nat.minFac_le_of_dvd hv1 (by rw [hv]; exact dvd_mul_left _ _ : v ∣ c)
  refine ⟨p, v, hp, hpv, hv, ?_, ?_⟩
  · let l := v.primeFactorsList
    have hl : l.prod = v := Nat.prod_primeFactorsList (by omega)
    have hne : l ≠ [] := by intro h; rw [h, List.prod_nil] at hl; omega
    have hall (q) (hq : q ∈ l) : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have ht := (OMA.factor_list_growth l hall).2.2 hne
    rw [hl] at ht
    have hshift := Corneth.shift_prod (p :: l) (by
      intro q hq
      rcases List.mem_cons.mp hq with he | he
      · exact he ▸ hp
      · exact hall q he)
    rw [List.prod_cons, hl, List.map_cons, List.prod_cons] at hshift
    rw [hv, hshift]
    exact Nat.mul_le_mul (Corneth.successor_spec hp.pos).2.1 ht
  · by_cases h : v.Prime
    · exact Or.inl h
    have hd : v.minFac ∣ c := (Nat.minFac_dvd v).trans (by rw [hv]; exact dvd_mul_left _ _)
    have hle : p ≤ v.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hv1.ne').two_le hd
    exact Or.inr ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h))
