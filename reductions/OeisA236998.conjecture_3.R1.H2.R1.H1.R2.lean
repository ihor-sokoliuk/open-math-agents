import OMAReductions.R_OeisA236998_conjecture_3_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Binary quadratic forms for the odd-core square condition

Normalize the complement as u·v² with u cube-free and the same prime support.
Write φ(u) = d·t² with d squarefree. The allowed differences are exactly d·w².
The family in which the difference is φ(u) is a special case. We separate all
prime-power complements before posing the remaining coverage question.
-/

namespace OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R2

/-- Exact parameterization at a fixed base and supported scale. -/
def H1 : Prop :=
  ∀ u v d t : ℕ, 0 < u → 0 < v →
    (∀ p : ℕ, p.Prime → p ∣ v → p ∣ u) →
    Squarefree d → 0 < t → u.totient = d*t^2 →
    ∀ m : ℕ, (u*v^2 < m ∧ IsSquare ((m-u*v^2) * (u*v^2).totient)) ↔
      ∃ w : ℕ, 0 < w ∧ m = u*v^2 + d*w^2

/-- Residual coverage by forms with a cube-free first coefficient having
at least two distinct prime factors. The two exclusions are explicit
additive families for the complements one and prime powers. -/
def H2 : Prop :=
  ∀ m : ℕ, 401 < m → Odd m →
    (¬ ∃ w : ℕ, 0 < w ∧ m = 1 + w^2) →
    (¬ ∃ p e d t w : ℕ, p.Prime ∧ 0 < t ∧ 0 < w ∧
      p^e * (p-1) = d*t^2 ∧ m = p^(e+1) + d*w^2) →
    ∃ u v d t w : ℕ, 0 < u ∧ u.primeFactors.Nontrivial ∧
      (∀ p : ℕ, p.Prime → ¬ p^3 ∣ u) ∧
      0 < v ∧ (∀ p : ℕ, p.Prime → p ∣ v → p ∣ u) ∧
      Squarefree d ∧ 0 < t ∧ 0 < w ∧ u.totient = d*t^2 ∧
      m = u*v^2 + d*w^2

theorem support_eq (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (support : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ u) :
    (u*v^2).primeFactors = u.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (by positivity : u*v^2 ≠ 0),
    Nat.mem_primeFactors_of_ne_zero hu.ne']
  refine and_congr_right fun hp => ⟨?_, fun h => dvd_mul_of_dvd_left h _⟩
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · exact h
  exact support p hp (hp.dvd_of_dvd_pow h)

/-- Remove squares but retain at least r copies of each prime moved
into the scale. The cases r = 0 and r = 1 give the two normalizations. -/
theorem split_powers (r b : ℕ) (hb : 0 < b) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ b = u*v^2 ∧
      (∀ p : ℕ, p.Prime → ¬ p^(r+2) ∣ u) ∧
      (∀ p : ℕ, p.Prime → p ∣ v → p^r ∣ u) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases free : ∀ p : ℕ, p.Prime → ¬ p^(r+2) ∣ b
    · refine ⟨b, 1, hb, by decide, by simp, free, ?_⟩
      exact fun p hp h => (hp.not_dvd_one h).elim
    push Not at free
    obtain ⟨p, hp, c, hc⟩ := free
    let a := p^r * c
    have he : b = a*p^2 := by rw [hc, pow_add]; unfold a; ring
    have ha : 0 < a := Nat.pos_of_ne_zero fun hz => by rw [he, hz, zero_mul] at hb; omega
    have lt : a < b := by
      rw [he]
      exact (Nat.lt_mul_iff_one_lt_right ha).mpr (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨u, v, hu, hv, eq, noPow, supp⟩ := ih a lt ha
    have keep : p^r ∣ u := by
      by_cases hd : p ∣ v
      · exact supp p hp hd
      have div : p^r ∣ u*v^2 := by rw [← eq]; exact dvd_mul_right _ _
      exact (Nat.Coprime.pow r 2 (hp.coprime_iff_not_dvd.mpr hd)).dvd_of_dvd_mul_right div
    refine ⟨u, v*p, hu, Nat.mul_pos hv hp.pos, ?_, noPow, ?_⟩
    · rw [he, eq]; ring
    intro q hq hdiv
    rcases hq.dvd_mul.mp hdiv with h | h
    · exact supp q hq h
    have same : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
    exact same.symm ▸ keep

theorem squarefree_part (a : ℕ) (ha : 0 < a) :
    ∃ d t : ℕ, Squarefree d ∧ 0 < t ∧ a = d*t^2 := by
  obtain ⟨d,t,_,ht,eq,free,_⟩ := split_powers 0 a ha
  exact ⟨d, t, Nat.squarefree_iff_prime_squarefree.mpr
    (fun p hp => by simpa [pow_two] using free p hp), ht, eq⟩

/-- No squarefreeness is needed in the constructive direction. -/
theorem additive (b d t w : ℕ) (hb : 0 < b) (hw : 0 < w)
    (eq : b.totient = d*t^2) :
    b < b + d*w^2 ∧ IsSquare ((b + d*w^2 - b) * b.totient) := by
  have pos := Nat.totient_pos.mpr hb
  rw [eq] at pos
  have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at pos; omega
  refine ⟨Nat.lt_add_of_pos_right (by positivity), d*w*t, ?_⟩
  rw [Nat.add_sub_cancel_left, eq]
  ring

/-- In particular all odd powers of a fixed prime can be paired with
any coefficient obtained by removing a square divisor of p-1. -/
theorem prime_family (p k d t w : ℕ) (hp : p.Prime) (hw : 0 < w)
    (eq : p-1 = d*t^2) :
    let b := p^(2*k+1)
    b < b + d*w^2 ∧ IsSquare ((b + d*w^2 - b) * b.totient) := by
  apply additive _ _ (p^k*t) _ (pow_pos hp.pos _) hw
  rw [Nat.totient_prime_pow_succ hp, eq, mul_comm 2 k, pow_mul]
  ring

/-- Every ordinary witness either has complement one, belongs to a
prime-power family, or yields a form with a multi-prime cube-free base. -/
theorem coverage_iff (forms : H1) : H2 ↔ OMA.R_OeisA236998_conjecture_3_R1_H2_R1.H1 := by
  constructor
  · intro cover m hm odd noEven
    have lift (b : ℕ) (hb : 0 < b) (lt : b < m) (sq : IsSquare ((m-b)*b.totient)) :
        ∃ c : ℕ, 0 < c ∧ c < m ∧ Odd c ∧ IsSquare ((m-c)*c.totient) := by
      by_cases even : 2 ∣ b
      · exact (noEven ⟨b, hb, lt, even, sq⟩).elim
      exact ⟨b, hb, lt, Nat.odd_iff.mpr (by omega), sq⟩
    by_cases one : ∃ w : ℕ, 0 < w ∧ m = 1 + w^2
    · obtain ⟨w, hw, rfl⟩ := one
      exact lift 1 (by decide) (Nat.lt_add_of_pos_right (by positivity))
        ⟨w, by simp [pow_two]⟩
    by_cases pp : ∃ p e d t w : ℕ, p.Prime ∧ 0 < t ∧ 0 < w ∧
        p^e * (p-1) = d*t^2 ∧ m = p^(e+1) + d*w^2
    · obtain ⟨p,e,d,t,w,hp,_,hw,eq,rfl⟩ := pp
      have pos := pow_pos hp.pos (e+1)
      have sol := additive _ d t w pos hw ((Nat.totient_prime_pow_succ hp e).trans eq)
      exact lift _ pos sol.1 sol.2
    obtain ⟨u,v,d,t,w,hu,_,_,hv,supp,hd,ht,hw,eq,rep⟩ := cover m hm odd one pp
    obtain ⟨lt, sq⟩ := (forms u v d t hu hv supp hd ht eq m).mpr ⟨w, hw, rep⟩
    exact lift _ (by positivity) lt sq
  · intro parent m hm odd one pp
    have sol : ∃ b : ℕ, 0 < b ∧ b < m ∧ IsSquare ((m-b)*b.totient) := by
      by_cases he : ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m-b)*b.totient)
      · obtain ⟨b,hb,lt,_,hs⟩ := he
        exact ⟨b,hb,lt,hs⟩
      obtain ⟨b,hb,lt,_,hs⟩ := parent m hm odd he
      exact ⟨b,hb,lt,hs⟩
    obtain ⟨b,hb,lt,hs⟩ := sol
    have h2 : 2 ≤ b := by
      by_contra! small
      have beq : b = 1 := by omega
      subst b
      obtain ⟨w, hw⟩ := hs
      simp only [Nat.totient_one, mul_one] at hw
      exact one ⟨w, Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hw; omega),
        by rw [pow_two]; omega⟩
    have many : b.primeFactors.Nontrivial := by
      apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le h2).mp
      intro hpow
      obtain ⟨p, e, hp, beq⟩ := (isPrimePow_iff_pow_succ b).mp hpow
      have hprime := Nat.prime_iff.mpr hp
      obtain ⟨d,t,hd,ht,eq⟩ := squarefree_part _ (Nat.totient_pos.mpr hb)
      have fixed := forms b 1 d t hb (by decide)
        (fun q hq h => (hq.not_dvd_one h).elim) hd ht eq m
      simp only [one_pow, mul_one] at fixed
      obtain ⟨w, hw, rep⟩ := fixed.mp ⟨lt, hs⟩
      exact pp ⟨p,e,d,t,w,hprime,ht,hw, by rw [← Nat.totient_prime_pow_succ hprime,
        beq, eq], by rw [beq]; exact rep⟩
    obtain ⟨u,v,hu,hv,beq,free,support⟩ := split_powers 1 b hb
    have supp : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ u := by simpa using support
    subst b
    rw [support_eq u v hu hv supp] at many
    obtain ⟨d,t,hd,ht,eq⟩ := squarefree_part _ (Nat.totient_pos.mpr hu)
    obtain ⟨w,hw,rep⟩ := (forms u v d t hu hv supp hd ht eq m).mp ⟨lt, hs⟩
    exact ⟨u,v,d,t,w,hu,many,free,hv,supp,hd,ht,hw,eq,rep⟩

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_3_R1_H2_R1.H1 := by
  intro forms
  exact (coverage_iff forms).mp

end OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H1_R2
