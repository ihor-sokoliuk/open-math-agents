import OMAReductions.R_Erdos1107_erdos_1107_R1

/-!
# Erdős 1107 above two via power-free cores

Factor a positive integer as b*a^r with b free of rth powers.
For each exceptional b the successful multipliers a form an upward
closed set for divisibility. One test concerns all sufficiently large
primes, the other a single exponent at each fixed prime. Even primes
dividing b follow from the latter test restricted to coprime bases,
because all powers of that prime can first be removed from b.

The square case of scaling appears in the sibling reduction
Erdos1107.erdos_1107.R1.H1.R1, lines 18–32. Here we use arbitrary
exponents at least r and retain the allowed list length.
Credit: @ihor-sokoliuk
-/

namespace OMA.R_Erdos1107_erdos_1107_R1_H2_R1

open Erdos1107 Filter

/-- The main estimate, restricted to inputs with no rth power divisor
other than one. -/
def H1 : Prop :=
  ∀ r ≥ 3, ∀ᶠ b : ℕ in atTop, (∀ p : ℕ, p.Prime → ¬ p^r ∣ b) →
    SumOfRPowerful r b

/-- For an exceptional power-free core, represent its product with
the rth power of each sufficiently large prime. -/
def H2 : Prop :=
  ∀ r ≥ 3, ∀ b : ℕ, 0 < b → (∀ q : ℕ, q.Prime → ¬ q^r ∣ b) →
    ¬ SumOfRPowerful r b →
    ∀ᶠ p : ℕ in atTop, p.Prime → SumOfRPowerful r (b * p^r)

/-- At each fixed prime away from an exceptional core, it suffices
to find just one exponent, allowed to depend on that prime. -/
def H3 : Prop :=
  ∀ r ≥ 3, ∀ b : ℕ, 0 < b → (∀ q : ℕ, q.Prime → ¬ q^r ∣ b) →
    ¬ SumOfRPowerful r b →
    ∀ p : ℕ, p.Prime → ¬ p ∣ b → ∃ k : ℕ, SumOfRPowerful r (b * p^k)

/-- A divisibility-closed success condition with the stated two prime
tests has all exceptions among the divisors of a single positive integer. -/
def H4 : Prop :=
  ∀ W : ℕ → Prop, (∀ a b : ℕ, a ∣ b → W a → W b) →
    (∀ᶠ p : ℕ in atTop, p.Prime → W p) →
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, W (p^k)) →
    ∃ M : ℕ, 0 < M ∧ ∀ a : ℕ, ¬ W a → a ∣ M

lemma scale_term {r k x : ℕ} (hk : r ≤ k) (t : ℕ) (hx : Nat.Full r x) :
    Nat.Full r (x * t^k) := by
  intro p hp
  obtain ⟨hprime,hd,hne⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hd with hd | hd
  · exact dvd_mul_of_dvd_left (hx p (Nat.mem_primeFactors.mpr
      ⟨hprime,hd,left_ne_zero_of_mul hne⟩)) _
  · exact dvd_mul_of_dvd_right
      ((pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hd) r).trans (pow_dvd_pow t hk)) _

lemma scale {r k b : ℕ} (hk : r ≤ k) (t : ℕ) (hb : SumOfRPowerful r b) :
    SumOfRPowerful r (b * t^k) := by
  obtain ⟨l,hl,hf,rfl⟩ := hb
  refine ⟨l.map (fun x => x * t^k), by simpa using hl, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact scale_term hk t (hf x hx)
  · clear hl hf
    induction l with
    | nil => simp
    | cons x l ih => simp [ih, add_mul]

lemma power_free_core {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ (∀ p : ℕ, p.Prime → ¬ p^r ∣ b) ∧ n = b * a^r := by
  let D := n.divisors.filter fun a => a^r ∣ n
  have hmem (a : ℕ) : a ∈ D ↔ a^r ∣ n := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(dvd_pow_self a hr.ne').trans h,hn.ne'⟩,h⟩
  have hD : D.Nonempty := ⟨1,(hmem 1).mpr (by simp)⟩
  obtain ⟨a,ha,hmax⟩ := D.exists_max_image id hD
  obtain ⟨b,hb⟩ := (hmem a).mp ha
  have ha' := Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha).1
  refine ⟨b,a,Nat.pos_of_ne_zero (right_ne_zero_of_mul (hb ▸ hn.ne' : a^r*b ≠ 0)),
    ha',?_,hb.trans (mul_comm _ _)⟩
  intro p hp hd
  have hpa : (a*p)^r ∣ n := by
    rw [hb, mul_pow]
    exact mul_dvd_mul_left _ hd
  have : a*p ≤ a := hmax _ ((hmem _).mpr hpa)
  exact (lt_mul_of_one_lt_right ha' hp.one_lt).not_ge this

lemma fixed_prime {r b p : ℕ} (h : H3) (hr : 3 ≤ r) (hb : 0 < b)
    (hf : ∀ q : ℕ, q.Prime → ¬ q^r ∣ b) (hp : p.Prime) :
    ∃ L : ℕ, SumOfRPowerful r (b * (p^L)^r) := by
  obtain ⟨j,c,hpc,hbc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
  have hc : 0 < c := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hbc ▸ hb.ne' : p^j*c ≠ 0))
  have hfc : ∀ q : ℕ, q.Prime → ¬ q^r ∣ c := by
    intro q hq hd
    apply hf q hq
    rw [hbc]
    exact dvd_mul_of_dvd_right hd _
  have hex : ∃ k : ℕ, SumOfRPowerful r (c * p^k) := by
    by_cases hgood : SumOfRPowerful r c
    · exact ⟨0,by simpa using hgood⟩
    · exact h r hr c hc hfc hgood p hp hpc
  obtain ⟨k,hk⟩ := hex
  let L := k + 1
  have he : k + r ≤ j + L*r := by unfold L; nlinarith
  refine ⟨L,?_⟩
  have hshift := scale (show r ≤ j + L*r - k by omega) p hk
  rw [mul_assoc, ← pow_add, show k + (j+L*r-k) = j+L*r by omega, pow_add] at hshift
  rw [hbc, ← pow_mul]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hshift

lemma exceptions_divide (h₂ : H2) (h₃ : H3) (h₄ : H4) {r b : ℕ} (hr : 3 ≤ r)
    (hb : 0 < b) (hf : ∀ q : ℕ, q.Prime → ¬ q^r ∣ b) (hbad : ¬ SumOfRPowerful r b) :
    ∃ M : ℕ, 0 < M ∧ ∀ a : ℕ, ¬ SumOfRPowerful r (b * a^r) → a ∣ M := by
  refine h₄ (fun a => SumOfRPowerful r (b * a^r)) ?_ (h₂ r hr b hb hf hbad)
    (fun _ hp => fixed_prime h₃ hr hb hf hp)
  rintro a m ⟨t,rfl⟩ h
  rw [mul_pow, ← mul_assoc]
  exact scale le_rfl t h

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1107_erdos_1107_R1.H2 := by
  intro h₁ h₂ h₃ h₄ r hr
  obtain ⟨B,hB⟩ := eventually_atTop.1 (h₁ r hr)
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ b ∈ Finset.range B, 0 < b →
      (∀ q : ℕ, q.Prime → ¬ q^r ∣ b) →
      ∀ a : ℕ, 0 < a → n = b * a^r → SumOfRPowerful r n := by
    rw [eventually_all_finset]
    intro b _
    by_cases h : 0 < b ∧ (∀ q : ℕ, q.Prime → ¬ q^r ∣ b) ∧ ¬ SumOfRPowerful r b
    · obtain ⟨M,hM,he⟩ := exceptions_divide h₂ h₃ h₄ hr h.1 h.2.1 h.2.2
      filter_upwards [eventually_gt_atTop (b * M^r)] with n hn
      rintro _ _ a _ rfl
      by_contra hbad
      exact hn.not_ge (Nat.mul_le_mul_left b
        (Nat.pow_le_pow_left (Nat.le_of_dvd hM (he a hbad)) r))
    · filter_upwards with n
      rintro hb hf a _ rfl
      apply scale le_rfl
      exact of_not_not fun hbad => h ⟨hb,hf,hbad⟩
  filter_upwards [hsmall, eventually_gt_atTop (0:ℕ)] with n hcore hn
  obtain ⟨b,a,hb,ha,hf,heq⟩ := power_free_core (by omega : 0 < r) hn
  by_cases h : b < B
  · exact hcore b (Finset.mem_range.mpr h) hb hf a ha heq
  · rw [heq]
    exact scale le_rfl a (hB b (le_of_not_gt h) hf)

end OMA.R_Erdos1107_erdos_1107_R1_H2_R1
