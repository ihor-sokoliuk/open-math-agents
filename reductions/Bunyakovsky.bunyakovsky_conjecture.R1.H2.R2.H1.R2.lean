import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2

/-!
# Complete periods and square-root sieving for quadratics

Compute the complete period by CRT. A surviving argument below N gives a prime
when primes through the constant coefficient times N have been sieved out.
-/

-- Credit: @ihor-sokoliuk
-- The use of Chinese remainders and the admissibility lemma build on
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Bunyakovsky.bunyakovsky_conjecture.R1.H2.R2.lean

open Polynomial Finset

namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R2

/-- Local root counts, with the characteristic two and linear cases kept separate. -/
def H1 : Prop :=
  ∀ g : ℤ[X], g.natDegree = 2 → Irreducible g → ¬ (2 : ℤ) ∣ g.coeff 0 →
    ∀ (p : ℕ) [Fact p.Prime],
      let a : ZMod p := g.coeff 2
      let b : ZMod p := g.coeff 1
      let c : ZMod p := g.coeff 0
      let D := b ^ 2 - 4 * a * c
      let ρ := ((range p).filter fun k : ℕ => (p : ℤ) ∣ g.eval (k : ℤ)).card
      ρ = (if p = 2 then (if a + b + c = 0 then 1 else 0)
           else if a = 0 then (if b = 0 then 0 else 1)
           else if D = 0 then 1 else if ∃ t : ZMod p, t ^ 2 = D then 2 else 0)

/-- The open lower bound compares survival in a short interval with survival
in a complete period. No independence of sieve events on the short interval is assumed. -/
def H2 : Prop :=
  ∀ g : ℤ[X], g.natDegree = 2 → Irreducible g → 0 < g.coeff 2 →
    g.coeff 2 < g.coeff 1 → g.coeff 1 < g.coeff 0 → ¬ (2 : ℤ) ∣ g.coeff 0 →
    ¬ (g.eval 0).natAbs.Prime → ¬ (g.eval 1).natAbs.Prime →
    ∃ N : ℕ, 0 < N ∧
      let s := Nat.primesLE ((g.coeff 0).natAbs * N)
      let W := ∏ p ∈ s, p
      let S := fun X : ℕ => ((range X).filter fun k : ℕ =>
        ∀ p ∈ s, ¬ (p : ℤ) ∣ g.eval (k : ℤ)).card
      N * S W ≤ 4 * W * S N

/-- Exact evaluation, used for the real-size cutoff and the finite-field computations. -/
lemma quadratic_eval (g : ℤ[X]) (hd : g.natDegree = 2) (x : ℤ) :
    g.eval x = g.coeff 2 * x ^ 2 + g.coeff 1 * x + g.coeff 0 := by
  rw [eval_eq_sum_range, hd]
  simp [sum_range_succ]
  ring

/-- A complete squarefree period factors exactly, even for a polynomial of arbitrary degree. -/
lemma period_count (g : ℤ[X]) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ((range (∏ p ∈ s, p)).filter fun k : ℕ => ∀ p ∈ s, ¬ (p : ℤ) ∣ g.eval (k : ℤ)).card =
      ∏ p ∈ s, (p - ((range p).filter fun k : ℕ => (p : ℤ) ∣ g.eval (k : ℤ)).card) := by
  classical
  let W := ∏ p ∈ s, p
  let f := fun (n : ℕ) (p : s) => n % p.val
  let U := Fintype.piFinset (fun p : s => range p.val)
  have hn : ∀ p ∈ s, (id p : ℕ) ≠ 0 := fun p hp => (hs p hp).ne_zero
  have cop : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
  have maps : Set.MapsTo f (range W) U := by
    intro n _
    exact Fintype.mem_piFinset.mpr fun p => mem_range.mpr (Nat.mod_lt _ (hs _ p.property).pos)
  have surj : Set.SurjOn f (range W) U := by
    intro y hy
    let r := fun p : ℕ => if h : p ∈ s then y ⟨p, h⟩ else 0
    let n := Nat.chineseRemainderOfFinset r id s hn cop
    refine ⟨n.val, mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod r id hn cop), ?_⟩
    funext p
    have h := n.property p.val p.property
    change n.val % p.val = r p.val % p.val at h
    have hlt : y p < p.val := mem_range.mp (Fintype.mem_piFinset.mp hy p)
    simpa only [f, r, dif_pos p.property, Nat.mod_eq_of_lt hlt] using h
  have inj : Set.InjOn f (range W) := by
    apply Finset.injOn_of_surjOn_of_card_le f maps surj
    simp only [U, W, Fintype.card_piFinset, card_range]
    exact (Finset.prod_coe_sort s (fun p => p)).symm.le
  let V := Fintype.piFinset fun p : s =>
    (range p.val).filter fun k : ℕ => ¬ (p.val : ℤ) ∣ g.eval (k : ℤ)
  have iffV (k : ℕ) : f k ∈ V ↔ ∀ p ∈ s, ¬ (p : ℤ) ∣ g.eval (k : ℤ) := by
    have iffD (p : ℕ) : (p : ℤ) ∣ g.eval (k : ℤ) ↔ (p : ℤ) ∣ g.eval ((k % p : ℕ) : ℤ) :=
      dvd_iff_dvd_of_dvd_sub ((Int.modEq_iff_dvd.mp
        (Int.natCast_modEq_iff.mpr (Nat.mod_modEq k p))).trans (sub_dvd_eval_sub _ _ g))
    rw [Fintype.mem_piFinset]
    constructor
    · intro h p hp hd
      exact (mem_filter.mp (h ⟨p, hp⟩)).2 ((iffD p).mp hd)
    · intro h p
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hs _ p.property).pos),
        mt (iffD p.val).mpr (h _ p.property)⟩
  have cardV : V.card = ∏ p ∈ s,
      (p - ((range p).filter fun k : ℕ => (p : ℤ) ∣ g.eval (k : ℤ)).card) := by
    unfold V
    rw [← Finset.prod_coe_sort s, Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro p _
    have h := (range p.val).card_filter_add_card_filter_not
      (fun k : ℕ => (p.val : ℤ) ∣ g.eval (k : ℤ))
    rw [card_range] at h
    omega
  rw [← cardV]
  refine Finset.card_bij (fun k _ => f k) ?_ ?_ ?_
  · exact fun k hk => (iffV k).mpr (mem_filter.mp hk).2
  · exact fun _ h₁ _ h₂ => inj (mem_filter.mp h₁).1 (mem_filter.mp h₂).1
  · intro y hy
    have hu : y ∈ U := Fintype.mem_piFinset.mpr fun p =>
      (mem_filter.mp (Fintype.mem_piFinset.mp hy p)).1
    obtain ⟨k, hk, rfl⟩ := surj hu
    exact ⟨k, mem_filter.mpr ⟨hk, (iffV k).mp hy⟩, rfl⟩

/-- With the indicated coefficient order, the simple linear cutoff already
reaches the square root of every value on the short interval. -/
lemma cutoff (g : ℤ[X]) (hd : g.natDegree = 2) (ha : 0 < g.coeff 2)
    (hb : g.coeff 2 < g.coeff 1) (hc : g.coeff 1 < g.coeff 0)
    (N k : ℕ) (hk : k < N) :
    1 < (g.eval (k : ℤ)).natAbs ∧
    (g.eval (k : ℤ)).natAbs ≤ ((g.coeff 0).natAbs * N) ^ 2 := by
  have hc₁ : 1 < g.coeff 0 := by omega
  have hb₀ : 0 < g.coeff 1 := ha.trans hb
  have hx : (k : ℤ) + 1 ≤ N := by omega
  have hval : 1 < g.eval (k : ℤ) := by
    rw [quadratic_eval g hd]
    have h : 0 ≤ g.coeff 2 * (k : ℤ)^2 + g.coeff 1 * k := by positivity
    omega
  have hmax : g.eval (k : ℤ) ≤ (g.coeff 0 * (N : ℤ)) ^ 2 := by
    rw [quadratic_eval g hd]
    calc
      _ ≤ g.coeff 0 * (k : ℤ)^2 + g.coeff 0 * k + g.coeff 0 := by
        gcongr
        omega
      _ ≤ g.coeff 0 * ((k : ℤ) + 1)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ g.coeff 0 by omega) (Int.natCast_nonneg k)]
      _ ≤ g.coeff 0 * (N : ℤ)^2 := by gcongr
      _ ≤ (g.coeff 0 * (N : ℤ)) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  constructor
  · omega
  · have h₁ : ((g.eval (k : ℤ)).natAbs : ℤ) = g.eval (k : ℤ) := Int.natAbs_of_nonneg (by omega)
    have h₂ : ((g.coeff 0).natAbs : ℤ) = g.coeff 0 := Int.natAbs_of_nonneg (by omega)
    rw [← h₁, ← h₂] at hmax
    exact_mod_cast hmax

/-- A complete period always has a surviving residue. -/
lemma period_pos (roots : H1) (g : ℤ[X]) (hd : g.natDegree = 2) (hi : Irreducible g)
    (ho : ¬ (2 : ℤ) ∣ g.coeff 0) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < ((range (∏ p ∈ s, p)).filter fun k : ℕ =>
      ∀ p ∈ s, ¬ (p : ℤ) ∣ g.eval (k : ℤ)).card := by
  rw [period_count g s hs]
  apply Finset.prod_pos
  intro p hp
  let _ : Fact p.Prime := ⟨hs p hp⟩
  apply Nat.sub_pos_of_lt
  rw [roots g hd hi ho p]
  have := (hs p hp).two_le
  split_ifs <;> omega

theorem main : H1 → H2 → OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2.H1 := by
  intro roots estimate g hd hi ha hb hc ho
  by_cases h₀ : (g.eval 0).natAbs.Prime
  · exact ⟨0, by simpa using h₀⟩
  by_cases h₁ : (g.eval 1).natAbs.Prime
  · exact ⟨1, by simpa using h₁⟩
  obtain ⟨N, hN, hlow⟩ := estimate g hd hi ha hb hc ho h₀ h₁
  let B := (g.coeff 0).natAbs * N
  let s := Nat.primesLE B
  let W := ∏ p ∈ s, p
  let S := fun X : ℕ => (range X).filter fun k : ℕ => ∀ p ∈ s, ¬ (p : ℤ) ∣ g.eval (k : ℤ)
  change N * (S W).card ≤ 4 * W * (S N).card at hlow
  have hp : 0 < (S W).card :=
    period_pos roots g hd hi ho s (fun _ h => Nat.prime_of_mem_primesLE h)
  have hpos : 0 < (S N).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hlow
    exact (Nat.mul_pos hN hp).not_ge hlow
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  obtain ⟨hkN, hav⟩ := mem_filter.mp hk
  obtain ⟨hv, hvB⟩ := cutoff g hd ha hb hc N k (mem_range.mp hkN)
  refine ⟨k, ?_⟩
  by_contra hcomp
  let m := (g.eval (k : ℤ)).natAbs
  have hprime : m.minFac.Prime := Nat.minFac_prime (by exact hv.ne')
  have hsq : m.minFac ^ 2 ≤ B ^ 2 :=
    (Nat.minFac_sq_le_self (by exact Nat.zero_lt_of_lt hv) hcomp).trans hvB
  have hle : m.minFac ≤ B := by nlinarith
  apply hav m.minFac (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
  exact Int.natCast_dvd.mpr (Nat.minFac_dvd m)

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H1_R2
