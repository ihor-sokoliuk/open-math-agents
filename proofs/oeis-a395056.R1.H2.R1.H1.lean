import OMAReductions.R_oeis_a395056_R1_H2_R1

-- Credit: @ihor-sokoliuk

/-! # Exact cubic diagonal correction and root-of-unity extraction

First delete the first chosen index from the support and use the
two-variable diagonal identity on what remains. Then apply finite
orthogonality to the corrected sum. The strict support bounds exclude
both neighboring multiples of the transform length. -/

open Finset

namespace OMA.DistinctFourier

lemma pairs (S : Finset ℕ) (f : ℕ → ℂ) :
    (∑ p ∈ S, ∑ q ∈ S, if p ≠ q then f p * f q else 0) =
      (∑ p ∈ S, f p)^2 - ∑ p ∈ S, (f p)^2 := by
  calc
    _ = ∑ p ∈ S, (f p * (∑ q ∈ S, f q) - (f p)^2) := by
      apply sum_congr rfl
      intro p hp
      have cut : (S.filter fun q => p ≠ q) = S.erase p := by
        ext q
        simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨Ne.symm h.2,h.1⟩,fun h => ⟨h.2,Ne.symm h.1⟩⟩
      rw [← sum_filter, cut, ← mul_sum, sum_erase_eq_sub hp]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, pow_two]

lemma fiber (S : Finset ℕ) (f : ℕ → ℂ) (p : ℕ) (hp : p ∈ S) :
    (∑ q ∈ S, ∑ r ∈ S, if p ≠ q ∧ p ≠ r ∧ q ≠ r then f p * f q * f r else 0) =
      f p * ((∑ i ∈ S, f i)^2 - ∑ i ∈ S, (f i)^2) -
      (f p)^2 * (2 * ∑ i ∈ S, f i) + (f p)^3 * 2 := by
  have cut : S.erase p = S.filter fun q => p ≠ q := by
    ext q
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2,Ne.symm h.1⟩,fun h => ⟨Ne.symm h.2,h.1⟩⟩
  calc
    _ = f p * (∑ q ∈ S.erase p, ∑ r ∈ S.erase p,
        if q ≠ r then f q * f r else 0) := by
      simp_rw [cut, sum_filter]
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      by_cases h : p = q
      · simp [h]
      rw [if_pos h, mul_sum]
      apply sum_congr rfl
      intro r _
      by_cases hr : p ≠ r
      · rw [if_pos hr]
        by_cases hqr : q ≠ r
        · rw [if_pos (show p ≠ q ∧ p ≠ r ∧ q ≠ r from ⟨h,hr,hqr⟩), if_pos hqr, mul_assoc]
        · rw [if_neg (show ¬ (p ≠ q ∧ p ≠ r ∧ q ≠ r) from fun a => hqr a.2.2),
            if_neg hqr, mul_zero]
      · rw [if_neg (show ¬ (p ≠ q ∧ p ≠ r ∧ q ≠ r) from fun a => hr a.2.1),
          if_neg hr, mul_zero]
    _ = _ := by
      rw [pairs, sum_erase_eq_sub hp, sum_erase_eq_sub hp]
      ring

lemma diagonal (S : Finset ℕ) (f : ℕ → ℂ) :
    (∑ p ∈ S, f p)^3 - 3 * (∑ p ∈ S, (f p)^2) * (∑ p ∈ S, f p) +
        2 * (∑ p ∈ S, (f p)^3) =
      ∑ p ∈ S, ∑ q ∈ S, ∑ r ∈ S,
        if p ≠ q ∧ p ≠ r ∧ q ≠ r then f p * f q * f r else 0 := by
  symm
  rw [sum_congr rfl (fiber S f), sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_mul, ← sum_mul]
  ring

def triples (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (S ×ˢ (S ×ˢ S)).filter fun v => v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2

def degree (v : ℕ × ℕ × ℕ) : ℕ := v.1 + v.2.1 + v.2.2

lemma eval_cubic (S : Finset ℕ) (z : ℂ) :
    let F := fun x : ℂ => ∑ p ∈ S, x^p
    (F z)^3 - 3 * F (z^2) * F z + 2 * F (z^3) =
      ∑ v ∈ triples S, z^(degree v) := by
  have eq (k : ℕ) : (∑ p ∈ S, (z^k)^p) = ∑ p ∈ S, (z^p)^k := by
    apply sum_congr rfl
    intro p _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  dsimp only
  rw [eq 2, eq 3, diagonal S (fun p => z^p)]
  simp only [triples, sum_filter, sum_product, degree, pow_add]

lemma orthogonality {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {m d : ℕ} (hm : m ≤ n) (hd : 0 < d) (hu : d < m+n) :
    (∑ j ∈ range n, (ζ^j)^(n-m) * (ζ^j)^d) = if d=m then (n : ℂ) else 0 := by
  let k := n-m+d
  have swap (j : ℕ) : (ζ^j)^(n-m) * (ζ^j)^d = (ζ^k)^j := by
    rw [← pow_add, ← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [swap]
  by_cases h : d = m
  · have hk : k = n := by unfold k; omega
    simp [h,hk,hζ.pow_eq_one]
  rw [if_neg h]
  have neq : ζ^k ≠ 1 := by
    intro he
    have hdiv := (hζ.pow_eq_one_iff_dvd k).mp he
    have low := Nat.le_of_dvd (by unfold k; omega : 0 < k) hdiv
    have step := Nat.dvd_sub hdiv (dvd_refl n)
    have high := Nat.le_of_dvd (by unfold k at *; omega : 0 < k-n) step
    unfold k at *
    omega
  have endpow : (ζ^k)^n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  exact (mul_eq_zero.mp ((geom_sum_mul (ζ^k) n).trans (sub_eq_zero.mpr endpow))).resolve_right
    (sub_ne_zero.mpr neq)

lemma extract {m n : ℕ} (S : Finset ℕ) (hm : m ≤ n)
    (hs : ∀ p ∈ S, 0 < p ∧ 3*p < m+n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (∑ j ∈ range n, (ζ^j)^(n-m) * (∑ v ∈ triples S, (ζ^j)^(degree v))) =
      (n : ℂ) * (((triples S).filter fun v => degree v = m).card : ℂ) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have each (v : ℕ × ℕ × ℕ) (hv : v ∈ triples S) :
      (∑ j ∈ range n, (ζ^j)^(n-m) * (ζ^j)^(degree v)) =
        if degree v = m then (n : ℂ) else 0 := by
    obtain ⟨h1,h23⟩ := mem_product.mp (mem_filter.mp hv).1
    obtain ⟨h2,h3⟩ := mem_product.mp h23
    obtain ⟨a,ha⟩ := hs _ h1
    obtain ⟨b,hb⟩ := hs _ h2
    obtain ⟨c,hc⟩ := hs _ h3
    exact orthogonality hζ hm (by unfold degree; omega) (by unfold degree; omega)
  rw [sum_congr rfl each, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

end OMA.DistinctFourier

open OMA.DistinctFourier

theorem OMA.solution : OMA.R_oeis_a395056_R1_H2_R1.H1 := by
  intro m n S hn hm hs
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have eq := extract S hm hs hζ
  have cubic (j : ℕ) := eval_cubic S (ζ^j)
  dsimp only at cubic
  simp_rw [← cubic] at eq
  have support : ((triples S).filter fun v => degree v = m) =
      ((S ×ˢ (S ×ˢ S)).filter fun v =>
        v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2 ∧ v.1+v.2.1+v.2.2=m) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hT,he⟩ := mem_filter.mp hv
      obtain ⟨hv,h1,h2,h3⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨hv,h1,h2,h3,he⟩
    · intro hv
      obtain ⟨hv,h1,h2,h3,he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h1,h2,h3⟩,he⟩
  rw [support] at eq
  exact eq
