import OMAReductions.R_oeis_a395056_R1

-- Credit: @ihor-sokoliuk

/-! # Finite Fourier test for balanced distinct ternary representations

For a support S write F(z) = ∑ p ∈ S, z^p. The cubic with its three
pair diagonals removed and the common diagonal added back twice
counts ordered pairwise distinct triples.

At length n with m ≤ n and 0 < p+q+r < m+n, only the desired degree
m survives the weighted sum. The usual length 2m+2 works at the
parent cutoff. At m>3 the shorter length m works too, and then no
weight is needed. The sign estimate remains open. -/

open Finset

namespace OMA.R_oeis_a395056_R1_H2_R1

/-- Unnormalized Fourier extraction on an arbitrary finite support. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (S : Finset ℕ), 0 < n → m ≤ n →
    (∀ p ∈ S, 0 < p ∧ 3*p < m+n) →
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    let F := fun z : ℂ => ∑ p ∈ S, z^p
    let U := (S ×ˢ (S ×ˢ S)).filter fun v =>
      v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2 ∧ v.1+v.2.1+v.2.2=m
    (∑ j ∈ range n, (ζ^j)^(n-m) *
      ((F (ζ^j))^3 - 3 * F ((ζ^j)^2) * F (ζ^j) + 2 * F ((ζ^j)^3))) =
      (n : ℂ) * (U.card : ℂ)

/-- A real-part estimate at the exact threshold, using n=m. -/
def H2 : Prop :=
  ∀ m : ℕ, 4000000000000000000 < m → Odd m →
    let S := Nat.primesLE ((m+1)/2)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    let F := fun z : ℂ => ∑ p ∈ S, z^p
    0 < (∑ j ∈ range m,
      ((F (ζ^j))^3 - 3 * F ((ζ^j)^2) * F (ζ^j) + 2 * F ((ζ^j)^3))).re

lemma prime_test (count : H1) (m n : ℕ) (hn : 0 < n) (hm : m ≤ n)
    (bound : ∀ p : ℕ, 2*p ≤ m+1 → 3*p < m+n) :
    let S := Nat.primesLE ((m+1)/2)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    let F := fun z : ℂ => ∑ p ∈ S, z^p
    0 < (∑ j ∈ range n, (ζ^j)^(n-m) *
      ((F (ζ^j))^3 - 3 * F ((ζ^j)^2) * F (ζ^j) + 2 * F ((ζ^j)^3))).re ↔
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p+q+r = m ∧ 2*p ≤ m+1 ∧ 2*q ≤ m+1 ∧ 2*r ≤ m+1 := by
  let S := Nat.primesLE ((m+1)/2)
  let U := (S ×ˢ (S ×ˢ S)).filter fun v =>
    v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2 ∧ v.1+v.2.1+v.2.2=m
  have mem (p : ℕ) : p ∈ S ↔ p.Prime ∧ 2*p ≤ m+1 := by
    rw [show S = Nat.primesLE ((m+1)/2) by rfl, Nat.mem_primesLE]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨hp,by omega⟩
    · rintro ⟨hp,h⟩
      exact ⟨by omega,hp⟩
  have size : ∀ p ∈ S, 0 < p ∧ 3*p < m+n := by
    intro p h
    obtain ⟨hp,hl⟩ := (mem p).mp h
    exact ⟨hp.pos,bound p hl⟩
  have eq := count m n S hn hm size
  dsimp only at eq ⊢
  rw [eq]
  have sign : 0 < ((n : ℂ) * (U.card : ℂ)).re ↔ U.Nonempty := by
    rw [← Nat.cast_mul, Complex.natCast_re, Nat.cast_pos, mul_pos_iff_of_pos_left hn,
      Finset.card_pos]
  rw [sign]
  constructor
  · rintro ⟨⟨p,q,r⟩,h⟩
    obtain ⟨hS,hpq,hpr,hqr,he⟩ := mem_filter.mp h
    obtain ⟨h1,h23⟩ := mem_product.mp hS
    obtain ⟨h2,h3⟩ := mem_product.mp h23
    obtain ⟨hp,lp⟩ := (mem p).mp h1
    obtain ⟨hq,lq⟩ := (mem q).mp h2
    obtain ⟨hr,lr⟩ := (mem r).mp h3
    exact ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,he,lp,lq,lr⟩
  · rintro ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,he,lp,lq,lr⟩
    exact ⟨(p,q,r),mem_filter.mpr ⟨mem_product.mpr ⟨(mem p).mpr ⟨hp,lp⟩,
      mem_product.mpr ⟨(mem q).mpr ⟨hq,lq⟩,(mem r).mpr ⟨hr,lr⟩⟩⟩,hpq,hpr,hqr,he⟩⟩

lemma full_length (count : H1) (m : ℕ) :
    let n := 2*m+2
    let S := Nat.primesLE ((m+1)/2)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    let F := fun z : ℂ => ∑ p ∈ S, z^p
    0 < (∑ j ∈ range n, (ζ^j)^(n-m) *
      ((F (ζ^j))^3 - 3 * F ((ζ^j)^2) * F (ζ^j) + 2 * F ((ζ^j)^3))).re ↔
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p+q+r = m ∧ 2*p ≤ m+1 ∧ 2*q ≤ m+1 ∧ 2*r ≤ m+1 :=
  prime_test count m (2*m+2) (by omega) (by omega) (by intro p hp; omega)

lemma short_length (count : H1) (m : ℕ) (hm : 3 < m) :
    let S := Nat.primesLE ((m+1)/2)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    let F := fun z : ℂ => ∑ p ∈ S, z^p
    0 < (∑ j ∈ range m,
      ((F (ζ^j))^3 - 3 * F ((ζ^j)^2) * F (ζ^j) + 2 * F ((ζ^j)^3))).re ↔
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p+q+r = m ∧ 2*p ≤ m+1 ∧ 2*q ≤ m+1 ∧ 2*r ≤ m+1 := by
  have h := prime_test count m m (by omega) le_rfl (by intro p hp; omega)
  simpa only [Nat.sub_self, pow_zero, one_mul] using h

theorem necessary (count : H1) (tri : OMA.R_oeis_a395056_R1.H2) : H2 := by
  intro m hm ho
  exact (short_length count m (by omega)).mpr (tri m hm ho)

theorem main : H1 → H2 → OMA.R_oeis_a395056_R1.H2 := by
  intro count estimate m hm ho
  exact (short_length count m (by omega)).mp (estimate m hm ho)

end OMA.R_oeis_a395056_R1_H2_R1
