import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R2

-- Credit: @ihor-sokoliuk
/-!
# Erdős 208(i), moments of empty windows

This treats the remaining power-gap target in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos208.erdos_208.parts.i.R1.H2.R2.lean
The parent also supplies the cube-root estimate used for the first moment.

Use scales X = 2^d, lengths h = 1,2,4,...,X and starts in [X,4X).
The enlarged block lets a run beginning near 2X contribute many starts
without any exception for crossing a dyadic boundary.
-/

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2_H2_R2

open Finset

/-- Two finite moment bounds for an arbitrary predicate and an arbitrary
finite set of lengths. No distribution assumption enters the lower bound. -/
def H1 : Prop :=
  ∀ (P : ℕ → Prop) [DecidablePred P] (X r : ℕ) (T : Finset ℕ),
    let A := ∑ h ∈ T, h^r *
      #{s ∈ Ico X (4*X) | ∀ y ∈ Ioc s (s+h), ¬ P y}
    ((∀ s ∈ Ico X (4*X), ∃ y : ℕ, s < y ∧ P y ∧ 3*(y-s)^(r+1) ≤ X) → A ≤ X^2) ∧
    (∀ x ∈ Ico X (2*X), ∀ h ∈ T, h ≤ X →
      (∀ y ∈ Ioc x (x+2*h), ¬ P y) → h^(r+1) ≤ A)

/-- A common quadratic bound for arbitrarily high fixed orders.
Only dyadic scales and dyadic lengths are tested. -/
def H2 : Prop :=
  ∀ R : ℕ, ∃ r ≥ R, ∃ D : ℕ, ∀ d ≥ D,
    let X := 2^d
    let T := (range (d+1)).image (fun j => 2^j)
    (∑ h ∈ T, h^r *
      #{s ∈ Ico X (4*X) | ∀ y ∈ Ioc s (s+h), ¬ Squarefree y}) ≤ X^2

/-- Summing over starting positions instead of window lengths. -/
theorem sum_by_start (P : ℕ → Prop) [DecidablePred P] (X r : ℕ) (T : Finset ℕ) :
    (∑ h ∈ T, h^r *
      #{s ∈ Ico X (4*X) | ∀ y ∈ Ioc s (s+h), ¬ P y}) =
    ∑ s ∈ Ico X (4*X), ∑ h ∈ T, if ∀ y ∈ Ioc s (s+h), ¬ P y then h^r else 0 := by
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [Finset.card_filter, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [mul_ite, mul_one, mul_zero]

/-- Only lengths strictly shorter than the waiting time can contribute. -/
theorem start_estimate (P : ℕ → Prop) [DecidablePred P] (r : ℕ) (T : Finset ℕ)
    {s y : ℕ} (hlt : s < y) (hit : P y) :
    (∑ h ∈ T, if ∀ z ∈ Ioc s (s+h), ¬ P z then h^r else 0) ≤ (y-s)^(r+1) := by
  let U := T.filter fun h => ∀ z ∈ Ioc s (s+h), ¬ P z
  have small (h : ℕ) (hh : h ∈ U) : h < y-s := by
    by_contra! hlarge
    exact (mem_filter.mp hh).2 y (mem_Ioc.mpr ⟨hlt,by omega⟩) hit
  have card : U.card ≤ y-s := by
    rw [← card_range (y-s)]
    exact card_le_card fun h hh => mem_range.mpr (small h hh)
  rw [← sum_filter]
  calc
    _ ≤ ∑ _h ∈ U, (y-s)^r :=
      sum_le_sum fun h hh => Nat.pow_le_pow_left (small h hh).le r
    _ = U.card * (y-s)^r := by simp
    _ ≤ (y-s) * (y-s)^r := Nat.mul_le_mul_right _ card
    _ = _ := by rw [pow_succ, mul_comm]

/-- A gap of length 2h supplies at least h starts of bad h-windows. -/
theorem many_starts (P : ℕ → Prop) [DecidablePred P] {X x h : ℕ}
    (hx : x ∈ Ico X (2*X)) (hh : h ≤ X) (gap : ∀ y ∈ Ioc x (x+2*h), ¬ P y) :
    h ≤ #{s ∈ Ico X (4*X) | ∀ y ∈ Ioc s (s+h), ¬ P y} := by
  rw [mem_Ico] at hx
  have sub : Ico x (x+h) ⊆ (Ico X (4*X)).filter
      (fun s => ∀ y ∈ Ioc s (s+h), ¬ P y) := by
    intro s hs
    rw [mem_Ico] at hs
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    intro y hy
    rw [mem_Ioc] at hy
    exact gap y (mem_Ioc.mpr ⟨by omega,by omega⟩)
  simpa using card_le_card sub

/-- An exponent r+2 gives a quadratic moment bound at order r.
The set T can contain arbitrary distinct lengths, with no cutoff. -/
theorem eventual_bound (finite : H1) (r : ℕ)
    (hits : ∃ N : ℕ, ∀ s ≥ N, ∃ y : ℕ, s < y ∧ Squarefree y ∧ (y-s)^(r+2) ≤ s) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ T : Finset ℕ, (∑ h ∈ T, h^r *
      #{s ∈ Ico X (4*X) | ∀ y ∈ Ioc s (s+h), ¬ Squarefree y}) ≤ X^2 := by
  obtain ⟨N,hN⟩ := hits
  refine ⟨max N (3*12^(r+1)),?_⟩
  intro X hX T
  apply (finite Squarefree X r T).1
  intro s hs
  rw [mem_Ico] at hs
  obtain ⟨y,hy,hit,hd⟩ := hN s (by omega)
  refine ⟨y,hy,hit,?_⟩
  by_cases h : y-s ≤ 12
  · exact (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h (r+1))).trans
      ((le_max_right _ _).trans hX)
  rw [show r+2 = r+1+1 by omega, pow_succ] at hd
  have prod := (Nat.mul_le_mul_left ((y-s)^(r+1)) (by omega : 12 ≤ y-s)).trans hd
  omega

/-- An unconditional instance, using the parent's cube-root theorem. -/
theorem first_moment (finite : H1) :
    ∃ N : ℕ, ∀ X ≥ N, ∀ T : Finset ℕ,
      (∑ h ∈ T, h * #{s ∈ Ico X (4*X) | ∀ y ∈ Ioc s (s+h), ¬ Squarefree y}) ≤ X^2 := by
  simpa only [pow_one] using
    eventual_bound finite 1 OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2.exists_squarefree_cbrt

/-- For d = qk+s, 0 ≤ s < k, use h = 2^(q−1). As soon as q ≥ 4k,
(2h)^k fits below the scale while h^(2k+1) exceeds its square. -/
theorem dyadic_length (d k : ℕ) (hk : 0 < k) (hd : 4*k*k ≤ d) :
    ∃ h ∈ (range (d+1)).image (fun j => 2^j),
      1 ≤ h ∧ h ≤ 2^d ∧ (2*h)^k ≤ 2^d ∧ (2^d)^2 < h^(2*k+1) := by
  let q := d / k
  have hq : 4*k ≤ q := (Nat.le_div_iff_mul_le hk).mpr hd
  have hqd : q ≤ d := Nat.div_le_self _ _
  refine ⟨2^(q-1),mem_image.mpr ⟨q-1, mem_range.mpr (by omega), rfl⟩,
    Nat.one_le_pow _ _ (by decide), Nat.pow_le_pow_right (by decide) (by omega), ?_, ?_⟩
  · rw [mul_comm 2, ← pow_succ, show q-1+1=q by omega, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self d k)
  · rw [← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    have gap := Nat.mod_lt d hk
    have decomp : d%k + k*q = d := Nat.mod_add_div _ _
    have he : (q-1)*(2*k+1) + (2*k+1) = 2*(k*q)+q := by
      rw [← Nat.succ_mul, show (q-1).succ=q by omega]
      ring
    omega

/-- The sum of squares of the powers of two below t is at most 2t².
This avoids the extra factor of t for the second dyadic moment. -/
theorem dyadic_squares (T : Finset ℕ) (t : ℕ) (ht : 0 < t)
    (hT : ∀ h ∈ T, h < t ∧ ∃ j : ℕ, h = 2^j) :
    (∑ h ∈ T, h^2) ≤ 2*t^2 := by
  let L := Nat.log 2 t
  have sub : T ⊆ (range (L+1)).image (fun j => 2^j) := by
    intro h hh
    obtain ⟨hlt,j,rfl⟩ := hT h hh
    exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) hlt.le)),rfl⟩
  have geom (m : ℕ) : (∑ j ∈ range (m+1), ((2:ℕ)^j)^2) ≤ 2*(2^m)^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ (2:ℕ) m]
      nlinarith
  have mono : StrictMono (fun j : ℕ => (2:ℕ)^j) :=
    fun _ _ hj => Nat.pow_lt_pow_right (by decide) hj
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans ?_
  rw [sum_image mono.injective.injOn]
  exact (geom L).trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ht.ne') 2))

/-- Unconditional order two for dyadic lengths. The scale X itself
need not be a power of two. -/
theorem second_moment :
    ∃ N : ℕ, ∀ X ≥ N, ∀ d : ℕ,
      (∑ h ∈ (range (d+1)).image (fun j => (2:ℕ)^j), h^2 *
        #{s ∈ Ico X (4*X) | ∀ y ∈ Ioc s (s+h), ¬ Squarefree y}) ≤ X^2 := by
  obtain ⟨N,hN⟩ := OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2.exists_squarefree_cbrt
  refine ⟨max N (6*24^2),?_⟩
  intro X hX d
  rw [sum_by_start]
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 3)).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ _s ∈ Ico X (4*X), X := by
      apply sum_le_sum
      intro s hs
      rw [mem_Ico] at hs
      obtain ⟨y,hy,hit,hd⟩ := hN s (by omega)
      rw [← sum_filter]
      have hsize : 6*(y-s)^2 ≤ X := by
        by_cases h : y-s ≤ 24
        · exact (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h 2)).trans
            ((le_max_right _ _).trans hX)
        rw [show 3 = 2+1 by rfl, pow_succ] at hd
        have prod := (Nat.mul_le_mul_left ((y-s)^2) (by omega : 24 ≤ y-s)).trans hd
        omega
      refine (Nat.mul_le_mul_left 3 (dyadic_squares _ (y-s) (by omega) ?_)).trans (by omega)
      intro h hh
      obtain ⟨ht,hgap⟩ := mem_filter.mp hh
      obtain ⟨j,_,hj⟩ := mem_image.mp ht
      refine ⟨?_,j,hj.symm⟩
      by_contra! hlarge
      exact hgap y (mem_Ioc.mpr ⟨hy,by omega⟩) hit
    _ = _ := by
      rw [sum_const, smul_eq_mul, Nat.card_Ico, show 4*X-X = 3*X by omega]
      ring

/-- In one direction we obtain bounds even for all-length sums.
In the other direction only a single dyadic length from each block
is needed, and the order may be any fixed r at least 2k. -/
theorem criterion (finite : H1) : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2.H2 ↔ H2 := by
  constructor
  · intro full R
    let r := max R 3
    obtain ⟨N,hN⟩ := eventual_bound finite r (full (r+2) (by unfold r; omega))
    have hD : N < 2^N := Nat.lt_pow_self (by decide)
    refine ⟨r, le_max_left _ _, N, ?_⟩
    intro d hd
    exact hN _ (hD.le.trans (Nat.pow_le_pow_right (by decide) hd)) _
  intro moments k hk
  obtain ⟨r,hr,D,hD⟩ := moments (2*k)
  refine ⟨2^(max D (4*k*k)), ?_⟩
  intro x hx
  let d := Nat.log 2 x
  have large : max D (4*k*k) ≤ d := Nat.le_log_of_pow_le (by decide) hx
  have nonzero : x ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^(max D (4*k*k))) hx).ne'
  have lo : 2^d ≤ x := Nat.pow_log_le_self 2 nonzero
  have hi : x < 2*2^d := by
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  let T := (range (d+1)).image (fun j => 2^j)
  obtain ⟨h,ht,hp,hsmall,hfit,hbig⟩ := dyadic_length d k (by omega) (by omega)
  by_contra fail
  have gap : ∀ y ∈ Ioc x (x+2*h), ¬ Squarefree y := by
    intro y hy hit
    rw [mem_Ioc] at hy
    exact fail ⟨y, hy.1, hit, (Nat.pow_le_pow_left (by omega : y-x ≤ 2*h) k).trans
      (hfit.trans lo)⟩
  have lower := (finite Squarefree (2^d) r T).2 x (mem_Ico.mpr ⟨lo,hi⟩) h ht hsmall gap
  have upper := hD d (by omega)
  exact hbig.not_ge ((Nat.pow_le_pow_right hp (by omega : 2*k+1 ≤ r+1)).trans
    (lower.trans upper))

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2.H2 :=
  fun finite => (criterion finite).mpr

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2_H2_R2
