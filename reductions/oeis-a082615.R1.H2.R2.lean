import OMAReductions.R_oeis_a082615_R1

-- Reduction oeis-a082615.R1.H2.R2 of step oeis-a082615.R1.H2
-- Credit: @ihor-sokoliuk

/-!
# Alternating crossings of greedy palindrome jumps

Sources: https://oeis.org/A082615 and
https://github.com/lefttosolve2/open-math-agents/pull/141262.
We use the proved continuation and least-choice lemmas of the parent.
No bounds on the number of decimal digits or on the jump lengths are needed.
-/

namespace OMA.R_oeis_a082615_R1_H2_R2

open OMA.S_oeis_a082615 OMA.A082615 Function

/-- A shared jump prime forces two coprime extra factors. -/
def H1 : Prop :=
  ∀ x y w : ℕ, 0 < x → 0 < y → 0 < w →
    IsPalPrime (Nat.gcd x w) → ¬IsPalPrime (Nat.gcd x y) → ¬IsPalPrime (Nat.gcd y w) →
    let p := Nat.gcd x w
    let u := Nat.gcd x y / p
    let v := Nat.gcd y w / p
    p ∣ y → 1 < u ∧ 1 < v ∧ Nat.Coprime u v ∧ u*v ∣ y/p ∧ 6*p ≤ y

/-- Exclude an infinite sequence of strictly crossing jumps.
Each alternate term is a positive iterate of its predecessor on that side.
Both skipped palindrome tests fail, with the indicated factor restrictions. -/
def H2 : Prop :=
  ¬∃ z : ℕ → ℕ, ∀ i : ℕ,
    let x := z i
    let y := z (i+1)
    let p := Nat.gcd x (next x)
    let u := Nat.gcd x y / p
    let v := Nat.gcd y (next x) / p
    100 ≤ x ∧ IsPal x ∧ HasNext x ∧
    x < y ∧ y < next x ∧ next x < next y ∧ next x ≤ z (i+2) ∧
    (∃ k : ℕ, next^[k+1] x = z (i+2)) ∧
    ¬IsPalPrime (Nat.gcd x y) ∧ ¬IsPalPrime (Nat.gcd y (next x)) ∧
    (p ∣ y → 1 < u ∧ 1 < v ∧ Nat.Coprime u v ∧ u*v ∣ y/p ∧ 6*p ≤ y)

theorem stable {x : ℕ} (h : 0 < x ∧ IsPal x ∧ HasNext x) (i : ℕ) :
    0 < next^[i] x ∧ IsPal (next^[i] x) ∧ HasNext (next^[i] x) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [iterate_succ_apply']
    obtain ⟨lt, pal, pp⟩ := next_spec ih.2.2
    refine ⟨ih.1.trans lt, pal, hasNext_of_factor (ih.1.trans lt) ?_⟩
    exact ⟨_, pp, Nat.gcd_dvd_right _ _⟩

theorem growing {x : ℕ} (h : 0 < x ∧ IsPal x ∧ HasNext x) :
    StrictMono (fun i : ℕ => next^[i] x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [iterate_succ_apply']
  exact (next_spec (stable h i).2.2).1

theorem shift {x y : ℕ} (disjoint : ∀ i j : ℕ, next^[i] x ≠ next^[j] y) (m n : ℕ) :
    ∀ i j : ℕ, next^[i] (next^[m] x) ≠ next^[j] (next^[n] y) := by
  intro i j
  rw [← iterate_add_apply, ← iterate_add_apply]
  exact disjoint _ _

/-- Locate the last term of the first orbit below y. -/
theorem last_before {x y : ℕ} (h : 0 < x ∧ IsPal x ∧ HasNext x) (lt : x < y)
    (avoid : ∀ i : ℕ, next^[i] x ≠ y) :
    ∃ i : ℕ, next^[i] x < y ∧ y < next (next^[i] x) := by
  have hit : ∃ k : ℕ, y ≤ next^[k] x := ⟨y, (growing h).id_le y⟩
  have le := Nat.find_spec hit
  have nz : Nat.find hit ≠ 0 := by
    intro eq
    rw [eq, iterate_zero_apply] at le
    omega
  refine ⟨Nat.find hit - 1, lt_of_not_ge (Nat.find_min hit (by omega)), ?_⟩
  rw [← iterate_succ_apply' next, show (Nat.find hit - 1).succ = Nat.find hit by omega]
  exact lt_of_le_of_ne le (avoid _).symm

/-- Pure recursion on pairs, preserving the overlap of successive pairs. -/
theorem chain (R : ℕ → ℕ → Prop) (start : ∃ x y, R x y)
    (step : ∀ x y, R x y → ∃ w : ℕ, R y w ∧ ∃ k : ℕ, next^[k+1] x = w) :
    ∃ z : ℕ → ℕ, ∀ i, R (z i) (z (i+1)) ∧ ∃ k : ℕ, next^[k+1] (z i) = z (i+2) := by
  let S := {a : ℕ × ℕ // R a.1 a.2}
  have link (s : S) : ∃ t : S, t.val.1 = s.val.2 ∧ ∃ k : ℕ, next^[k+1] s.val.1 = t.val.2 := by
    obtain ⟨w, hw, h⟩ := step _ _ s.property
    exact ⟨⟨(s.val.2, w), hw⟩, rfl, h⟩
  choose f hf using link
  obtain ⟨x, y, h⟩ := start
  let t := fun i : ℕ => f^[i] (⟨(x,y), h⟩ : S)
  have adj (i : ℕ) : (t (i+1)).val.1 = (t i).val.2 ∧
      ∃ k : ℕ, next^[k+1] (t i).val.1 = (t (i+1)).val.2 := by
    unfold t
    rw [iterate_succ_apply']
    exact hf _
  refine ⟨fun i => (t i).val.1, ?_⟩
  intro i
  dsimp only
  rw [(adj i).1, (adj (i+1)).1]
  exact ⟨(t i).property, (adj i).2⟩

theorem skipped {x y : ℕ} (h : x < y) (hy : IsPal y) (lt : y < next x) :
    ¬IsPalPrime (Nat.gcd x y) := by
  classical
  intro pp
  have ex : HasNext x := ⟨y, h, hy, pp⟩
  unfold next at lt
  rw [dif_pos ex] at lt
  exact lt.not_ge (Nat.find_min' ex ⟨h, hy, pp⟩)

/-- Disjoint eligible orbits can be advanced to the first crossing and
then alternately advanced forever. Each step retains strict endpoint order. -/
theorem extract (arith : H1) {x y : ℕ} (big : 100 ≤ x)
    (hx : 0 < x ∧ IsPal x ∧ HasNext x) (hy : 0 < y ∧ IsPal y ∧ HasNext y)
    (disjoint : ∀ i j : ℕ, next^[i] x ≠ next^[j] y) : ¬H2 := by
  let E := fun a : ℕ => 0 < a ∧ IsPal a ∧ HasNext a
  let R := fun a b : ℕ => 100 ≤ a ∧ E a ∧ E b ∧ a < b ∧ b < next a ∧
    next a < next b ∧ ∀ i j : ℕ, next^[i] a ≠ next^[j] b
  have lower (a : ℕ) (ha : E a) (i : ℕ) : a ≤ next^[i] a :=
    (growing ha).monotone (Nat.zero_le i)
  have init : ∃ a b, R a b := by
    let y' := next^[x+1] y
    have above : x < y' := (growing hy).id_le (x+1)
    obtain ⟨i, lt, more⟩ := last_before hx above (fun i => disjoint i (x+1))
    have hy' : E y' := stable hy _
    have dis : ∀ s t : ℕ, next^[s] (next^[i] x) ≠ next^[t] y' := shift disjoint i (x+1)
    obtain ⟨j, low, high⟩ := last_before hy' more (fun j => (dis 1 j).symm)
    exact ⟨next^[i] x, next^[j] y', big.trans (lower _ hx i), stable hx i,
      stable hy' j, lt.trans_le (lower _ hy' j), low, high, shift dis 0 j⟩
  have step : ∀ a b, R a b → ∃ w, R b w ∧ ∃ k : ℕ, next^[k+1] a = w := by
    rintro a b ⟨ha, ea, eb, ab, ba, ends, dis⟩
    have en : E (next a) := stable ea 1
    have ds : ∀ s t : ℕ, next^[s] (next a) ≠ next^[t] b := shift dis 1 0
    obtain ⟨i, low, high⟩ := last_before en ends (fun i => ds i 1)
    refine ⟨next^[i] (next a), ⟨ha.trans ab.le, eb, stable en i,
      ba.trans_le (lower _ en i), low, high, ?_⟩, i, iterate_succ_apply _ _ _⟩
    exact fun s t => (shift ds i 0 t s).symm
  obtain ⟨z, hz⟩ := chain R init step
  intro no
  apply no
  refine ⟨z, ?_⟩
  intro i
  obtain ⟨⟨bound, ea, eb, ab, ba, ends, _⟩, it⟩ := hz i
  have na := next_spec ea.2.2
  have fail := skipped ab eb.2.1 ba
  have fail' := skipped ba na.2.1 ends
  have le : next (z i) ≤ z (i+2) := by
    obtain ⟨k, hk⟩ := it
    rw [← hk, iterate_succ_apply]
    exact lower _ (stable ea 1) _
  exact ⟨bound, ea.2.1, ea.2.2, ab, ba, ends, le, it, fail, fail',
    arith _ _ _ ea.1 eb.1 (ea.1.trans na.1) na.2.2 fail fail'⟩

theorem main : H1 → H2 → OMA.R_oeis_a082615_R1.H2 := by
  intro arith no x big pal factor
  have px : 0 < x := by omega
  have two : 0 < (2:ℕ) ∧ IsPal 2 ∧ HasNext 2 := by
    refine ⟨by decide, by unfold IsPal; decide, hasNext_of_factor (by decide) ?_⟩
    exact ⟨2, by unfold IsPalPrime IsPal; decide, dvd_refl _⟩
  by_contra! disjoint
  exact extract arith big ⟨px, pal, hasNext_of_factor px factor⟩ two disjoint no

/-- Once two orbits meet, no point on their common tail is strictly
between consecutive points of the first orbit. -/
theorem converse (coalesce : OMA.R_oeis_a082615_R1.H2) : H2 := by
  rintro ⟨z, hz⟩
  have inc : StrictMono z := strictMono_nat_of_lt_succ fun i => (hz i).2.2.2.1
  have live (i : ℕ) : 0 < z i ∧ IsPal (z i) ∧ HasNext (z i) :=
    ⟨lt_of_lt_of_le (by decide : 0 < 100) (hz i).1, (hz i).2.1, (hz i).2.2.1⟩
  have meet (i : ℕ) : ∃ m n : ℕ, next^[m] (z i) = next^[n] 2 := by
    have hp := (next_spec (live i).2.2).2.2
    exact coalesce _ (hz i).1 (live i).2.1 ⟨_, hp, Nat.gcd_dvd_left _ _⟩
  obtain ⟨a, d, h₀⟩ := meet 0
  obtain ⟨b, e, h₁⟩ := meet 1
  have common : next^[e+a] (z 0) = next^[d+b] (z 1) := by
    rw [iterate_add_apply, iterate_add_apply, h₀, h₁, ← iterate_add_apply,
      ← iterate_add_apply, Nat.add_comm e d]
  have alt (i : ℕ) : ∀ t : ℕ, ∃ m : ℕ, next^[m] (z i) = z (i+2*t) := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨k, hk⟩ := (hz (i+2*t)).2.2.2.2.2.2.2.1
      exact ⟨k+1+m, by rw [iterate_add_apply, hm, show i+2*(t+1) = i+2*t+2 by omega]; exact hk⟩
  let t := next^[d+b] (z 1)
  obtain ⟨m, hm⟩ := alt 0 t
  obtain ⟨n, hn⟩ := alt 1 t
  rw [Nat.zero_add] at hm
  rw [Nat.add_comm 1] at hn
  have past : d+b < n := by
    apply (growing (live 1)).lt_iff_lt.mp
    rw [hn]
    exact lt_of_lt_of_le (by omega : t < 2*t+1) (inc.id_le _)
  have same : next^[n-(d+b)+(e+a)] (z 0) = z (2*t+1) := by
    rw [iterate_add_apply, common, ← iterate_add_apply, Nat.sub_add_cancel past.le, hn]
  have low := inc (Nat.lt_succ_self (2*t))
  have high := (hz (2*t)).2.2.2.2.1
  rw [← hm, ← same] at low high
  rw [← iterate_succ_apply' next] at high
  have := (growing (live 0)).lt_iff_lt.mp low
  have := (growing (live 0)).lt_iff_lt.mp high
  omega

end OMA.R_oeis_a082615_R1_H2_R2
