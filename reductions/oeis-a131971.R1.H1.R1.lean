import OMAReductions.R_oeis_a131971_R1
import Mathlib

/-!
# A131971 by backward admissibility

Read a terminal triple from oldest to newest. Each backward step first
checks that the newest entry is below the current modulus. It then recovers
the discarded entry by modular subtraction. The recursive test uses only
the terminal triple and its depth. It ends with an exact seed test.

The finite-set transition preserves the number of admissible triples,
including for boxes containing the exceptional initial indices.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_oeis_a131971_R1_H1_R1

open Finset OMA.S_oeis_a131971

/-- The remaining reachability assertion does not use a forward sequence.
The index of the newest entry of a depth-t triple is t+2. -/
def H1 : Prop :=
  let V := Nat.rec (motive := fun _ => (ℕ × ℕ × ℕ) → Prop)
    (fun z => z = (1, 1, 1))
    (fun i prev z =>
      let m := i + 3
      z.2.2 < m ∧ prev ((z.2.2 + m - (z.2.1 + z.1) % m) % m, z.1, z.2.1))
  ∀ k N : ℕ, ∃ t x y : ℕ, N ≤ t ∧ V t (x, y, k)

/-- A one-step image has the original cardinality. A terminal triple has a
predecessor in the given set precisely when its forced predecessor belongs. -/
def H2 : Prop := ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x ∈ S, x.1 < m) →
  let f := fun x : ℕ × ℕ × ℕ => (x.2.1, x.2.2, (x.2.2 + x.2.1 + x.1) % m)
  let back := fun z : ℕ × ℕ × ℕ =>
    ((z.2.2 + m - (z.2.1 + z.1) % m) % m, z.1, z.2.1)
  (S.image f).card = S.card ∧
  (∀ z, z ∈ S.image f ↔ z.2.2 < m ∧ back z ∈ S) ∧
  (∀ x ∈ S, back (f x) = x)

/-- Propagate any finite family in the admissible box at index b.
After t steps the exact backward test selects just as many triples. -/
theorem survivors (inv : H2) (b : ℕ) (S : Finset (ℕ × ℕ × ℕ))
    (seed : (ℕ × ℕ × ℕ) → Prop) (hs : ∀ z, seed z ↔ z ∈ S)
    (hbox : ∀ z ∈ S, z.1 < max 2 b ∧ z.2.1 < max 2 (b + 1) ∧ z.2.2 < max 2 (b + 2)) :
    let V := Nat.rec (motive := fun _ => (ℕ × ℕ × ℕ) → Prop) seed
      (fun i prev z =>
        let m := b + i + 3
        z.2.2 < m ∧ prev ((z.2.2 + m - (z.2.1 + z.1) % m) % m, z.1, z.2.1))
    ∀ t : ℕ, ∃ T : Finset (ℕ × ℕ × ℕ), T.card = S.card ∧
      (∀ z, V t z ↔ z ∈ T) ∧
      ∀ z ∈ T, z.1 < max 2 (b + t) ∧ z.2.1 < max 2 (b + t + 1) ∧
        z.2.2 < max 2 (b + t + 2) := by
  intro V t
  induction t with
  | zero => exact ⟨S, rfl, hs, hbox⟩
  | succ t ih =>
    obtain ⟨T, hcard, spec, box⟩ := ih
    let m := b + t + 3
    let f := fun x : ℕ × ℕ × ℕ => (x.2.1, x.2.2, (x.2.2 + x.2.1 + x.1) % m)
    let back := fun z : ℕ × ℕ × ℕ =>
      ((z.2.2 + m - (z.2.1 + z.1) % m) % m, z.1, z.2.1)
    have hm : 0 < m := by unfold m; omega
    have good (x) (hx : x ∈ T) : x.1 < m := by
      have := (box x hx).1
      unfold m
      omega
    have step := inv m hm T good
    refine ⟨T.image f, step.1.trans hcard, ?_, ?_⟩
    · intro z
      change (z.2.2 < m ∧ V t (back z)) ↔ z ∈ T.image f
      rw [spec]
      exact (step.2.1 z).symm
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨_, hmid, hlast⟩ := box x hx
      have hnew := Nat.mod_lt (x.2.2 + x.2.1 + x.1) hm
      dsimp only [f]
      unfold m at *
      omega

/-- A full initial box has exactly this many survivors at every depth.
In particular, from b ≥ 2 the count is b(b+1)(b+2). -/
theorem box_count (inv : H2) (b t : ℕ) :
    let V := Nat.rec (motive := fun _ => (ℕ × ℕ × ℕ) → Prop)
      (fun z => z.1 < max 2 b ∧ z.2.1 < max 2 (b + 1) ∧ z.2.2 < max 2 (b + 2))
      (fun i prev z =>
        let m := b + i + 3
        z.2.2 < m ∧ prev ((z.2.2 + m - (z.2.1 + z.1) % m) % m, z.1, z.2.1))
    {z | V t z}.ncard = max 2 b * (max 2 (b + 1) * max 2 (b + 2)) := by
  intro V
  let S := range (max 2 b) ×ˢ (range (max 2 (b + 1)) ×ˢ range (max 2 (b + 2)))
  let seed := fun z : ℕ × ℕ × ℕ =>
    z.1 < max 2 b ∧ z.2.1 < max 2 (b + 1) ∧ z.2.2 < max 2 (b + 2)
  have hs (z) : seed z ↔ z ∈ S := by simp [seed, S]
  obtain ⟨T, hcard, spec, _⟩ := survivors inv b S seed hs (fun z hz => (hs z).mpr hz) t
  have eq : {z | V t z} = (↑T : Set (ℕ × ℕ × ℕ)) := Set.ext spec
  rw [eq, Set.ncard_coe_finset, hcard]
  simp [S]

theorem entry_bound (t : ℕ) : a t < max 2 t := by
  match t with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | n + 3 =>
    rw [a]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (le_max_right _ _)

/-- There is precisely one terminal triple passing the seed test, even at depth zero. -/
theorem orbit_iff (inv : H2) :
  let V := Nat.rec (motive := fun _ => (ℕ × ℕ × ℕ) → Prop)
    (fun z => z = (1, 1, 1))
    (fun i prev z =>
      let m := i + 3
      z.2.2 < m ∧ prev ((z.2.2 + m - (z.2.1 + z.1) % m) % m, z.1, z.2.1))
  ∀ (t : ℕ) (z : ℕ × ℕ × ℕ), V t z ↔ z = (a t, a (t + 1), a (t + 2)) := by
  intro V t
  induction t with
  | zero =>
    intro z
    change z = (1, 1, 1) ↔ z = (a 0, a 1, a 2)
    simp [a]
  | succ t ih =>
    let m := t + 3
    let w := (a t, a (t + 1), a (t + 2))
    let S : Finset (ℕ × ℕ × ℕ) := {w}
    let f := fun x : ℕ × ℕ × ℕ => (x.2.1, x.2.2, (x.2.2 + x.2.1 + x.1) % m)
    let back := fun z : ℕ × ℕ × ℕ =>
      ((z.2.2 + m - (z.2.1 + z.1) % m) % m, z.1, z.2.1)
    have good (x) (hx : x ∈ S) : x.1 < m := by
      have e : x = w := mem_singleton.mp hx
      rw [e]
      change a t < t + 3
      have := entry_bound t
      omega
    have step := inv m (by unfold m; omega) S good
    have next : f w = (a (t + 1), a (t + 2), a (t + 3)) := by
      simp only [a, f, w, m]
    intro z
    have test : z ∈ S.image f ↔ z.2.2 < m ∧ back z ∈ S := step.2.1 z
    simp only [S, image_singleton, mem_singleton, next] at test
    change (z.2.2 < m ∧ V t (back z)) ↔ z = (a (t + 1), a (t + 2), a (t + 3))
    rw [ih]
    exact test.symm

theorem converse (inv : H2) (hits : OMA.R_oeis_a131971_R1.H1) : H1 := by
  intro k N
  obtain ⟨i, hi, eq⟩ := hits k (N + 10) (Or.inr (by omega))
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t + 2 := ⟨i - 2, by omega⟩
  refine ⟨t, a t, a (t + 1), by omega, ?_⟩
  exact (orbit_iff inv t _).mpr (by rw [eq])

theorem main : H1 → H2 → OMA.R_oeis_a131971_R1.H1 := by
  intro reach inv k N _
  obtain ⟨t, x, y, ht, ok⟩ := reach k N
  have eq : (x, y, k) = (a t, a (t + 1), a (t + 2)) := (orbit_iff inv t _).mp ok
  exact ⟨t + 2, by omega, (congrArg (fun z => z.2.2) eq).symm⟩

end OMA.R_oeis_a131971_R1_H1_R1

