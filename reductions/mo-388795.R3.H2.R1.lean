import OMAReductions.R_mo_388795_R3

/-!
# First violations of subadditivity for the quadratic prime count

Minimize first by total and then by the cut. The excess is exactly one.
Shortening either summand and moving the cut left give strict suffix and
prefix inequalities. These force precise endpoint tests and a preceding
diagonal of prefix minima. The length 97 boundary becomes a problem
about the simultaneous primality of 25 quadratic values.

The prefix decomposition uses splitPrefix from the parent by ordinarybob.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_mo_388795_R3_H2_R1

open OMA.S_mo_388795 (C)
open OMA.R_mo_388795_R3 (splitPrefix)

set_option maxHeartbeats 2500000 in
theorem base_counts : 24 ≤ C 1 97 ∧ C 1 194 ≤ C 1 97 + C 1 97 := by
  have lower : 24 ≤ C 1 97 := by
    let A : Finset ℕ := {1,2,3,6,7,10,15,19,22,27,31,34,39,42,51,54,55,67,70,75,79,82,90,94}
    have card : A.card = 24 := by decide +kernel
    rw [← card]
    apply Finset.card_le_card
    intro n hn
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter]
  have upper : C 98 194 ≤ 24 := by
    let S := (Finset.Icc 98 194).filter fun n => Nat.Coprime ((n^2-n+4)/2) 510
    have hcard : S.card ≤ 24 := by decide +kernel
    refine le_trans (Finset.card_le_card ?_) hcard
    intro n hn
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hi, hp.coprime_iff_not_dvd.mpr ?_⟩
    intro hd
    have hh := Nat.le_of_dvd (by decide : 0 < 510) hd
    have hbig : n * 98 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hi).1
    have := (Finset.mem_Icc.mp hi).1
    omega
  have hs := splitPrefix 97 97
  rw [show (97:ℕ)+97 = 194 by rfl, show (97:ℕ)+1 = 98 by rfl] at hs
  refine ⟨lower, ?_⟩
  rw [hs]
  exact Nat.add_le_add_left (upper.trans lower) _

theorem prefix_step (n : ℕ) :
    C 1 (n+1) = C 1 n + if (((n+1)^2 - (n+1) + 4) / 2).Prime then 1 else 0 := by
  rw [splitPrefix n 1]
  congr 1
  unfold C
  rw [Finset.Icc_self, Finset.filter_singleton]
  split <;> simp

theorem prime_step {n : ℕ} (hn : 0 < n) :
    C 1 n = C 1 (n-1) + if ((n^2-n+4)/2).Prime then 1 else 0 := by
  simpa only [Nat.sub_add_cancel hn] using prefix_step (n-1)

theorem window_diff {n d : ℕ} (hd : d ≤ n) :
    C 1 n - C 1 (n-d) = C (n-d+1) n := by
  have h := splitPrefix (n-d) d
  rw [Nat.sub_add_cancel hd] at h
  omega

theorem residue {n : ℕ} (hn : 97 ≤ n) (hp : ((n^2-n+4)/2).Prime) :
    n % 60 ∈ ({6,7,10,15,19,22,27,30,31,34,39,42,46,51,54,55} : Finset ℕ) := by
  have hbig : 47 < (n^2-n+4)/2 := by
    have hh : n * 97 ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left n hn
    omega
  have hc : Nat.Coprime ((n^2-n+4)/2) 30 :=
    hp.coprime_iff_not_dvd.mpr (by intro hd; have := Nat.le_of_dvd (by decide : 0 < 30) hd; omega)
  have hm : ((n^2-n+4)/2)%30 = (((n%60)^2 - n%60 + 4)/2)%30 := by
    have h1 : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_self _
    have h2 : n%60 ≤ (n%60)^2 := by rw [sq]; exact Nat.le_mul_self _
    have h3 := Nat.pow_mod n 2 60
    omega
  have table : ∀ r : Fin 60, Nat.Coprime (((r.val^2-r.val+4)/2)%30) 30 →
      r.val ∈ ({6,7,10,15,19,22,27,30,31,34,39,42,46,51,54,55} : Finset ℕ) := by decide +kernel
  apply table ⟨n%60, Nat.mod_lt _ (by decide)⟩
  change Nat.Coprime ((((n%60)^2-n%60+4)/2)%30) 30
  rwa [← hm, ZMod.coprime_mod_iff_coprime]

/-- At the boundary, exclude a collection of at least 25 indices containing the final
one and surviving every prime divisor through 47. The desired factor is proper. -/
def H1 : Prop := ∀ b : ℕ, 97 < b → ¬ ((b^2-b+4)/2).Prime →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc (b+1) (b+97) → 25 ≤ S.card → b+97 ∈ S →
    (∀ n ∈ S, n % 60 ∈ ({6,7,10,15,19,22,27,30,31,34,39,42,46,51,54,55} : Finset ℕ)) →
    (∀ n ∈ S, ∀ p : ℕ, p.Prime → p ≤ 47 → ¬p ∣ (n^2-n+4)/2) →
    ∃ n ∈ S, ∃ p : ℕ, p.Prime ∧ 47 < p ∧ p < (n^2-n+4)/2 ∧ p ∣ (n^2-n+4)/2

/-- The remaining width is strictly larger than 97. Both ends of the
translated block are prime indices. Bound only its strict interior, under
the three block comparisons and the full preceding diagonal condition. -/
def H2 : Prop := ∀ x y : ℕ, 97 < x → x ≤ y →
    let P (n : ℕ) := ((n^2-n+4)/2).Prime
    ¬P x → ¬P y → P (y+1) → P (x+y) →
    (y+1) % 60 ∈ ({6,7,10,15,19,22,27,30,31,34,39,42,46,51,54,55} : Finset ℕ) →
    (x+y) % 60 ∈ ({6,7,10,15,19,22,27,30,31,34,39,42,46,51,54,55} : Finset ℕ) →
    (∀ d, 0 < d → d+97 ≤ x → C (x-d+1) x < C (x+y-d+1) (x+y)) →
    (∀ d, 0 < d → d+97 ≤ y → C (y-d+1) y < C (x+y-d+1) (x+y)) →
    (∀ d, 0 < d → d+97 ≤ x → C (x-d+1) x < C (y+1) (y+d)) →
    (∀ i j, 97 ≤ i → 97 ≤ j → i+j+1 = x+y → C 1 x + C 1 y ≤ C 1 i + C 1 j) →
    C (y+2) (x+y-1) + 2 ≤ C 1 x

/-- First violation by total, breaking ties by the first summand.
The conclusion includes the entire preceding diagonal. -/
def H3 : Prop := ∀ (f : ℕ → ℕ),
  (∀ n, f n ≤ f (n+1) ∧ f (n+1) ≤ f n + 1) →
  f 194 ≤ f 97 + f 97 →
  (∃ a b, 97 ≤ a ∧ 97 ≤ b ∧ f a + f b < f (a+b)) →
  ∃ x y, 97 ≤ x ∧ x ≤ y ∧ 97 < y ∧
    f (x+y) = f x + f y + 1 ∧
    f (x+y) = f (x+y-1) + 1 ∧ f y = f (y-1) ∧
    (97 < x → f x = f (x-1) ∧ f (y+1) = f y + 1) ∧
    (∀ d, 0 < d → d+97 ≤ x → f x - f (x-d) < f (x+y) - f (x+y-d)) ∧
    (∀ d, 0 < d → d+97 ≤ y → f y - f (y-d) < f (x+y) - f (x+y-d)) ∧
    (∀ d, 0 < d → d+97 ≤ x → f x - f (x-d) < f (y+d) - f y) ∧
    (∀ i j, 97 ≤ i → 97 ≤ j → i+j+1 = x+y → f x + f y ≤ f i + f j)

theorem rise {n : ℕ} (hn : 0 < n) (h : C 1 n = C 1 (n-1) + 1) :
    ((n^2-n+4)/2).Prime := by
  by_contra hno
  have he := prime_step hn
  rw [if_neg hno] at he
  omega

theorem flat {n : ℕ} (hn : 0 < n) (h : C 1 n = C 1 (n-1)) :
    ¬ ((n^2-n+4)/2).Prime := by
  intro hp
  have he := prime_step hn
  rw [if_pos hp] at he
  omega

theorem boundary (h1 : H1) {y : ℕ} (hy : 97 < y)
    (hf : C 1 y = C 1 (y-1)) (ht : C 1 (97+y) = C 1 (97+y-1) + 1)
    (he : C 1 (97+y) = C 1 97 + C 1 y + 1) : False := by
  let S := (Finset.Icc (y+1) (y+97)).filter (fun n => ((n^2-n+4)/2).Prime)
  have hc : 25 ≤ S.card := by
    change 25 ≤ C (y+1) (y+97)
    rw [add_comm 97 y] at he
    have hsplit := splitPrefix y 97
    have := base_counts.1
    omega
  have hm {n} (h : n ∈ S) : 97 ≤ n ∧ ((n^2-n+4)/2).Prime := by
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp h
    exact ⟨by have := (Finset.mem_Icc.mp hi).1; omega, hp⟩
  have hend : y+97 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
    rw [add_comm y 97]
    exact rise (by omega) ht
  have hs (n) (hn : n ∈ S) (p : ℕ) (hp : p.Prime) (hle : p ≤ 47) :
      ¬p ∣ (n^2-n+4)/2 := by
    intro hd
    have hng := (hm hn).1
    have hn2 : n * 97 ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hng
    have := (Nat.prime_dvd_prime_iff_eq hp (hm hn).2).mp hd
    omega
  obtain ⟨n, hn, p, hp, _, hlt, hd⟩ :=
    h1 y hy (flat (by omega) hf) S (Finset.filter_subset _ _) hc hend
      (fun _ h => residue (hm h).1 (hm h).2) hs
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp (hm hn).2).mp hd)

theorem main : H1 → H2 → H3 → OMA.R_mo_388795_R3.H2 := by
  intro h1 h2 h3 a b ha hab
  by_contra! hbad
  have hstep (n : ℕ) : C 1 n ≤ C 1 (n+1) ∧ C 1 (n+1) ≤ C 1 n + 1 := by
    rw [prefix_step]
    split <;> omega
  obtain ⟨x, y, hx, hxy, hy, he, ht, hy0, h1step, hsx, hsy, hs, hdiag⟩ :=
    h3 (C 1) hstep base_counts.2 ⟨a, b, ha, ha.trans hab, hbad⟩
  rcases hx.eq_or_lt with hxe | hx'
  · subst x
    exact boundary h1 hy hy0 ht he
  obtain ⟨hx0, hy1⟩ := h1step hx'
  have hpx := flat (by omega) hx0
  have hpy := flat (by omega) hy0
  have hpt := rise (by omega) ht
  have hps := rise (show 0 < y+1 by omega) (by simpa only [Nat.add_sub_cancel] using hy1)
  have hbound : C (y+2) (x+y-1) + 2 ≤ C 1 x := by
    apply h2 x y hx' hxy hpx hpy hps hpt (residue (by omega) hps) (residue (by omega) hpt)
    · intro d hd hl
      have hh := hsx d hd hl
      rw [window_diff (by omega : d ≤ x), window_diff (by omega : d ≤ x+y)] at hh
      exact hh
    · intro d hd hl
      have hh := hsy d hd hl
      rw [window_diff (by omega : d ≤ y), window_diff (by omega : d ≤ x+y)] at hh
      exact hh
    · intro d hd hl
      have hh := hs d hd hl
      rw [window_diff (by omega : d ≤ x), splitPrefix y d, Nat.add_sub_cancel_left] at hh
      exact hh
    · exact hdiag
  have hspl := splitPrefix (y+1) (x-2)
  rw [show y+1+(x-2) = x+y-1 by omega, show y+1+1 = y+2 by omega] at hspl
  omega

end OMA.R_mo_388795_R3_H2_R1
