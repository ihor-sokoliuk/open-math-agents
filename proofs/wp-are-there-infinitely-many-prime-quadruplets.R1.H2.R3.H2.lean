import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R3

/-!
# Complete periods and reflective root counts

Credit: @ihor-sokoliuk
-/

open Finset

namespace QuadCRT

-- Credit: @ihor-sokoliuk
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/359649
-- Adapted from proofs/oeis-a182481.R1.H2.R2.H2.lean for half-open intervals.
lemma same_point (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (b x y : ℕ) (hx : x ∈ Ico b (b + ∏ p ∈ S, p))
    (hy : y ∈ Ico b (b + ∏ p ∈ S, p))
    (h : ∀ p ∈ S, x % p = y % p) : x = y := by
  have aux (u v : ℕ) (hu : u ∈ Ico b (b + ∏ p ∈ S, p))
      (hv : v ∈ Ico b (b + ∏ p ∈ S, p)) (huv : u < v)
      (he : ∀ p ∈ S, u % p = v % p) : False := by
    have hd : (∏ p ∈ S, p) ∣ v-u := prod_primes_dvd _
      (fun p h => (hp p h).prime) (fun p h => (Nat.modEq_iff_dvd' huv.le).mp (he p h))
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) hd
    rw [mem_Ico] at hu hv
    omega
  exact le_antisymm (le_of_not_gt (fun e => aux _ _ hy hx e (fun p hp => (h p hp).symm)))
    (le_of_not_gt (fun e => aux _ _ hx hy e h))

lemma period (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (b : ℕ)
    (F : ℕ → Finset ℕ) (hf : ∀ p, F p ⊆ range p) :
    ((Ico b (b + ∏ p ∈ S, p)).filter (fun k => ∀ p ∈ S, k % p ∈ F p)).card =
      ∏ p ∈ S, (F p).card := by
  let I := Ico b (b + ∏ p ∈ S, p)
  let f : ℕ → (∀ p ∈ S, ℕ) := fun k p _ => k % p
  have inj : Set.InjOn f I := by
    intro x hx y hy he
    exact same_point S hp b x y hx hy (fun p h => congrFun (congrFun he p) h)
  have surj : Set.SurjOn f I (S.pi (fun p => range p)) := by
    apply Finset.surjOn_of_injOn_of_card_le f _ inj
    · simp [I, Finset.card_pi]
    · exact fun k _ => mem_pi.mpr fun p h => mem_range.mpr (Nat.mod_lt k (hp p h).pos)
  rw [← Finset.card_pi]
  refine card_bij (fun k _ => f k) (fun k hk => mem_pi.mpr (mem_filter.mp hk).2)
    (fun _ hx _ hy h => inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h) ?_
  intro y hy
  obtain ⟨k,hk,he⟩ := surj (show y ∈ S.pi (fun p => range p) from
    mem_pi.mpr fun p h => hf p (mem_pi.mp hy p h))
  refine ⟨k,mem_filter.mpr ⟨hk,?_⟩,he⟩
  exact mem_pi.mp (he.symm ▸ hy : f k ∈ S.pi F)

lemma reflected (d k r : ℕ) (hr : r < d) :
    d ∣ k+r+1 ↔ r = d-1-k%d := by
  have hm := Nat.mod_lt k (by omega : 0 < d)
  have eq : k+r+1 = d*(k/d) + (k%d+r+1) := by
    have := Nat.mod_add_div k d
    omega
  rw [eq, Nat.dvd_add_right (Nat.dvd_mul_right d (k/d))]
  constructor
  · intro h
    have h₁ := Nat.le_of_dvd (by omega) h
    have h₂ := Nat.dvd_sub h (dvd_refl d)
    by_cases hh : k%d+r+1 = d
    · omega
    have := Nat.le_of_dvd (by omega) h₂
    omega
  · intro h
    rw [show k%d+r+1 = d by omega]

lemma shift_count (N d r : ℕ) (hr : r < d) :
    ((range N).filter fun k => d ∣ k+r+1).card = (N+r)/d := by
  induction N with
  | zero => simp [Nat.div_eq_of_lt hr]
  | succ N ih =>
    rw [Nat.succ_add,Nat.succ_div]
    simp [range_add_one, filter_insert, apply_ite card, card_insert_of_notMem, ih, add_ite]

lemma reflected_count (d : ℕ) (hd : 0 < d) (P : ℕ → Prop) [DecidablePred P]
    (href : ∀ k r, d ∣ k+r+1 → (P k ↔ P r)) (N : ℕ) :
    ((range N).filter P).card = ∑ r ∈ (range d).filter P, (N+r)/d := by
  let B := (range d).filter P
  have ind (k : ℕ) : (if P k then 1 else 0 : ℕ) =
      ∑ r ∈ B, if d ∣ k+r+1 then 1 else 0 := by
    let a := d-1-k%d
    have ha : a < d := by unfold a; omega
    have he := href k a ((reflected d k a ha).mpr rfl)
    rw [sum_congr (s₁ := B) (s₂ := B) (g := fun r => if r = a then 1 else 0)
      rfl (fun r hr => by simp only [reflected d k r (mem_range.mp (mem_filter.mp hr).1),a])]
    simp [B,ha,he]
  have h := sum_congr (s₁:=range N) rfl fun k _ => ind k
  rw [sum_comm] at h
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (sum_congr rfl fun r hr => shift_count N d r (mem_range.mp (mem_filter.mp hr).1))

end QuadCRT

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R3.H2 := by
  refine ⟨?_,QuadCRT.reflected_count⟩
  intro S hp P inst hP
  have h := QuadCRT.period S hp 0 (fun p => (range p).filter (P p)) (fun p => filter_subset _ _)
  rw [zero_add,Nat.Ico_zero_eq_range] at h
  refine Eq.trans ?_ h
  apply congrArg Finset.card
  refine filter_congr fun k _ => ?_
  simp only [mem_filter,mem_range]
  exact ⟨fun H p h => ⟨Nat.mod_lt k (hp p h).pos,(hP p h k).mpr (H p h)⟩,
    fun H p h => (hP p h k).mp (H p h).2⟩

