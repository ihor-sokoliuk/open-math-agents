import OMAReductions.R_oeis_a182481_R1_H2_R2

/-!
# Complete periods of simultaneous congruence tests

Credit: @ihor-sokoliuk

Injectivity of a full residue vector follows from divisibility by the
product of its distinct prime moduli. Equal finite sizes give surjectivity.
-/

open Finset

namespace TwinResidues

lemma same_point (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (b x y : ℕ) (hx : x ∈ Ioc b (b + ∏ p ∈ S, p))
    (hy : y ∈ Ioc b (b + ∏ p ∈ S, p))
    (h : ∀ p ∈ S, x % p = y % p) : x = y := by
  have aux (u v : ℕ) (hu : u ∈ Ioc b (b + ∏ p ∈ S, p))
      (hv : v ∈ Ioc b (b + ∏ p ∈ S, p)) (huv : u < v)
      (he : ∀ p ∈ S, u % p = v % p) : False := by
    have hd : (∏ p ∈ S, p) ∣ v-u := prod_primes_dvd _
      (fun p h => (hp p h).prime) (fun p h => (Nat.modEq_iff_dvd' huv.le).mp (he p h))
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) hd
    rw [mem_Ioc] at hu hv
    omega
  exact le_antisymm (le_of_not_gt (fun e => aux _ _ hy hx e (fun p hp => (h p hp).symm)))
    (le_of_not_gt (fun e => aux _ _ hx hy e h))

lemma period (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (b : ℕ)
    (F : ℕ → Finset ℕ) (hf : ∀ p, F p ⊆ range p) :
    ((Ioc b (b + ∏ p ∈ S, p)).filter (fun k => ∀ p ∈ S, k % p ∈ F p)).card =
      ∏ p ∈ S, (F p).card := by
  let I := Ioc b (b + ∏ p ∈ S, p)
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

end TwinResidues

theorem OMA.solution : OMA.R_oeis_a182481_R1_H2_R2.H2 := by
  intro S hp P inst b
  have h := TwinResidues.period S hp b (fun p => (range p).filter fun a : ℕ => P p a)
    (fun p => filter_subset _ _)
  refine Eq.trans ?_ h
  apply congrArg Finset.card
  refine filter_congr fun k _ => ?_
  simp only [mem_filter,mem_range]
  have e (p : ℕ) : ((k % p : ℕ) : ZMod p) = k := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_mod]
  simp only [e]
  exact ⟨fun H p h => ⟨Nat.mod_lt k (hp p h).pos, H p h⟩,fun H p h => (H p h).2⟩

