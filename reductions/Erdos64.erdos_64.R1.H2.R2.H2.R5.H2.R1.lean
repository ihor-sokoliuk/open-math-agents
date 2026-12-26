import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R5
import Mathlib

/-!
Credit: @ihor-sokoliuk
Source for the local exception: https://github.com/lefttosolve2/open-math-agents/pull/142414

Here w is a directed crossing indicator and d is crossing degree. The score
counts each crossing edge twice. A tied vertex has crossing degree two.
H1 allows another cut of the same maximum size and up to two noncrossing
edges of the cycle. This is a sufficient condition for the parent claim.
-/

open SimpleGraph
open scoped SimpleGraph

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5_H2_R1

def H1 : Prop := ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 4) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∃ v : V, ¬ ((∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∧
      ∃ f : Fin 5 ↪ V, f 0 = v ∧ ∀ j : Fin 5,
        G.Adj (f j) (f (j+1)) ∧ ¬ ∃ z, G.Adj (f j) z ∧ G.Adj z (f (j+1)))) →
  let w := fun (c : V → Bool) (v x : V) => if G.Adj v x ∧ c v ≠ c x then 1 else (0 : ℕ)
  let d := fun c v => ∑ x, w c v x
  let t := fun c v => ∑ x, if d c x = 2 then w c v x else 0
  ∀ c : V → Bool, (∀ a, (∑ v, d a v) ≤ ∑ v, d c v) →
  (∀ v, 2 ≤ d c v ∧ d c v ≤ 4) →
  (∀ v x, w c v x = 1 → d c x = 2 → 3 ≤ d c v) →
  (∀ v x y, d c v = 3 → w c v x = 1 → w c v y = 1 →
    d c x = 2 → d c y = 2 → x ≠ y → G.Adj x y) →
  (∀ v, t c v + 4 ≤ 2 * d c v) →
  (∀ v y, w c v y = 1 → d c v = 3 → t c v = 2 → d c y = 3 → t c y ≠ 2) →
  28 * Fintype.card V ≤ 11 * ∑ v, d c v →
  ∃ (a : V → Bool) (T : Set (Sym2 V)), (∑ v, d a v) = ∑ v, d c v ∧ T.ncard ≤ 2 ∧
    ∃ k : ℕ, 2 ≤ k ∧ ∃ f : Fin (2^k) ↪ V, ∀ i j, (cycleGraph (2^k)).Adj i j →
      G.Adj (f i) (f j) ∧ (a (f i) ≠ a (f j) ∨ s(f i, f j) ∈ T)

def H2 : Prop := ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 4) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
  let w := fun (c : V → Bool) (v x : V) => if G.Adj v x ∧ c v ≠ c x then 1 else (0 : ℕ)
  let d := fun c v => ∑ x, w c v x
  let t := fun c v => ∑ x, if d c x = 2 then w c v x else 0
  ∀ c : V → Bool, (∀ a, (∑ v, d a v) ≤ ∑ v, d c v) →
  (∀ v, 2 ≤ d c v ∧ d c v ≤ 4) ∧
  (∀ v x, w c v x = 1 → d c x = 2 → 3 ≤ d c v) ∧
  (∀ v x y, d c v = 3 → w c v x = 1 → w c v y = 1 →
    d c x = 2 → d c y = 2 → x ≠ y → G.Adj x y) ∧
  (∀ v, t c v + 4 ≤ 2 * d c v) ∧
  (∀ v y, w c v y = 1 → d c v = 3 → t c v = 2 → d c y = 3 → t c y ≠ 2) ∧
  28 * Fintype.card V ≤ 11 * ∑ v, d c v

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5.H2 := by
  classical
  intro h1 h2 V G _ _ hn hreg hc4 he
  let w := fun (c : V → Bool) (v x : V) => if G.Adj v x ∧ c v ≠ c x then 1 else (0 : ℕ)
  let d := fun c v => ∑ x, w c v x
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ (fun a => ∑ v, d a v)
    (Finset.univ_nonempty : (Finset.univ : Finset (V → Bool)).Nonempty)
  have hm (a : V → Bool) : (∑ v, d a v) ≤ ∑ v, d c v := hc a (Finset.mem_univ _)
  obtain ⟨hdeg, htie, hpair, hinc, hsep, hbound⟩ := h2 V G hreg hc4 c hm
  obtain ⟨_, _, _, _, k, hk, f, hf⟩ := h1 V G hn hreg hc4 he c hm hdeg htie hpair hinc hsep hbound
  exact ⟨k, hk, isContained_iff_exists_le_comap.mpr ⟨f, fun i j h => (hf i j h).1⟩⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5_H2_R1

