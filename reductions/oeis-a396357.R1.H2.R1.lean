import OMAReductions.R_oeis_a396357_R1

-- Credit: @ihor-sokoliuk

/-!
A pure prime power forces divisibility on every adjacent cell in the
spiral. Greedy placement also forces the preceding occurrence of every
smaller positive multiple of its base. The remaining question is
unbounded occurrence of pure powers for each prime.

The smaller-label argument extends the one in the main theorem of
reductions/oeis-a396357.R1.lean and uses its common and multiples lemmas.
-/

namespace OMA.R_oeis_a396357_R1_H2_R1

open OMA.S_oeis_a396357

/-- A power forces a full neighborhood, an ordered initial segment of the
multiples of p, and a quantitative lower bound on their count. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p : ℕ, p.Prime → ∀ k n : ℕ, a n = p^(k+1) →
      (∀ j : ℕ, Adjacent (position j) (position n) → p ∣ a j) ∧
      (∀ v : ℕ, 0 < v → p ∣ v → v < p^(k+1) → ∃ i < n, a i = v) ∧
      p^k ≤ ((Finset.range n).filter (fun i => p ∣ a i)).card + 1

/-- Arbitrarily high pure powers of every prime occur. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ k n : ℕ, B < k ∧ a n = p^(k+1)

/-- The exact threshold aspect of greediness. -/
theorem earlier_multiple {a : ℕ → ℕ}
    (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (touch : ∀ j < n, Adjacent (position j) (position n) → p ∣ a j)
    {v : ℕ} (hv : 0 < v) (hd : p ∣ v) (hlt : v < a n) : ∃ i < n, a i = v := by
  by_contra! missing
  have ok : Eligible a n v := ⟨hv,missing,fun j hj adj =>
    OMA.R_oeis_a396357_R1.common hp.one_lt hv hd (touch j hj adj)⟩
  exact (Nat.not_lt_of_ge ((g n hn).2 ok)) hlt

/-- The parent condition for one prime actually forces every positive
power, even if one only studies labels above prescribed thresholds. -/
theorem all_powers {a : ℕ → ℕ}
    (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {p : ℕ} (hp : p.Prime)
    (cluster : ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ B < a n ∧
      ∀ j < n, Adjacent (position j) (position n) → p ∣ a j) :
    ∀ k : ℕ, ∃ i, a i = p^(k+1) := by
  intro k
  obtain ⟨n,hn,gt,touch⟩ := cluster (p^(k+1))
  obtain ⟨i,_,hi⟩ := earlier_multiple g hp hn touch (pow_pos hp.pos _)
    (dvd_pow_self p (Nat.succ_ne_zero k)) gt
  exact ⟨i,hi⟩

/-- Pointwise equivalence, without assuming that unbounded multiples
have been found separately. -/
theorem cluster_iff (order : H1) {a : ℕ → ℕ} (init : a 0 = 2)
    (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {p : ℕ} (hp : p.Prime) :
    (∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ B < a n ∧
      ∀ j < n, Adjacent (position j) (position n) → p ∣ a j) ↔
    ∀ B : ℕ, ∃ k n : ℕ, B < k ∧ a n = p^(k+1) := by
  constructor
  · intro cluster B
    obtain ⟨i,hi⟩ := all_powers g hp cluster (B+1)
    exact ⟨B+1,i,by omega,hi⟩
  · intro powers B
    obtain ⟨k,n,high,hn⟩ := powers (B+2)
    have hgt : k+1 < p^(k+1) := Nat.lt_pow_self hp.one_lt
    have pos : 0 < n := by
      by_contra! h
      rw [show n = 0 by omega,init] at hn
      omega
    exact ⟨n,pos,by omega,fun j _ => (order a init g p hp k n hn).1 j⟩

/-- All powers occur in strictly increasing order of their indices.
The first index of p^(k+1) is at least p^k-1. -/
theorem ordered_indices (order : H1) {a : ℕ → ℕ} (init : a 0 = 2)
    (g : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {p : ℕ} (hp : p.Prime) (powers : ∀ B : ℕ, ∃ k n : ℕ, B < k ∧ a n = p^(k+1)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ k, a (f k) = p^(k+1) ∧ p^k ≤ f k + 1 ∧
        ∀ j : ℕ, Adjacent (position j) (position (f k)) → p ∣ a j := by
  choose f hf using all_powers g hp ((cluster_iff order init g hp).mpr powers)
  have inj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((g j (by omega)).1.2.1 i h hij)
    · exact h
    · exact False.elim ((g i (by omega)).1.2.1 j h hij.symm)
  refine ⟨f,?_,?_⟩
  · intro i j hij
    have hlt := pow_lt_pow_right₀ hp.one_lt (Nat.succ_lt_succ hij)
    obtain ⟨n,hn,e⟩ := (order a init g p hp j (f j) (hf j)).2.1 _
      (pow_pos hp.pos _) (dvd_pow_self _ (Nat.succ_ne_zero i)) hlt
    exact (inj ((hf i).trans e.symm)).trans_lt hn
  · intro k
    obtain ⟨ht,_,hcount⟩ := order a init g p hp k (f k) (hf k)
    have hle := Finset.card_filter_le (Finset.range (f k)) (fun i => p ∣ a i)
    rw [Finset.card_range] at hle
    exact ⟨hf k,by omega,ht⟩

theorem main : H1 → H2 → OMA.R_oeis_a396357_R1.H2 := by
  intro order powers a init g p hp _
  exact (cluster_iff order init g hp).mpr (powers a init g p hp)

/-- Conversely the parent's multiplicity hypothesis is automatic. -/
theorem converse (cluster : OMA.R_oeis_a396357_R1.H2) : H2 := by
  intro a init g p hp B
  have h := cluster a init g p hp (OMA.R_oeis_a396357_R1.multiples init g p hp.pos)
  obtain ⟨i,hi⟩ := all_powers g hp h (B+1)
  exact ⟨B+1,i,by omega,hi⟩

end OMA.R_oeis_a396357_R1_H2_R1
