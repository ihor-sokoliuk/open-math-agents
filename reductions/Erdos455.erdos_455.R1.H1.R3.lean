import OMAReductions.R_Erdos455_erdos_455_R1
import Mathlib

/-!
# Erdős 455, directed spacings of exceptional gaps

Credit: @ihor-sokoliuk

Discard the first two indices. The exceptional values in increasing order
alternate between 2 and 4 modulo 6. Count only successive exceptional values
with orientation 2 to 4 and a fixed spacing. The cutoff is on the larger value.
-/

namespace OMA.R_Erdos455_erdos_455_R1_H1_R3

open Filter

/-- The remaining density input. The spacing t is fixed before D tends to infinity.
Primes separated by gaps divisible by three may intervene in the pattern. -/
def H1 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    let S := {x : ℕ | ¬ 3 ∣ x ∧ ∃ n, 2 ≤ n ∧ q (n + 1) - q n = x}
    ∀ t : ℕ, t % 6 = 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop,
      ({x : ℕ | x ∈ S ∧ x % 6 = 2 ∧ x + t ∈ S ∧ (x + t) % 6 = 4 ∧ x + t ≤ D ∧
          ∀ z ∈ S, x < z → z < x + t → False}.ncard : ℝ) ≤ ε * D

/-- Consecutive exceptional gap values have complementary nonzero residues. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    let S := {x : ℕ | ¬ 3 ∣ x ∧ ∃ n, 2 ≤ n ∧ q (n + 1) - q n = x}
    (∀ x ∈ S, x % 6 = 2 ∨ x % 6 = 4) ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → z < y → False) →
      x % 6 + y % 6 = 6)

/-- With no two distinct elements less than L apart, division by L
injects a bounded set into the set of bin indices. -/
lemma separated_count {B : Set ℕ} {D L : ℕ} (hL : 0 < L)
    (hb : ∀ x ∈ B, x ≤ D)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x < y → y - x < L → False) :
    B.ncard ≤ D / L + 1 := by
  rw [← Set.ncard_Iic_nat (D / L)]
  refine Set.ncard_le_ncard_of_injOn (s := B) (t := Set.Iic (D / L)) (fun x => x / L)
    (fun x hx => Nat.div_le_div_right (hb x hx)) ?_ (Set.finite_Iic _)
  intro x hx y hy he
  change x / L = y / L at he
  have hx' := Nat.mod_add_div x L
  have hy' := Nat.mod_add_div y L
  rw [he] at hx'
  have hxm := Nat.mod_lt x hL
  have hym := Nat.mod_lt y hL
  rcases lt_trichotomy x y with h | h | h
  · exact (hs x hx y hy h (by omega)).elim
  · exact h
  · exact (hs y hy x hx h (by omega)).elim

/-- If the labels alternate, any two sufficiently close equal labels have
at least one endpoint in a short directed 2-to-4 pair. -/
lemma short_pair {S N : Set ℕ} {D L : ℕ}
    (hres : ∀ x ∈ S, x % 6 = 2 ∨ x % 6 = 4)
    (halt : ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → z < y → False) →
      x % 6 + y % 6 = 6)
    (hnear : ∀ x ∈ S, ∀ y ∈ S, x < y → y ≤ D → y - x < L →
      x % 6 = 2 → y % 6 = 4 → (∀ z ∈ S, x < z → z < y → False) → x ∈ N ∧ y ∈ N)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) (hd : y ≤ D)
    (he : x % 6 = y % 6) (hl : y - x < L) : x ∈ N ∨ y ∈ N := by
  classical
  rcases hres x hx with h | h
  · let A := (Finset.Ioc x y).filter (· ∈ S)
    have ha : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxy, le_rfl⟩, hy⟩
    let a := A.min' ⟨y, ha⟩
    obtain ⟨hb, has⟩ := Finset.mem_filter.mp (A.min'_mem ⟨y, ha⟩)
    obtain ⟨hxa, hay⟩ : x < a ∧ a ≤ y := Finset.mem_Ioc.mp hb
    have hnone : ∀ z ∈ S, x < z → z < a → False := by
      intro z hz hxz hza
      exact hza.not_ge (A.min'_le z
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxz, hza.le.trans hay⟩, hz⟩))
    have hh := halt x hx a has hxa hnone
    exact Or.inl (hnear x hx a has hxa (hay.trans hd) (by omega) h (by omega) hnone).1
  · let B := (Finset.Ico x y).filter (· ∈ S)
    have hb : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hxy⟩, hx⟩
    let b := B.max' ⟨x, hb⟩
    obtain ⟨ha, hbs⟩ := Finset.mem_filter.mp (B.max'_mem ⟨x, hb⟩)
    obtain ⟨hxb, hby⟩ : x ≤ b ∧ b < y := Finset.mem_Ico.mp ha
    have hnone : ∀ z ∈ S, b < z → z < y → False := by
      intro z hz hbz hzy
      exact hbz.not_ge (B.le_max' z
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hxb.trans hbz.le, hzy⟩, hz⟩))
    have hh := halt b hbs y hy hby hnone
    exact Or.inr (hnear b hbs y hy hby hd (by omega) (by omega) (by omega) hnone).2

/-- The two unpaired residue classes each contribute at most one value
per bin. Every counted directed pattern has just two endpoints. -/
lemma packing {S : Set ℕ} (D L : ℕ) (hL : 0 < L)
    (hres : ∀ x ∈ S, x % 6 = 2 ∨ x % 6 = 4)
    (halt : ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → z < y → False) →
      x % 6 + y % 6 = 6) :
    (S ∩ Set.Iic D).ncard ≤ 2 * (D / L + 1) +
      2 * ∑ t ∈ (Finset.range L).filter (fun t => t % 6 = 2),
        {x : ℕ | x ∈ S ∧ x % 6 = 2 ∧ x + t ∈ S ∧ (x + t) % 6 = 4 ∧ x + t ≤ D ∧
          ∀ z ∈ S, x < z → z < x + t → False}.ncard := by
  classical
  let T := (Finset.range L).filter (fun t => t % 6 = 2)
  let P := fun t : ℕ => {x : ℕ | x ∈ S ∧ x % 6 = 2 ∧ x + t ∈ S ∧ (x + t) % 6 = 4 ∧ x + t ≤ D ∧
          ∀ z ∈ S, x < z → z < x + t → False}
  let E := fun t : ℕ => P t ∪ (fun x => x + t) '' P t
  let N := ⋃ t ∈ T, E t
  have he : ∀ t, E t ⊆ Set.Iic D := by
    rintro t _ (hx | ⟨x, hx, rfl⟩)
    · exact le_trans (Nat.le_add_right _ t) hx.2.2.2.2.1
    · exact hx.2.2.2.2.1
  have hnf : N.Finite := (Set.finite_Iic D).subset
    (Set.iUnion₂_subset fun t _ => he t)
  have hnc : N.ncard ≤ 2 * ∑ t ∈ T, (P t).ncard := by
    refine (T.set_ncard_biUnion_le E).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hf : (P t).Finite := (Set.finite_Iic D).subset (fun _ hx => he t (Or.inl hx))
    rw [two_mul]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_image_le hf) _)
  have hnear : ∀ x ∈ S, ∀ y ∈ S, x < y → y ≤ D → y - x < L →
      x % 6 = 2 → y % 6 = 4 → (∀ z ∈ S, x < z → z < y → False) → x ∈ N ∧ y ∈ N := by
    intro x hx y hy hxy hd hl h2 h4 hn
    have ht : y - x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, by omega⟩
    have hp : x ∈ P (y - x) := by
      dsimp [P]
      rw [Nat.add_sub_of_le hxy.le]
      exact ⟨hx, h2, hy, h4, hd, hn⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨_, ht, Or.inl hp⟩,
      Set.mem_iUnion₂.mpr ⟨_, ht, Or.inr ⟨x, hp, Nat.add_sub_of_le hxy.le⟩⟩⟩
  let B := fun r : ℕ => {x : ℕ | x ∈ S ∧ x ≤ D ∧ x % 6 = r ∧ x ∉ N}
  have hb : ∀ r, (B r).ncard ≤ D / L + 1 := by
    intro r
    apply separated_count hL (fun _ hx => hx.2.1)
    rintro x ⟨hx, _, hr, hxn⟩ y ⟨hy, hd, hr', hyn⟩ hxy hl
    exact (short_pair hres halt hnear hx hy hxy hd (hr.trans hr'.symm) hl).elim hxn hyn
  have hf : ∀ r, (B r).Finite := fun _ => (Set.finite_Iic D).subset (fun _ hx => hx.2.1)
  have hsub : S ∩ Set.Iic D ⊆ (B 2 ∪ B 4) ∪ N := by
    rintro x ⟨hx, hd⟩
    by_cases h : x ∈ N
    · exact Or.inr h
    · exact Or.inl ((hres x hx).imp (fun h2 => ⟨hx, hd, h2, h⟩) (fun h4 => ⟨hx, hd, h4, h⟩))
  refine (Set.ncard_le_ncard hsub (((hf 2).union (hf 4)).union hnf)).trans ?_
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ hnc)
  rw [two_mul]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hb 2) (hb 4))

/-- The pair test is also necessary, by injecting each counted pair
into its smaller exceptional gap. -/
lemma necessary (h : OMA.R_Erdos455_erdos_455_R1.H1) : H1 := by
  intro q hq hp S t _ ε hε
  filter_upwards [h q hq hp ε hε] with D hd
  refine le_trans ?_ hd
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard
  · rintro x ⟨⟨h3, n, _, hn⟩, _, _, _, hD, _⟩
    exact ⟨by omega, h3, n, hn⟩
  · exact (Set.finite_Iic D).subset (fun _ hx => hx.1)

/-- One fixed bin width suffices for each ε. The finitely many needed
spacings are fixed before taking a common eventual threshold. -/
lemma sufficient (h : H1) (ha : H2) : OMA.R_Erdos455_erdos_455_R1.H1 := by
  intro q hq hp ε hε
  let S := {x : ℕ | ¬ 3 ∣ x ∧ ∃ n, 2 ≤ n ∧ q (n + 1) - q n = x}
  obtain ⟨hres, halt⟩ := ha q hq hp
  obtain ⟨L, hL⟩ := exists_nat_gt (8 / ε)
  have hLr : 0 < (L : ℝ) := (by positivity : 0 < (8 : ℝ) / ε).trans hL
  have hLnat : 0 < L := by exact_mod_cast hLr
  have hεL := (div_lt_iff₀ hε).mp hL
  let T := (Finset.range L).filter (fun t => t % 6 = 2)
  let P := fun D t : ℕ => {x : ℕ | x ∈ S ∧ x % 6 = 2 ∧ x + t ∈ S ∧ (x + t) % 6 = 4 ∧ x + t ≤ D ∧
          ∀ z ∈ S, x < z → z < x + t → False}
  have hev : ∀ᶠ D : ℕ in atTop, ∀ t ∈ T,
      ((P D t).ncard : ℝ) ≤ 1 / ((L : ℝ) * L) * D := by
    rw [eventually_all_finset]
    intro t ht
    exact h q hq hp t (Finset.mem_filter.mp ht).2 _ (by positivity)
  filter_upwards [hev, eventually_ge_atTop L] with D hd hD
  let A := {v : ℕ | v ≤ D ∧ ¬ 3 ∣ v ∧ ∃ n, q (n + 1) - q n = v}
  have hpref : A.ncard ≤ (S ∩ Set.Iic D).ncard + 2 := by
    let B : Set ℕ := {q 1 - q 0} ∪ {q 2 - q 1}
    have hb : B.ncard ≤ 2 := by
      simpa [B] using Set.ncard_union_le ({q 1 - q 0} : Set ℕ) {q 2 - q 1}
    have hsub : A ⊆ (S ∩ Set.Iic D) ∪ B := by
      rintro v ⟨hv, h3, n, rfl⟩
      by_cases hn : 2 ≤ n
      · exact Or.inl ⟨⟨h3, n, hn, rfl⟩, hv⟩
      · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have hf : B.Finite := (Set.finite_singleton _).union (Set.finite_singleton _)
    exact (Set.ncard_le_ncard hsub (((Set.finite_Iic D).subset
      Set.inter_subset_right).union hf)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hb _))
  have hbound : A.ncard ≤ 2 * (D / L + 1) + 2 * (∑ t ∈ T, (P D t).ncard) + 2 :=
    hpref.trans (Nat.add_le_add_right (packing D L hLnat hres halt) _)
  have hb : (A.ncard : ℝ) ≤ 2 * (((D / L : ℕ) : ℝ) + 1) +
      2 * (∑ t ∈ T, ((P D t).ncard : ℝ)) + 2 := by exact_mod_cast hbound
  have hdl : ((D / L : ℕ) : ℝ) * L ≤ (D : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self D L
  have hcard : (T.card : ℝ) ≤ L := by
    have hc : T.card ≤ L := by
      simpa [T] using Finset.card_filter_le (Finset.range L) (fun t => t % 6 = 2)
    exact_mod_cast hc
  have hsum : (∑ t ∈ T, ((P D t).ncard : ℝ)) * L ≤ (D : ℝ) := by
    calc
      _ ≤ (∑ _t ∈ T, 1 / ((L : ℝ) * L) * D) * L :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum hd) hLr.le
      _ = (T.card : ℝ) * (1 / ((L : ℝ) * L) * D) * L := by simp
      _ ≤ (L : ℝ) * (1 / ((L : ℝ) * L) * D) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) hLr.le
      _ = D := by field_simp
  have hDr : (L : ℝ) ≤ D := by exact_mod_cast hD
  apply le_of_mul_le_mul_right _ hLr
  change (A.ncard : ℝ) * L ≤ ε * D * L
  linarith [mul_le_mul_of_nonneg_right hb hLr.le,
    mul_le_mul_of_nonneg_right hεL.le (Nat.cast_nonneg (α := ℝ) D)]

theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R1.H1 := sufficient

end OMA.R_Erdos455_erdos_455_R1_H1_R3

