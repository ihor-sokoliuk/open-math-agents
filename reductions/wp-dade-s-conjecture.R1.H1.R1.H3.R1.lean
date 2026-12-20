import OMAReductions.R_wp_dade_s_conjecture_R1_H1_R1

/-!
Credit: @ihor-sokoliuk. Pass to chains whose members all normalize one
another. Pick the first A not normalized by the whole chain, then the first
B not normalizing A. Toggling B ∩ N(A) preserves both choices. This pairs
all excluded terms for any integer weight on the joint normalizer.
-/

namespace OMA.R_wp_dade_s_conjecture_R1_H1_R1_H3_R1

open OMA.S_wp_dade_s_conjecture
open scoped Classical

/-- The character identity restricted to normal chains, including the empty chain. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ¬ Group.IsNilpotent G →
    ∀ (p : ℕ), p.Prime → 2 ≤ padicValNat p (Nat.card G) → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ padicValNat p (Nat.card G) →
        (∑ᶠ C : List (Subgroup G),
          if IsPChain p C ∧ (∀ A ∈ C, ∀ B ∈ C, B ≤ Subgroup.normalizer A) then
            let H := chainNormalizer C
            (-1 : ℤ)^C.length * ((Nat.card H : ℤ) * (localCount p d P χ H : ℤ))
          else 0) = 0

/-- The local insertion or deletion lemma. Only B must be the first member
not normalizing A. No character theory or minimality condition on A is needed. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    ∀ (C : List (Subgroup G)), IsPChain p C →
    ∀ A ∈ C, ∀ B ∈ C, ¬ B ≤ Subgroup.normalizer A →
    (∀ H ∈ C, H < B → H ≤ Subgroup.normalizer A) →
    let T := B ⊓ Subgroup.normalizer A
    A < T ∧ T < B ∧
    ∃ D : List (Subgroup G), IsPChain p D ∧ chainNormalizer D = chainNormalizer C ∧
      (D.length = C.length + 1 ∨ C.length = D.length + 1) ∧
      (T ∈ D ↔ T ∉ C) ∧ ∀ H, H ≠ T → (H ∈ D ↔ H ∈ C)

lemma compare_mem {α : Type} [PartialOrder α] {C : List α} (hc : C.Pairwise (· < ·))
    {a b : α} (ha : a ∈ C) (hb : b ∈ C) : a < b ∨ a = b ∨ b < a := by
  induction C with
  | nil => simp at ha
  | cons v l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hc
    rcases List.mem_cons.mp ha with rfl|hal <;> rcases List.mem_cons.mp hb with rfl|hbl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (head _ hbl)
    · exact Or.inr (Or.inr (head _ hal))
    · exact ih tail hal hbl

lemma earliest {α : Type} [PartialOrder α] (P : α → Prop) {C : List α}
    (hc : C.Pairwise (· < ·)) (hex : ∃ a ∈ C, P a) :
    ∃ a ∈ C, P a ∧ ∀ x ∈ C, x < a → ¬ P x := by
  induction C with
  | nil => simp at hex
  | cons v l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hc
    by_cases pv : P v
    · refine ⟨v, List.mem_cons_self, pv, ?_⟩
      intro x hx lt
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (lt_irrefl _ lt).elim
      · exact (lt_asymm lt (head x hx)).elim
    obtain ⟨a, ha, pa⟩ := hex
    have al := (List.mem_cons.mp ha).resolve_left (by rintro rfl; contradiction)
    obtain ⟨b, hb, pb, small⟩ := ih tail ⟨a, al, pa⟩
    refine ⟨b, List.mem_cons_of_mem _ hb, pb, ?_⟩
    intro x hx lt
    rcases List.mem_cons.mp hx with rfl|hx
    · exact pv
    · exact small x hx lt

variable {G : Type} [Group G]

lemma pivot {C : List (Subgroup G)} (hc : C.Pairwise (· < ·))
    (bad : ¬ ∀ A ∈ C, ∀ B ∈ C, B ≤ Subgroup.normalizer A) :
    ∃! q : Subgroup G × Subgroup G,
      q.1 ∈ C ∧ q.2 ∈ C ∧ ¬ q.2 ≤ Subgroup.normalizer q.1 ∧
      (∀ H ∈ C, H < q.1 → ∀ K ∈ C, K ≤ Subgroup.normalizer H) ∧
      (∀ K ∈ C, K < q.2 → K ≤ Subgroup.normalizer q.1) := by
  push Not at bad
  obtain ⟨A, ha, fail, lower⟩ :=
    earliest (fun A : Subgroup G => ∃ B ∈ C, ¬ B ≤ Subgroup.normalizer A) hc bad
  obtain ⟨B, hb, n, small⟩ := earliest (fun B => ¬ B ≤ Subgroup.normalizer A) hc fail
  have first (H) (h : H ∈ C) (lt : H < A) (K) (k : K ∈ C) : K ≤ Subgroup.normalizer H :=
    of_not_not (fun no => lower H h lt ⟨K, k, no⟩)
  have second (K) (k : K ∈ C) (lt : K < B) : K ≤ Subgroup.normalizer A :=
    of_not_not (small K k lt)
  refine ⟨(A,B), ⟨ha, hb, n, first, second⟩, ?_⟩
  rintro ⟨X,Y⟩ ⟨hx, hy, no, u, v⟩
  change X ∈ C at hx
  change Y ∈ C at hy
  rcases compare_mem hc hx ha with h|h|h
  · exact (no (first X hx h Y hy)).elim
  · subst X
    rcases compare_mem hc hy hb with k|k|k
    · exact (no (second Y hy k)).elim
    · rw [k]
    · exact (n (v B hb k)).elim
  · exact (n (u A ha h B hb)).elim

lemma finite_chains [Finite G] (p : ℕ) :
    {C : List (Subgroup G) | IsPChain p C}.Finite := by
  refine Set.Finite.of_injOn (f := fun C : List (Subgroup G) => {H | H ∈ C})
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ (Set.finite_univ)
  intro C hc D hd eq
  exact hc.1.eq_of_mem_iff hd.1 (fun H => Set.ext_iff.mp eq H)


lemma bad_sum (toggle : H2) [Finite G] (p : ℕ) (hp : p.Prime)
    (w : Subgroup G → ℤ) (s : Finset (List (Subgroup G)))
    (hs : ∀ C, C ∈ s ↔ IsPChain p C ∧ ¬ (∀ A ∈ C, ∀ B ∈ C, B ≤ Subgroup.normalizer A)) :
    (∑ C ∈ s, (-1 : ℤ)^C.length * w (chainNormalizer C)) = 0 := by
  let lead := fun (C : List (Subgroup G)) (q : Subgroup G × Subgroup G) =>
    q.1 ∈ C ∧ q.2 ∈ C ∧ ¬ q.2 ≤ Subgroup.normalizer q.1 ∧
      (∀ H ∈ C, H < q.1 → ∀ K ∈ C, K ≤ Subgroup.normalizer H) ∧
      (∀ K ∈ C, K < q.2 → K ≤ Subgroup.normalizer q.1)
  let mid := fun q : Subgroup G × Subgroup G => q.2 ⊓ Subgroup.normalizer q.1
  have unique (C) (hc : C ∈ s) : ∃! q, lead C q :=
    pivot ((hs C).mp hc).1.1 ((hs C).mp hc).2
  have pair (C) (hc : C ∈ s) :
      ∃ (D : List (Subgroup G)) (q : Subgroup G × Subgroup G),
        D ∈ s ∧ lead C q ∧ lead D q ∧ chainNormalizer D = chainNormalizer C ∧
        (D.length = C.length + 1 ∨ C.length = D.length + 1) ∧
        (mid q ∈ D ↔ mid q ∉ C) ∧ ∀ H, H ≠ mid q → (H ∈ D ↔ H ∈ C) := by
    obtain ⟨q, hq⟩ := (unique C hc).exists
    obtain ⟨ha, hb, no, first, second⟩ := hq
    obtain ⟨lo, hi, D, hd, eq, len, flip, same⟩ :=
      toggle G p hp C ((hs C).mp hc).1 q.1 ha q.2 hb no second
    change q.1 < mid q at lo
    change mid q < q.2 at hi
    have ad : q.1 ∈ D := (same _ lo.ne).mpr ha
    have bd : q.2 ∈ D := (same _ hi.ne').mpr hb
    have ds : D ∈ s := (hs D).mpr ⟨hd, fun good => no (good _ ad _ bd)⟩
    refine ⟨D, q, ds, ⟨ha, hb, no, first, second⟩, ⟨ad, bd, no, ?_, ?_⟩,
      eq, len, flip, same⟩
    · intro H h lt K k
      have old := (same H (lt.trans lo).ne).mp h
      by_cases kt : K = mid q
      · rw [kt]
        exact inf_le_left.trans (first _ old lt _ hb)
      · exact first _ old lt _ ((same _ kt).mp k)
    · intro K k lt
      by_cases kt : K = mid q
      · rw [kt]
        exact inf_le_right
      · exact second K ((same _ kt).mp k) lt
  choose f key spec using pair
  have closed (C) (hc : C ∈ s) : f C hc ∈ s := (spec C hc).1
  refine Finset.sum_involution f ?_ ?_ closed ?_
  · intro C hc
    obtain ⟨_, _, _, eq, len, _, _⟩ := spec C hc
    rw [eq]
    rcases len with h|h <;> rw [h, pow_succ] <;> ring
  · intro C hc _ eq
    have len := (spec C hc).2.2.2.2.1
    rw [eq] at len
    omega
  · intro C hc
    let D := f C hc
    have hd : D ∈ s := closed C hc
    obtain ⟨_, _, here, _, _, flip, same⟩ := spec C hc
    obtain ⟨he, there, _, _, _, flip', same'⟩ := spec D hd
    have keys : key D hd = key C hc := (unique D hd).unique there here
    rw [keys] at flip' same'
    apply ((hs _).mp he).1.1.eq_of_mem_iff ((hs C).mp hc).1.1
    intro H
    by_cases hit : H = mid (key C hc)
    · rw [hit, flip']
      exact (not_congr flip).trans not_not
    · exact (same' H hit).trans (same H hit)

theorem cancellation (toggle : H2) [Finite G] (p : ℕ) (hp : p.Prime)
    (w : Subgroup G → ℤ) :
    (∑ᶠ C : List (Subgroup G),
      if IsPChain p C then (-1 : ℤ)^C.length * w (chainNormalizer C) else 0) =
    (∑ᶠ C : List (Subgroup G),
      if IsPChain p C ∧ (∀ A ∈ C, ∀ B ∈ C, B ≤ Subgroup.normalizer A)
      then (-1 : ℤ)^C.length * w (chainNormalizer C) else 0) := by
  let s := (finite_chains (G := G) p).toFinset
  let good := fun C : List (Subgroup G) => ∀ A ∈ C, ∀ B ∈ C, B ≤ Subgroup.normalizer A
  let f := fun C : List (Subgroup G) => (-1 : ℤ)^C.length * w (chainNormalizer C)
  have hs (C) : C ∈ s ↔ IsPChain p C := Set.Finite.mem_toFinset _
  have ht (C) : C ∈ s.filter good ↔ IsPChain p C ∧ good C := by
    rw [Finset.mem_filter, hs]
  have vanish : ∑ C ∈ s.filter (fun C => ¬ good C), f C = 0 :=
    bad_sum toggle p hp w _ (by intro C; rw [Finset.mem_filter, hs])
  have cut : ∑ C ∈ s, f C = ∑ C ∈ s.filter good, f C := by
    rw [← Finset.sum_filter_add_sum_filter_not s good f, vanish, add_zero]
  rw [finsum_eq_sum_of_support_subset _ (s := s), finsum_eq_sum_of_support_subset _ (s := s.filter good)]
  · refine Eq.trans (Finset.sum_congr rfl ?_) (cut.trans (Finset.sum_congr rfl ?_))
    · intro C h
      exact if_pos ((hs C).mp h)
    · intro C h
      exact (if_pos ((ht C).mp h)).symm
  · intro C nz
    exact (ht C).mpr (by by_contra no; exact nz (if_neg no))
  · intro C nz
    exact (hs C).mpr (by by_contra no; exact nz (if_neg no))

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1_H1_R1.H3 := by
  intro normal toggle G inst fin sol nn p hp high core P pm pp χ block d bound
  have eq := cancellation toggle p hp (fun H : Subgroup G =>
    (Nat.card H : ℤ) * (localCount p d P χ H : ℤ))
  simpa only [alternatingCount, mul_assoc] using
    eq.trans (normal G sol nn p hp high core P pm pp χ block d bound)

end OMA.R_wp_dade_s_conjecture_R1_H1_R1_H3_R1
