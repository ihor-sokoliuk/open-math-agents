import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1
import Mathlib

/-!
# An integer-weighted core for the tetrahedron problem

Credit: @ihor-sokoliuk
Parent: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6765

A smallest violating total weight, followed by smallest support, forces
a strict link bound and pair coverage on the support. Conversely cloning
and dilation give the same exact finite inequality from the asymptotic bound.
-/

open Finset Filter

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R2

/-- Remaining exact inequality. Coverage is required only at positive weights,
using triples all of whose vertices also have positive weight. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))), (∀ e ∈ H, e.card = 3) →
    ¬H.ContainsCompleteHypergraph 3 4 → ∀ w : Fin n → ℕ,
    (∀ x y, 0 < w x → 0 < w y → x ≠ y →
        ∃ e ∈ H, x ∈ e ∧ y ∈ e ∧ ∀ z ∈ e, 0 < w z) →
    (∀ x, 0 < w x →
        5 * (∑ i, w i)^3 < 54 * (∑ e ∈ H.filter (fun e => x ∈ e), ∏ i ∈ e.erase x, w i) +
          5 * ((∑ i, w i) - 1)^3) →
    54 * (∑ e ∈ H, ∏ i ∈ e, w i) ≤ 5 * (∑ i, w i)^3

/-- Compression and deletion for the objective on an arbitrary finite family. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))) (u : Fin n → ℕ),
    5 * (∑ i, u i)^3 < 54 * (∑ e ∈ H, ∏ i ∈ e, u i) →
    ∃ w : Fin n → ℕ, (∑ i, w i) ≤ (∑ i, u i) ∧
      5 * (∑ i, w i)^3 < 54 * (∑ e ∈ H, ∏ i ∈ e, w i) ∧
      (∀ x y, 0 < w x → 0 < w y → x ≠ y →
        ∃ e ∈ H, x ∈ e ∧ y ∈ e ∧ ∀ z ∈ e, 0 < w z) ∧
      (∀ x, 0 < w x →
        5 * (∑ i, w i)^3 < 54 * (∑ e ∈ H.filter (fun e => x ∈ e), ∏ i ∈ e.erase x, w i) +
          5 * ((∑ i, w i) - 1)^3)

/-- A complete four-set must project injectively if every projected
edge has three vertices. The entire projected tetrahedron is forbidden. -/
lemma no_clones {m n : ℕ} (G : Finset (Finset (Fin m))) (H : Finset (Finset (Fin n)))
    (π : Fin m → Fin n) (hu : ∀ e ∈ H, e.card = 3) (hf : ¬H.ContainsCompleteHypergraph 3 4)
    (hp : ∀ e ∈ G, e.image π ∈ H) : ¬G.ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S,hs,hS⟩
  have hi : Set.InjOn π S := by
    intro x hx y hy hxy
    have hp' : ({x,y} : Finset (Fin m)) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    obtain ⟨e,hp₂,hes,he⟩ := exists_subsuperset_card_eq hp'
      (show ({x,y} : Finset (Fin m)).card ≤ 3 by
        exact (card_insert_le _ _).trans (by simp)) (by omega)
    have hj : Set.InjOn π e := injOn_of_card_image_eq
      ((hu _ (hp e (hS (mem_powersetCard.mpr ⟨hes,he⟩)))).trans he.symm)
    exact hj (hp₂ (by simp)) (hp₂ (by simp)) hxy
  apply hf
  refine ⟨S.image π,(card_image_of_injOn hi).trans hs,?_⟩
  intro t ht
  obtain ⟨hts,htc⟩ := mem_powersetCard.mp ht
  let a := S.filter fun i => π i ∈ t
  have ha : a ⊆ S := filter_subset _ _
  have he : a.image π = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,h,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp h).2
    · intro hy
      obtain ⟨i,h,rfl⟩ := mem_image.mp (hts hy)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨h,hy⟩,rfl⟩
  have hac := card_image_of_injOn (hi.mono (show (a : Set (Fin m)) ⊆ S from ha))
  rw [he,htc] at hac
  rw [← he]
  exact hp a (hS (mem_powersetCard.mpr ⟨ha,hac.symm⟩))

/-- Lift each triple by independently choosing one clone at each vertex.
Different choices, even on different triples, give different lifted edges. -/
lemma clone {n : ℕ} (H : Finset (Finset (Fin n))) (hu : ∀ e ∈ H, e.card = 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4) (w : Fin n → ℕ) :
    (∑ e ∈ H, ∏ i ∈ e, w i) ≤ Hypergraph.cliqueExtremalNumber (∑ i, w i) 3 4 := by
  classical
  let m := ∑ i, w i
  let C := Σ i, Fin (w i)
  let φ : C ≃ Fin m := Fintype.equivFinOfCardEq (by simp [C,m,Fintype.card_sigma])
  let π : Fin m → Fin n := fun x => (φ.symm x).1
  let lift := fun (e : Finset (Fin n)) (f : ∀ i : e, Fin (w i.val)) =>
    (univ : Finset e).image fun i => φ ⟨i.val,f i⟩
  let block := fun e => univ.image (lift e)
  have hπ (i : Fin n) (a : Fin (w i)) : π (φ ⟨i,a⟩) = i := by simp [π]
  have proj (e : Finset (Fin n)) (a : Finset (Fin m)) (ha : a ∈ block e) :
      a.image π = e := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    ext i
    simp only [lift,image_image,Function.comp_apply,hπ,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun h => ⟨⟨i,h⟩,rfl⟩⟩
  have size (e : Finset (Fin n)) (a : Finset (Fin m)) (ha : a ∈ block e) :
      a.card = e.card := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    have hinj : Function.Injective (fun i : e => φ ⟨i.val,f i⟩) := by
      intro i j h
      exact Subtype.ext (congrArg Sigma.fst (φ.injective h))
    unfold lift
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  have inj (e : Finset (Fin n)) : Function.Injective (lift e) := by
    intro f g h
    funext i
    have hm : φ ⟨i.val,f i⟩ ∈ lift e g := h ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    have heq := φ.injective hj
    have hji : j = i := Subtype.ext (congrArg Sigma.fst heq)
    subst j
    exact (eq_of_heq (Sigma.mk.inj heq).2).symm
  have card (e : Finset (Fin n)) : (block e).card = ∏ i ∈ e, w i := by
    unfold block
    rw [card_image_of_injective _ (inj e),card_univ,Fintype.card_pi]
    simp only [Fintype.card_fin,← attach_eq_univ,prod_attach]
  let G := H.biUnion block
  have hc : G.card = ∑ e ∈ H, ∏ i ∈ e, w i := by
    have hd : Set.PairwiseDisjoint (H : Set (Finset (Fin n))) block := by
      intro e _ e' _ h
      exact disjoint_left.mpr fun a ha ha' => h ((proj e a ha).symm.trans (proj e' a ha'))
    rw [show G = H.biUnion block from rfl,card_biUnion hd]
    exact sum_congr rfl fun e _ => card e
  have hu' : G ⊆ univ.powersetCard 3 := by
    intro a ha
    obtain ⟨e,he,h⟩ := mem_biUnion.mp ha
    exact mem_powersetCard.mpr ⟨subset_univ _,(size e a h).trans (hu e he)⟩
  have hf' := no_clones G H π hu hf (by
    intro a ha
    obtain ⟨e,he,h⟩ := mem_biUnion.mp ha
    rwa [proj e a h])
  rw [← hc]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply le_sup (f := Finset.card)
  simp only [mem_filter,mem_powerset]
  exact ⟨hu',hf'⟩

lemma scale_bound (h : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1.H2) (m A : ℕ) (hm : 0 < m)
    (hA : ∀ r : ℕ, r^3 * A ≤ Hypergraph.cliqueExtremalNumber (r * m) 3 4) :
    54 * A ≤ 5 * m^3 := by
  have upper (ε : ℝ) (hε : 0 < ε) :
      54 * (A : ℝ) ≤ (5 + 9*ε) * (m:ℝ)^3 := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h ε hε)
    let r := N+1
    have hr : 0 < r := Nat.succ_pos N
    have hl : N ≤ r*m := by
      exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_right r hm)
    have hc := (show ((r:ℝ)^3 * A) ≤ Hypergraph.cliqueExtremalNumber (r*m) 3 4 by
      exact_mod_cast hA r).trans (hN _ hl)
    have hp : 6 * ((r*m).choose 3 : ℝ) ≤ ((r:ℝ)*m)^3 := by
      have ht := (r*m).descFactorial_le_pow 3
      rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 from rfl] at ht
      exact_mod_cast ht
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^3 by positivity)
    nlinarith only [hc, mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 5 + 9*ε)]
  have final : 54 * (A:ℝ) ≤ 5 * (m:ℝ)^3 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hu := upper (δ / (9 * (m:ℝ)^3)) (by positivity)
    have hd := div_mul_cancel₀ δ (show 9 * (m:ℝ)^3 ≠ 0 by positivity)
    linarith only [hu,hd]
  exact_mod_cast final

lemma weighted_of_asymptotic (h : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1.H2)
    {n : ℕ} (H : Finset (Finset (Fin n))) (hu : ∀ e ∈ H, e.card = 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4) (w : Fin n → ℕ) :
    54 * (∑ e ∈ H, ∏ i ∈ e, w i) ≤ 5 * (∑ i, w i)^3 := by
  by_cases hm : 0 < ∑ i, w i
  · refine scale_bound h _ _ hm (fun r => ?_)
    have hd := clone H hu hf (fun i => r * w i)
    rw [← mul_sum] at hd
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) hd
    intro e he
    rw [prod_mul_distrib,prod_const,hu e he]
  have hw : ∀ i, w i = 0 := fun i =>
    Nat.eq_zero_of_le_zero ((single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (le_of_not_gt hm))
  have hz : (∑ e ∈ H, ∏ i ∈ e, w i) = 0 := by
    refine sum_eq_zero fun e he => ?_
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.card by rw [hu e he]; decide)
    exact prod_eq_zero hi (hw i)
  rw [hz,mul_zero]
  exact Nat.zero_le _

lemma weighted (bound : H1) (core : H2) {n : ℕ} (H : Finset (Finset (Fin n)))
    (hu : ∀ e ∈ H, e.card = 3) (hf : ¬H.ContainsCompleteHypergraph 3 4) (w : Fin n → ℕ) :
    54 * (∑ e ∈ H, ∏ i ∈ e, w i) ≤ 5 * (∑ i, w i)^3 := by
  by_contra! hv
  obtain ⟨u,_,hbad,hpairs,hlinks⟩ := core n H w hv
  exact hbad.not_ge (bound n H hu hf u hpairs hlinks)

lemma finite_bound (bound : H1) (core : H2) (n : ℕ) :
    54 * Hypergraph.cliqueExtremalNumber n 3 4 ≤ 5 * n^3 := by
  suffices he : Hypergraph.cliqueExtremalNumber n 3 4 ≤ (5 * n^3) / 54 by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 54)).mp he
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  refine Finset.sup_le_iff.mpr (fun H hH => ?_)
  simp only [mem_filter] at hH
  obtain ⟨hu,hf⟩ := hH
  have h := weighted bound core H
    (fun e he => (mem_powersetCard.mp (mem_powerset.mp hu he)).2) hf (fun _ => 1)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 54),mul_comm]
  simpa using h

lemma normalize (n : ℕ) (hn : 4 ≤ n) (ε : ℝ) (hε : 0 < ε) (hl : 8 ≤ ε * n)
    (a : ℕ) (ha : 54 * a ≤ 5 * n^3) : (a:ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) := by
  have he : 6 * (n.choose 3 : ℝ) = (n:ℝ) * (n-1) * (n-2) := by
    have e := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [show Nat.factorial 3 = 6 from rfl, Nat.descFactorial, Nat.descFactorial,
      Nat.descFactorial,Nat.descFactorial,Nat.sub_zero] at e
    have ht := congrArg (Nat.cast : ℕ → ℝ) e
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)] at ht
    push_cast at ht
    linarith
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hv : (n:ℝ)^3 ≤ 4 * ((n:ℝ) * (n-1) * (n-2)) := by
    have h1 := mul_le_mul (by linarith : (n:ℝ)/2 ≤ n-1) (by linarith : (n:ℝ)/2 ≤ n-2)
      (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)]
  have ha' : 54 * (a:ℝ) ≤ 5 * (n:ℝ)^3 := by exact_mod_cast ha
  have hd : (n:ℝ)^3 ≤ 6 * (n.choose 3 : ℝ) + 3 * (n:ℝ)^2 := by linarith
  rw [← he] at hv
  nlinarith only [ha',hd,mul_le_mul_of_nonneg_left hv hε.le,
    mul_le_mul_of_nonneg_right hl (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]

lemma equivalence (core : H2) : H1 ↔ OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1.H2 := by
  constructor
  · intro bound ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (8 / ε)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 4] with n hn hn'
    have hl : 8 / ε < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
    exact normalize n hn' ε hε ((div_lt_iff₀' hε).mp hl).le _ (finite_bound bound core n)
  · intro h n H hu hf w _ _
    exact weighted_of_asymptotic h H hu hf w

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1.H2 :=
  fun bound core => (equivalence core).mp bound

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R2

