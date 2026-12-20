import OMAReductions.R_Erdos761_erdos_761_parts_i_R1_H2_R1

/-!
# Counting acyclic choices by indegree

Credit: @ihor-sokoliuk

For a fixed set of edges, an acyclic assignment of directions is determined
by the indegrees. Encode orientations in each color fiber by the remaining
edge bits and a bounded vector of indegrees. A largest fiber on the Boolean
cube has size at least the cube size divided by the number of colors.
-/

namespace AcyclicCounting

open Finset
open scoped Classical

lemma indegree_unique {a : ℕ} {E : Type} (A : Finset E)
    (x y : E → Fin a) (σ τ : E → Bool)
    (acyclic : ∀ v, ¬ Relation.TransGen (fun p q => ∃ e ∈ A,
      (if σ e then x e else y e) = p ∧ (if σ e then y e else x e) = q) v v)
    (degree : ∀ v : Fin a,
      (A.filter fun e => (if σ e then y e else x e) = v).card =
      (A.filter fun e => (if τ e then y e else x e) = v).card) :
    ∀ e ∈ A, σ e = τ e := by
  let tail (e : E) := if σ e then x e else y e
  let dst (f : E → Bool) (e : E) := if f e then y e else x e
  let R := Relation.TransGen (fun p q => ∃ e ∈ A, tail e = p ∧ dst σ e = q)
  let incoming (f : E → Bool) (v : Fin a) := A.filter fun e => dst f e = v
  have arc (e) (he : e ∈ A) : R (tail e) (dst σ e) := .single ⟨e,he,rfl,rfl⟩
  have flip (e) (hne : σ e ≠ τ e) : dst τ e = tail e := by
    unfold dst tail
    cases h : σ e <;> cases t : τ e <;> simp [h,t] at hne ⊢
  let _ : Std.Irrefl R := ⟨acyclic⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl R
  have same (v) : incoming σ v = incoming τ v := by
    induction v using wf.induction with
    | h v ih =>
      refine Finset.eq_of_subset_of_card_le ?_ (degree v).ge
      intro e he
      obtain ⟨ha,hd⟩ := Finset.mem_filter.mp he
      change dst σ e = v at hd
      by_cases agree : σ e = τ e
      · refine Finset.mem_filter.mpr ⟨ha,?_⟩
        unfold dst at hd ⊢
        rwa [← agree]
      · have step : R (tail e) v := hd ▸ arc e ha
        have mem : e ∈ incoming τ (tail e) := Finset.mem_filter.mpr ⟨ha,flip e agree⟩
        rw [← ih _ step] at mem
        have loop : dst σ e = tail e := (Finset.mem_filter.mp mem).2
        exact (acyclic (tail e) (loop ▸ arc e ha : R (tail e) (tail e))).elim
  intro e he
  by_contra ne
  have mem : e ∈ incoming τ (tail e) := Finset.mem_filter.mpr ⟨he,flip e ne⟩
  rw [← same] at mem
  have loop : dst σ e = tail e := (Finset.mem_filter.mp mem).2
  exact acyclic (tail e) (loop ▸ arc e he : R (tail e) (tail e))

lemma fourth (d : ℕ) : (d+1)^4 ≤ 2^(6+d) := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 5
    · interval_cases d <;> decide
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ d by omega)
    rw [← Nat.add_assoc, pow_succ]
    exact le_trans (show (5+z+1+1)^4 ≤ (5+z+1)^4*2 by
      nlinarith [Nat.zero_le (z^4),Nat.zero_le (z^3),Nat.zero_le (z^2)])
      (Nat.mul_le_mul_right _ ih)

lemma vector_bound {a : ℕ} (d : Fin a → ℕ) :
    (∏ v, (d v + 1))^4 ≤ 2^(6*a+∑ v, d v) := by
  rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ v, 2^(6+d v) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun v _ => fourth (d v)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; simp [Finset.sum_add_distrib,mul_comm]

lemma fiber_bound {a : ℕ} {E : Type} [Fintype E] (x y : E → Fin a)
    (A : Finset E) (P : Finset (E → Bool))
    (acyclic : ∀ σ ∈ P, ∀ v, ¬ Relation.TransGen (fun p q => ∃ e ∈ A,
      (if σ e then x e else y e) = p ∧ (if σ e then y e else x e) = q) v v) :
    P.card ^ 4 ≤ 2 ^ (4*(Fintype.card E - A.card) + (6*a+2*A.card)) := by
  let d (v : Fin a) := (A.filter fun e => x e = v).card + (A.filter fun e => y e = v).card
  let dst (σ : E → Bool) (e : E) := if σ e then y e else x e
  let deg (σ : E → Bool) (v : Fin a) := (A.filter fun e => dst σ e = v).card
  have sum : ∑ v, d v = 2*A.card := by
    unfold d
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    · exact (Finset.card_eq_sum_card_fiberwise (s := A) (f := x)
        (fun e _ => Finset.mem_univ (x e))).symm
    · exact (Finset.card_eq_sum_card_fiberwise (s := A) (f := y)
        (fun e _ => Finset.mem_univ (y e))).symm
  have le (σ) (v) : deg σ v ≤ d v := by
    unfold deg d
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro e he
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp he
    unfold dst at h
    apply Finset.mem_union.mpr
    split at h
    · exact Or.inr (Finset.mem_filter.mpr ⟨mem,h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨mem,h⟩)
  let code (σ : P) : (↥(Aᶜ) → Bool) × ((v : Fin a) → Fin (d v + 1)) :=
    (fun e => σ.val e, fun v => ⟨deg σ.val v,Nat.lt_succ_of_le (le σ.val v)⟩)
  have inj : Function.Injective code := by
    intro σ τ same
    have degree (v : Fin a) : deg σ.val v = deg τ.val v := by
      have h := congrFun (congrArg Prod.snd same) v
      exact congrArg Fin.val h
    have agree := indegree_unique A x y σ.val τ.val (acyclic _ σ.property) degree
    apply Subtype.ext
    funext e
    by_cases mem : e ∈ A
    · exact agree e mem
    · exact congrFun (congrArg Prod.fst same) ⟨e,Finset.mem_compl.mpr mem⟩
  have bound : P.card ≤ 2^(Fintype.card E-A.card) * ∏ v, (d v + 1) := by
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_pi,Fintype.card_fin,Finset.card_compl] using Fintype.card_le_of_injective code inj
  have vec := vector_bound d
  rw [sum] at vec
  refine (Nat.pow_le_pow_left bound 4).trans ?_
  rw [mul_pow,← pow_mul, mul_comm (Fintype.card E - A.card),pow_add]
  exact Nat.mul_le_mul_left _ vec

/-- Pigeonhole on the orientation cube. The selected color must occur,
which is needed to invoke acyclicity only for actual assignments. -/
lemma largest {a j : ℕ} {E : Type} [Fintype E] (f : (E → Bool) → Fin a → Fin j) :
    ∃ σ, 2^Fintype.card E ≤
      j^a * (Finset.univ.filter fun τ => f τ = f σ).card := by
  let row (c : Fin a → Fin j) := Finset.univ.filter fun τ => f τ = c
  obtain ⟨σ,_,high⟩ := (Finset.univ : Finset (E → Bool)).exists_max_image
    (fun τ => (row (f τ)).card) Finset.univ_nonempty
  have maxrow (c : Fin a → Fin j) : (row c).card ≤ (row (f σ)).card := by
    by_cases h : (row c).Nonempty
    · obtain ⟨τ,mem⟩ := h
      rw [← (Finset.mem_filter.mp mem).2]
      exact high τ (Finset.mem_univ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
      exact Nat.zero_le _
  refine ⟨σ,?_⟩
  calc
    _ = (Finset.univ : Finset (E → Bool)).card := by simp
    _ = ∑ c, (row c).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _c : Fin a → Fin j, (row (f σ)).card := Finset.sum_le_sum fun c _ => maxrow c
    _ = j^a * (row (f σ)).card := by simp

lemma compare {a j n p t : ℕ} (tn : t ≤ n)
    (low : 2^n ≤ j^a * p) (high : p^4 ≤ 2^(4*(n-t)+(6*a+2*t))) :
    t ≤ (2 * Nat.clog 2 j + 3) * a := by
  have k := Nat.le_pow_clog (by decide : 1 < 2) j
  have gap := low.trans (Nat.mul_le_mul_right p (Nat.pow_le_pow_left k a))
  have e := Nat.pow_le_pow_left gap 4
  rw [mul_pow] at e
  have both := e.trans (Nat.mul_le_mul_left _ high)
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at both
  rw [← mul_assoc (Nat.clog 2 j) a 4] at both
  rw [add_mul,mul_assoc]
  omega

end AcyclicCounting

theorem OMA.solution : OMA.R_Erdos761_erdos_761_parts_i_R1_H2_R1.H2 := by
  classical
  intro a j E _ x y A f acyclic
  obtain ⟨σ,low⟩ := AcyclicCounting.largest f
  let P := Finset.univ.filter fun τ => f τ = f σ
  have high := AcyclicCounting.fiber_bound x y (A (f σ)) P (by
    intro τ hτ
    rw [← (Finset.mem_filter.mp hτ).2]
    exact acyclic τ)
  exact ⟨σ,AcyclicCounting.compare (Finset.card_le_univ _) low high⟩
