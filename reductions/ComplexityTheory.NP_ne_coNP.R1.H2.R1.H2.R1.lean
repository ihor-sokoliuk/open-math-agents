import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1

/-!
# Exact-length slices of proof families

A normalized map has nested output sets at exact input lengths.
For two such maps, polynomial length simulation is equivalent to
eventual containment of dyadic slices after a linear change of index.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1
open ComplexityTheory Polynomial

/-- Normalization with factor two overhead. The slice of G at length n
is the union of all slices of F of length at most n/2. -/
def H1 : Prop :=
  ∀ F : List Bool → List Bool, IsPolyTime F →
    ∃ G : List Bool → List Bool, IsPolyTime G ∧
      ∀ n : ℕ, {x | ∃ v : List Bool, v.length = n ∧ G v = x} =
        {x | ∃ u : List Bool, 2 * u.length ≤ n ∧ F u = x}

/-- A diagonal obstruction on nested exact-length slices. The same
output at stage k escapes every dilation d up to the requested r. -/
def H2 : Prop :=
  let slice := fun (P : List Bool → List Bool) (n : ℕ) =>
    {x | ∃ v : List Bool, v.length = n ∧ P v = x}
  let nested := fun P => Monotone (slice P)
  ∃ L : DecisionProblem, L ∈ coNP ∧ (∃ a, L a = true) ∧
    ∀ F : List Bool → List Bool, IsPolyTime F → (∀ x, L x = true ↔ ∃ v, F v = x) →
      nested F → ∃ E : List Bool → List Bool, IsPolyTime E ∧
        (∀ u, L (E u) = true) ∧ nested E ∧
        ∀ r : ℕ, ∃ k : ℕ, r ≤ k ∧ ∃ x ∈ slice E (2^k),
          ∀ d : ℕ, d ≤ r → x ∉ slice F (2^(k*d))

/-- A natural polynomial is bounded by a pure power from input two on. -/
theorem polynomial_power (q : Polynomial ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, 2 ≤ n → q.eval n ≤ n^d := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b + 1,?_⟩
    intro n hn
    have np : 0 < n := by omega
    rw [eval_add,pow_succ]
    calc
      _ ≤ n^(max a b) + n^(max a b) := Nat.add_le_add
        ((ha n hn).trans (Nat.pow_le_pow_right np (le_max_left _ _)))
        ((hb n hn).trans (Nat.pow_le_pow_right np (le_max_right _ _)))
      _ = n^(max a b) * 2 := (Nat.mul_two _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  | monomial a c =>
    refine ⟨c+a,?_⟩
    intro n hn
    rw [eval_monomial,pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := c)).le.trans
      (Nat.pow_le_pow_left hn _))

/-- Proof-length simulation composes by polynomial substitution.
There is no need to choose any computable proof translator. -/
theorem sim_trans {A B C : List Bool → List Bool}
    (ab : ∃ q : Polynomial ℕ, ∀ u, ∃ v, A v = B u ∧ v.length ≤ q.eval u.length)
    (bc : ∃ q : Polynomial ℕ, ∀ u, ∃ v, B v = C u ∧ v.length ≤ q.eval u.length) :
    ∃ q : Polynomial ℕ, ∀ u, ∃ v, A v = C u ∧ v.length ≤ q.eval u.length := by
  obtain ⟨p,hp⟩ := ab
  obtain ⟨q,hq⟩ := bc
  refine ⟨p.comp q,?_⟩
  intro u
  obtain ⟨v,hv,lv⟩ := hq u
  obtain ⟨w,hw,lw⟩ := hp v
  refine ⟨w,hw.trans hv,?_⟩
  rw [eval_comp]
  apply lw.trans
  -- Evaluation monotonicity as in @davegoldblatt and @stochastic-parrot-ftw,
  -- reductions/ComplexityTheory.NP_ne_coNP.R1.H2.R1.lean, lines 49–56.
  clear hp lw
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial a b =>
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lv _)

/-- A delayed dyadic grid covers all lengths with bounded multiplicative
overhead in n+1, even when n is zero. -/
theorem grid (r n : ℕ) : ∃ k : ℕ, r ≤ k ∧ n ≤ 2^k ∧ 2^k ≤ 2^(r+1)*(n+1) := by
  let k := r+1+Nat.log 2 (n+1)
  refine ⟨k,by unfold k; omega,?_,?_⟩
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
    exact (show n ≤ 2^(Nat.log 2 (n+1)).succ by omega).trans
      (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  · unfold k
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))

/-- The forward implication pads the proof on the left. The reverse
implication pads the family input on the right. -/
theorem dyadic_iff (F E : List Bool → List Bool) :
    let slice := fun (P : List Bool → List Bool) (n : ℕ) =>
      {x | ∃ v : List Bool, v.length = n ∧ P v = x}
    Monotone (slice F) → Monotone (slice E) →
    ((∃ q : Polynomial ℕ, ∀ u, ∃ v, F v = E u ∧ v.length ≤ q.eval u.length) ↔
      ∃ d r : ℕ, ∀ k : ℕ, r ≤ k → slice E (2^k) ⊆ slice F (2^(k*d))) := by
  intro slice mf me
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨d,hd⟩ := polynomial_power q
    refine ⟨d,1,?_⟩
    intro k hk x hx
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,lv⟩ := hq u
    have ge : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    rw [hu] at lv
    rw [pow_mul]
    exact mf (lv.trans (hd _ ge)) (show E u ∈ slice F v.length from ⟨v,rfl,hv⟩)
  · rintro ⟨d,r,hr⟩
    refine ⟨(C (2^(r+1)) * (X+1))^d,?_⟩
    intro u
    obtain ⟨k,hk,lo,hi⟩ := grid r u.length
    have he : E u ∈ slice E (2^k) :=
      me lo (show E u ∈ slice E u.length from ⟨u,rfl,rfl⟩)
    obtain ⟨v,hv,eq⟩ := hr k hk he
    refine ⟨v,eq,?_⟩
    rw [hv,pow_mul,eval_pow,eval_mul,eval_C,eval_add,eval_X,eval_one]
    exact Nat.pow_le_pow_left hi _

/-- Failure of simulation can be tested by one output simultaneously
outside finitely many exact-length slices. -/
theorem escape_iff (F E : List Bool → List Bool) :
    let slice := fun (P : List Bool → List Bool) (n : ℕ) =>
      {x | ∃ v : List Bool, v.length = n ∧ P v = x}
    Monotone (slice F) → Monotone (slice E) →
    ((∀ q : Polynomial ℕ, ∃ u, ∀ v, F v = E u → q.eval u.length < v.length) ↔
      ∀ r : ℕ, ∃ k : ℕ, r ≤ k ∧ ∃ x ∈ slice E (2^k),
        ∀ d : ℕ, d ≤ r → x ∉ slice F (2^(k*d))) := by
  intro slice mf me
  have h := (dyadic_iff F E mf me).not
  push Not at h
  rw [h]
  constructor
  · intro fail r
    obtain ⟨k,hk,sub⟩ := fail r r
    obtain ⟨x,hx,miss⟩ := Set.not_subset.mp sub
    refine ⟨k,hk,x,hx,?_⟩
    intro d hd hit
    exact miss (mf (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left k hd)) hit)
  · intro escape d r
    obtain ⟨k,hk,x,hx,miss⟩ := escape (max d r)
    exact ⟨k,(le_max_right _ _).trans hk,fun inc => miss d (le_max_left _ _) (inc hx)⟩

/-- Normalization preserves the range. The two directions of simulation
have respective bounds X and 2X, with no additive slack at length zero. -/
theorem normalized (F G : List Bool → List Bool)
    (eq : ∀ n : ℕ, {x | ∃ v : List Bool, v.length = n ∧ G v = x} =
      {x | ∃ u : List Bool, 2 * u.length ≤ n ∧ F u = x}) :
    Monotone (fun n : ℕ => {x | ∃ v : List Bool, v.length = n ∧ G v = x}) ∧
    (∀ x, (∃ v, G v = x) ↔ ∃ u, F u = x) ∧
    (∃ q : Polynomial ℕ, ∀ u, ∃ v, F v = G u ∧ v.length ≤ q.eval u.length) ∧
    (∃ q : Polynomial ℕ, ∀ u, ∃ v, G v = F u ∧ v.length ≤ q.eval u.length) := by
  have first (v : List Bool) : ∃ u, 2 * List.length u ≤ v.length ∧ F u = G v := by
    have h : G v ∈ {x | ∃ w : List Bool, w.length = v.length ∧ G w = x} :=
      ⟨v,rfl,rfl⟩
    rw [eq] at h
    exact h
  have second (u : List Bool) : ∃ v, List.length v = 2 * u.length ∧ G v = F u := by
    have h : F u ∈ {x | ∃ w : List Bool, 2 * w.length ≤ 2 * u.length ∧ F w = x} :=
      ⟨u,le_rfl,rfl⟩
    rw [← eq] at h
    exact h
  refine ⟨?_,?_,⟨X,?_⟩,⟨C 2 * X,?_⟩⟩
  · intro n m le
    simp only [eq]
    rintro x ⟨u,hu,he⟩
    exact ⟨u,hu.trans le,he⟩
  · intro x
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨u,_,he⟩ := first v
      exact ⟨u,he⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,_,he⟩ := second u
      exact ⟨v,he⟩
  · intro v
    obtain ⟨u,hu,he⟩ := first v
    exact ⟨u,he,by rw [eval_X]; omega⟩
  · intro u
    obtain ⟨v,hv,he⟩ := second u
    exact ⟨v,he,by rw [eval_mul,eval_C,eval_X,hv]⟩

/-- A polynomial simulation of E by F would also simulate E via its
normalized system G, contradicting the diagonal slice obstruction. -/
theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1.H2 := by
  rintro normal ⟨L,hL,witness,diagonal⟩
  refine ⟨L,hL,witness,?_⟩
  intro F hF sys
  obtain ⟨G,hG,eq⟩ := normal F hF
  obtain ⟨mg,rangeG,_,gf⟩ := normalized F G eq
  obtain ⟨E,hE,sound,me,escape⟩ := diagonal G hG
    (fun x => (sys x).trans (rangeG x).symm) mg
  refine ⟨E,hE,sound,?_⟩
  have fail := (escape_iff G E mg me).mpr escape
  by_contra! bound
  obtain ⟨q,hq⟩ := sim_trans gf bound
  obtain ⟨u,hu⟩ := fail q
  obtain ⟨v,hv,lv⟩ := hq u
  exact (hu v hv).not_ge lv

end OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R1_H2_R1
