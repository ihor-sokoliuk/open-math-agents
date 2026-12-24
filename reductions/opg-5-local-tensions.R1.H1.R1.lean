import OMAReductions.R_opg_5_local_tensions_R1

/-!
# Rounding real local tensions without changing closed-walk heights

The test families and incidence rank follow the parent reduction.
A real height is specified by the empty-walk and signed step equations.
All periods must be integral, but only the chosen tests must vanish.
A single potential on vertices then rounds every edge simultaneously.
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_opg_5_local_tensions_R1_H1_R1

open OMA.S_opg_5_local_tensions
open scoped Sym2

/-- Remaining surface problem for real weights with integral periods. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (S V E : Type)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace Plane S]
    [Finite V] [Finite E] (G : Embedding V E S),
    ¬ (∃ x : S, ∃ g : Abelianization (FundamentalGroup S x), g ≠ 1 ∧ IsOfFinOrder g) →
    Function.Injective (fun e => s(G.src e, G.dst e)) → HasEdgeWidthAtLeast G c →
    ¬ (∃ color : V → Fin 5, ∀ e, color (G.src e) ≠ color (G.dst e)) →
    let L : (V → ℚ) →ₗ[ℚ] (E → ℚ) :=
      { toFun := fun f e => f (G.dst e) - f (G.src e)
        map_add' := by intros; ext; simp only [Pi.add_apply]; ring
        map_smul' := by intros; ext; simp [mul_sub] }
    ∀ m : ℕ, m + Module.finrank ℚ L.range ≤ Nat.card E →
      ∀ (base : Fin m → V) (test : ∀ i, Walk G.src G.dst (base i) (base i)),
      (∀ i, IsContractible G (test i)) →
      ∃ (w : E → ℝ) (I : ∀ u v, Walk G.src G.dst u v → ℝ),
        (∀ e, 1 ≤ |w e| ∧ |w e| ≤ 4) ∧
        (∀ u, I u u (.nil u) = 0) ∧
        (∀ e r v (p : Walk G.src G.dst (endVertex G.src G.dst e r) v),
          I _ _ (.step e r p) = (if r then -w e else w e) + I _ _ p) ∧
        (∀ u (p : Walk G.src G.dst u u), ∃ z : ℤ, I u u p = z) ∧
        ∀ i, I _ _ (test i) = 0

/-- A graph with integral periods admits integer representatives differing
by less than one per edge, with the change exact on every open walk. -/
def H2 : Prop :=
  ∀ (V E : Type) (src dst : E → V) (w : E → ℝ) (I : ∀ u v, Walk src dst u v → ℝ),
    (∀ u, I u u (.nil u) = 0) →
    (∀ e r v (p : Walk src dst (endVertex src dst e r) v),
      I _ _ (.step e r p) = (if r then -w e else w e) + I _ _ p) →
    (∀ u (p : Walk src dst u u), ∃ z : ℤ, I u u p = z) →
    ∃ (z : E → ℤ) (f : V → ℝ), (∀ v, 0 ≤ f v ∧ f v < 1) ∧
      (∀ e, (z e : ℝ) = w e + f (dst e) - f (src e)) ∧
      ∀ u v (p : Walk src dst u v), (p.height z : ℝ) = I u v p + f v - f u

theorem round_bounds {z : ℤ} {w x y : ℝ} (hw : 1 ≤ |w| ∧ |w| ≤ 4)
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1) (hz : (z : ℝ) = w + x - y) :
    0 < |z| ∧ |z| < 5 := by
  have h1 : 0 < |(z : ℝ)| := by
    apply abs_pos.mpr
    intro he
    have hlt : |w| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact hw.1.not_gt hlt
  have h2 : |(z : ℝ)| < 5 := by
    have h := abs_le.mp hw.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast And.intro h1 h2

theorem main : H1 → H2 → OMA.R_opg_5_local_tensions_R1.H1 := by
  rintro ⟨c, hc⟩ hr
  refine ⟨c, ?_⟩
  intro S V E _ _ _ _ _ _ _ _ G ha hs hw hn m hm base test ht
  obtain ⟨w, I, hbound, hnil, hstep, hperiod, hzero⟩ :=
    hc S V E G ha hs hw hn m hm base test ht
  obtain ⟨z, f, hf, hz, hwalk⟩ := hr V E G.src G.dst w I hnil hstep hperiod
  refine ⟨z, fun e => round_bounds (hbound e) (hf _) (hf _) (hz e), ?_⟩
  intro i
  have hh := hwalk _ _ (test i)
  rw [hzero, zero_add, sub_self] at hh
  exact_mod_cast hh

theorem converse (h : OMA.R_opg_5_local_tensions_R1.H1) : H1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  intro S V E _ _ _ _ _ _ _ _ G ha hs hw hn L m hm base test ht
  obtain ⟨z, hz, he⟩ := hc S V E G ha hs hw hn m hm base test ht
  refine ⟨fun e => z e, fun _ _ p => (p.height z : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have hbound : 1 ≤ |z e| ∧ |z e| ≤ 4 := by
      have := hz e
      omega
    change 1 ≤ |(z e : ℝ)| ∧ |(z e : ℝ)| ≤ 4
    exact_mod_cast hbound
  · intro u
    simp [Walk.height]
  · intro e r v p
    cases r <;> simp [Walk.height]
  · intro u p
    exact ⟨_, rfl⟩
  · intro i
    simp [he]

end OMA.R_opg_5_local_tensions_R1_H1_R1

