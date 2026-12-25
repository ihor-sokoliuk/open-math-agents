import OMAReductions.R_opg_5_local_tensions_R1

/-!
# Rounding real local tensions with integral periods

The rank bound and surface hypotheses come from R1 (PR 175414). A real
walk-height evaluator is specified by its empty-walk and signed-step
equations so the residual applies to exactly the original arc model.
-/
namespace OMA.R_opg_5_local_tensions_R1_H2_R1
open OMA.S_opg_5_local_tensions
open scoped Sym2

/-- Real period feasibility for each of the rank-limited test families. -/
def H1 : Prop := ∃ c : ℕ, ∀ (S V E : Type)
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace Plane S]
    [Finite V] [Finite E] (G : Embedding V E S),
    (∃ x : S, ∃ g : Abelianization (FundamentalGroup S x), g ≠ 1 ∧ IsOfFinOrder g) →
    (Function.Injective fun e => s(G.src e, G.dst e)) → HasEdgeWidthAtLeast G c →
    ¬ (∃ f : V → Fin 5, ∀ e, f (G.src e) ≠ f (G.dst e)) →
    let grad : (V → ℚ) →ₗ[ℚ] (E → ℚ) := {
      toFun := fun f e => f (G.dst e) - f (G.src e)
      map_add' := by intro f g; ext e; simp only [Pi.add_apply]; ring
      map_smul' := by intro a f; ext e; simp [mul_sub] }
    ∀ m : ℕ, m + Module.finrank ℚ grad.range ≤ Nat.card E →
    ∀ (b : Fin m → V) (t : ∀ i, Walk G.src G.dst (b i) (b i)),
    (∀ i, IsContractible G (t i)) →
    ∃ (a : E → ℝ) (H : ∀ u v, Walk G.src G.dst u v → ℝ),
      (∀ e, 1 ≤ |a e| ∧ |a e| ≤ 4) ∧ (∀ u, H u u (.nil u) = 0) ∧
      (∀ e r v (p : Walk G.src G.dst (endVertex G.src G.dst e r) v),
        H _ _ (.step e r p) = (if r then -a e else a e) + H _ _ p) ∧
      (∀ u (p : Walk G.src G.dst u u), ∃ z : ℤ, H u u p = z) ∧
      ∀ i, H _ _ (t i) = 0

/-- Integer rounding preserves the entire period function on closed walks. -/
def H2 : Prop := ∀ (V E : Type) (s d : E → V) (a : E → ℝ)
  (H : ∀ u v, Walk s d u v → ℝ),
  (∀ e, 1 ≤ |a e| ∧ |a e| ≤ 4) → (∀ u, H u u (.nil u) = 0) →
  (∀ e r v (p : Walk s d (endVertex s d e r) v),
    H _ _ (.step e r p) = (if r then -a e else a e) + H _ _ p) →
  (∀ u (p : Walk s d u u), ∃ z : ℤ, H u u p = z) →
  ∃ w : E → ℤ, (∀ e, 0 < |w e| ∧ |w e| < 5) ∧
    ∀ u (p : Walk s d u u), (p.height w : ℝ) = H u u p

theorem main : H1 → H2 → OMA.R_opg_5_local_tensions_R1.H2 := by
  rintro ⟨c,h⟩ round
  refine ⟨c,?_⟩
  intro S V E _ _ _ _ _ _ _ _ G ht hs hw hn m hm b t htests
  obtain ⟨a,H,ha,h0,hstep,hint,hvanish⟩ := h S V E G ht hs hw hn m hm b t htests
  obtain ⟨w,hb,heq⟩ := round V E G.src G.dst a H ha h0 hstep hint
  refine ⟨w,hb,fun i => ?_⟩
  exact_mod_cast (heq _ (t i)).trans (hvanish i)

end OMA.R_opg_5_local_tensions_R1_H2_R1
