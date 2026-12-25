import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_R1
import Mathlib

/-!
# Hilbert–Smith via a single recurrent homeomorphism

Credit: @ihor-sokoliuk

The dynamical question has no p-adic action in its hypotheses. Compactness
of the closure of the powers refers to the compact-open topology. Return
is required at every multiple of a sufficiently high power of p.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R2

open Set Filter TopologicalSpace
open scoped Topology

/-- Periodicity for a single generator on the given manifolds. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] (p : ℕ) [Fact p.Prime] (f : Y ≃ₜ Y),
      (IsCompact (closure (range (fun n : ℕ =>
        (⟨f^[n], f.continuous.iterate n⟩ : C(Y,Y))))) ∧
      ∀ K U : Set Y, IsCompact K → IsOpen U → K ⊆ U →
        ∃ m : ℕ, ∀ i : ℕ, p^m ∣ i → MapsTo (f^[i]) K U) →
      ∃ m : ℕ, ∀ x : Y, f^[p^m] x = x

/-- Continuous extension criterion, valid on locally compact Hausdorff spaces. -/
def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    (p : ℕ) [Fact p.Prime] (f : Y ≃ₜ Y),
    (∃ F : ℤ_[p] → C(Y,Y), Continuous F ∧
        (∀ k : ℕ, ∀ x, F (k : ℤ_[p]) x = f^[k] x) ∧
        ∀ a b x, F (a+b) x = F a (F b x)) ↔
      IsCompact (closure (range (fun n : ℕ =>
        (⟨f^[n], f.continuous.iterate n⟩ : C(Y,Y))))) ∧
      ∀ K U : Set Y, IsCompact K → IsOpen U → K ⊆ U →
        ∃ m : ℕ, ∀ i : ℕ, p^m ∣ i → MapsTo (f^[i]) K U

/-- A nonzero element fixing the entire space forces a whole p-power
to fix the entire space, by density of the natural multiples. -/
lemma kernel_period {Y : Type} [TopologicalSpace Y] [T2Space Y] (p : ℕ) [Fact p.Prime]
    [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y] {a : ℤ_[p]} (ha : a ≠ 0)
    (h : ∀ x : Y, a +ᵥ x = x) : ∀ x : Y, (p : ℤ_[p]) ^ a.valuation +ᵥ x = x := by
  intro x
  have hall : ∀ z : ℤ_[p], z * a +ᵥ x = x := by
    intro z
    refine PadicInt.denseRange_natCast.induction_on z ?_ ?_
    · exact isClosed_eq ((continuous_id.mul continuous_const).vadd continuous_const) continuous_const
    · intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, add_vadd, h, ih]
  have he : (↑((PadicInt.unitCoeff ha)⁻¹) : ℤ_[p]) * a = (p : ℤ_[p]) ^ a.valuation := by
    calc
      _ = (↑((PadicInt.unitCoeff ha)⁻¹) : ℤ_[p]) *
          (↑(PadicInt.unitCoeff ha) * (p : ℤ_[p]) ^ a.valuation) :=
        congrArg ((↑((PadicInt.unitCoeff ha)⁻¹) : ℤ_[p]) * ·) (PadicInt.unitCoeff_spec ha)
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [← he]
  exact hall _

/-- The extension is unique by density. -/
lemma extension_unique {Y : Type} [TopologicalSpace Y] [T2Space Y] (p : ℕ) [Fact p.Prime]
    {F G : ℤ_[p] → C(Y,Y)} (hf : Continuous F) (hg : Continuous G)
    (hn : ∀ n : ℕ, F n = G n) : F = G :=
  PadicInt.denseRange_natCast.equalizer hf hg (funext hn)

/-- Compactness of the family of powers implies relatively compact
orbits and equicontinuity expressed using neighborhoods of the diagonal. -/
lemma compact_dynamics {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    (f : Y ≃ₜ Y)
    (hc : IsCompact (closure (range (fun n : ℕ =>
      (⟨f^[n], f.continuous.iterate n⟩ : C(Y,Y)))))) (x : Y) :
    IsCompact (closure (range (fun n : ℕ => f^[n] x))) ∧
    ∀ W : Set (Y × Y), IsOpen W → (∀ y, (y,y) ∈ W) →
      ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ n : ℕ, (f^[n] x,f^[n] y) ∈ W := by
  let A := closure (range (fun n : ℕ => (⟨f^[n], f.continuous.iterate n⟩ : C(Y,Y))))
  have hA (n : ℕ) : (⟨f^[n], f.continuous.iterate n⟩ : C(Y,Y)) ∈ A :=
    subset_closure (mem_range_self n)
  constructor
  · have him : IsCompact ((fun g : C(Y,Y) => g x) '' A) :=
      hc.image (continuous_eval_const x)
    apply him.of_isClosed_subset isClosed_closure
    apply closure_minimal _ him.isClosed
    rintro _ ⟨n, rfl⟩
    exact ⟨_, hA n, rfl⟩
  · intro W ho hw
    let R := fun u : C(Y,Y) × Y => (u.1 x, u.1 u.2)
    have hR : Continuous R :=
      ((continuous_eval_const x).comp continuous_fst).prodMk continuous_eval
    have hsub : A ×ˢ ({x} : Set Y) ⊆ R ⁻¹' W := by
      rintro ⟨g,y⟩ ⟨_, hy⟩
      change y = x at hy
      subst y
      exact hw _
    obtain ⟨U,V,_,hv,hU,hV,hUV⟩ :=
      generalized_tube_lemma hc isCompact_singleton (ho.preimage hR) hsub
    exact ⟨V, hv.mem_nhds (hV rfl), fun y hy n => @hUV (_,y) ⟨hU (hA n), hy⟩⟩

/-- Conversely, a nonfaithful extension yields a p-power period, so
the dynamical conclusion follows from the parent exclusion. -/
lemma necessary (hex : H2) (h : OMA.R_Hilbert5_hilbert_smith_conjecture_R1.H3) : H1 := by
  intro d hd Y _ _ _ _ _ p _ f hf
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) Y
  obtain ⟨F,hF,hn,ha⟩ := (hex Y p f).mpr hf
  let _ : AddAction ℤ_[p] Y :=
    { vadd := fun a x => F a x
      zero_vadd := fun x => by change F 0 x = x; simpa using hn 0 x
      add_vadd := ha }
  let _ : ContinuousVAdd ℤ_[p] Y :=
    ⟨continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)⟩
  by_contra hbad
  apply h d hd (Y := Y) p
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  have hfix : ∀ x : Y, (a - b) +ᵥ x = x := by
    intro x
    rw [sub_eq_neg_add, add_vadd, hab x, neg_vadd_vadd]
  apply hbad
  refine ⟨(a-b).valuation, fun x => ?_⟩
  rw [← hn, Nat.cast_pow]
  exact kernel_period p (sub_ne_zero.mpr hne) hfix x

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_R1.H3 := by
  intro h hex d hd Y _ _ _ _ _ p _ hact hcont faith
  let _ : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) Y
  let f : Y ≃ₜ Y := Homeomorph.vadd (1 : ℤ_[p])
  let F : ℤ_[p] → C(Y,Y) := fun a => ⟨fun x => a +ᵥ x, continuous_const.vadd continuous_id⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F continuous_vadd
  have hn : ∀ k : ℕ, ∀ x, F (k : ℤ_[p]) x = f^[k] x := by
    intro k x
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      change (↑(k+1) : ℤ_[p]) +ᵥ x = (1 : ℤ_[p]) +ᵥ ((k : ℤ_[p]) +ᵥ x)
      rw [Nat.cast_succ, add_comm, add_vadd]
  obtain ⟨m,hm⟩ := h d hd p f ((hex Y p f).mp ⟨F,hF,hn,fun a b x => add_vadd a b x⟩)
  have hzero : ((p^m : ℕ) : ℤ_[p]) = 0 := faith.eq_of_vadd_eq_vadd (fun x => by
    rw [zero_vadd]
    exact (hn (p^m) x).trans (hm x))
  exact (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) hzero

end OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R2

