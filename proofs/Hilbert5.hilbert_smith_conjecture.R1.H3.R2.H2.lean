import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R2

/-!
# The p-adic extension criterion for iterates

Credit: @ihor-sokoliuk

For the forward direction we use the parent theorem
exists_pow_vadd_compact_subset by @Cameron-Lyons.
-/

open Set Filter
open scoped Topology

namespace CyclicReturn

variable {Y : Type} [TopologicalSpace Y] {p : ℕ} [Fact p.Prime]

/-- Congruence of two natural indices sufficiently close in the p-adic metric. -/
lemma divides_sub {i j m : ℕ} (hij : i ≤ j)
    (hd : dist (j : ℤ_[p]) i ≤ (p : ℝ) ^ (-m : ℤ)) : p^m ∣ j-i := by
  have he : ((↑(j-i) : ℤ) : ℤ_[p]) = (j : ℤ_[p]) - i := by
    rw [Int.cast_natCast, Nat.cast_sub hij]
  have hd' : (p^m : ℤ) ∣ (↑(j-i) : ℤ) := by
    apply PadicInt.norm_int_le_pow_iff_dvd.mp
    rw [he, ← dist_eq_norm]
    exact hd
  exact_mod_cast hd'

/-- A point of the graph closure can be approximated simultaneously
in the index and at any fixed evaluation point. -/
lemma approximate (g : ℕ → C(Y,Y)) {z : ℤ_[p]} {F : C(Y,Y)}
    (hf : (z,F) ∈ closure (range (fun n : ℕ => ((n : ℤ_[p]), g n))))
    {x : Y} {K : Set Y} (hx : F x ∈ interior K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ i : ℕ, dist (i : ℤ_[p]) z < δ ∧ g i x ∈ K := by
  let V := (fun A : C(Y,Y) => A x) ⁻¹' interior K
  have ho : IsOpen V := isOpen_interior.preimage (continuous_eval_const x)
  obtain ⟨_, h, i, rfl⟩ := mem_closure_iff.mp hf (Metric.ball z δ ×ˢ V)
    (Metric.isOpen_ball.prod ho) ⟨Metric.mem_ball_self hδ, hx⟩
  exact ⟨i, h.1, interior_subset h.2⟩

/-- If two approximants have sufficiently close indices, a later orbit
point must be in the specified open neighborhood of the earlier one. -/
lemma later_mem (f : Y ≃ₜ Y) {K U : Set Y} {k m i j : ℕ} {x : Y}
    (hret : ∀ l : ℕ, p^k ∣ l → MapsTo (f^[l]) K U) (hkm : k ≤ m)
    (hi : f^[i] x ∈ K) (hij : i ≤ j)
    (hd : dist (j : ℤ_[p]) i ≤ (p : ℝ) ^ (-m : ℤ)) : f^[j] x ∈ U := by
  have he := hret (j-i) ((pow_dvd_pow p hkm).trans (divides_sub hij hd)) hi
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij] at he
  exact he

variable [T2Space Y] [LocallyCompactSpace Y]

/-- Disjoint compact neighborhoods separate putative different values
over a single index. Either ordering of approximants gives a contradiction. -/
lemma fiber_unique (f : Y ≃ₜ Y) (g : ℕ → C(Y,Y)) (hg : ∀ n x, g n x = f^[n] x)
    (hr : ∀ K U : Set Y, IsCompact K → IsOpen U → K ⊆ U →
      ∃ m : ℕ, ∀ i : ℕ, p^m ∣ i → MapsTo (f^[i]) K U)
    {z : ℤ_[p]} {F G : C(Y,Y)}
    (hf : (z,F) ∈ closure (range (fun n : ℕ => ((n : ℤ_[p]), g n))))
    (hg' : (z,G) ∈ closure (range (fun n : ℕ => ((n : ℤ_[p]), g n)))) :
    F = G := by
  ext x
  by_contra hne
  obtain ⟨U,V,hU,hV,hx,hy,hdis⟩ := t2_separation hne
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset hU hx
  obtain ⟨L,hL,hyL,hLV⟩ := exists_compact_subset hV hy
  obtain ⟨a,ha⟩ := hr K U hK hU hKU
  obtain ⟨b,hb⟩ := hr L V hL hV hLV
  let m := a+b
  let δ := (p : ℝ) ^ (-m : ℤ)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd : 0 < δ / 2 := by unfold δ; positivity
  obtain ⟨i,hi,hi'⟩ := approximate g hf hxK hd
  obtain ⟨j,hj,hj'⟩ := approximate g hg' hyL hd
  rw [hg] at hi' hj'
  have hij : dist (j : ℤ_[p]) i ≤ δ := by
    refine (dist_triangle_right _ _ z).trans ?_
    linarith
  rcases le_total i j with h | h
  · exact Set.disjoint_left.mp hdis (later_mem f ha (Nat.le_add_right a b) hi' h hij)
      (hLV hj')
  · rw [dist_comm] at hij
    exact Set.disjoint_left.mp hdis (hKU hi')
      (later_mem f hb (Nat.le_add_left b a) hj' h hij)

/-- A compact graph closure with singleton fibers is a continuous graph. -/
lemma extend (f : Y ≃ₜ Y) (g : ℕ → C(Y,Y)) (hg : ∀ n x, g n x = f^[n] x)
    (hc : IsCompact (closure (range g)))
    (hr : ∀ K U : Set Y, IsCompact K → IsOpen U → K ⊆ U →
      ∃ m : ℕ, ∀ i : ℕ, p^m ∣ i → MapsTo (f^[i]) K U) :
    ∃ F : ℤ_[p] → C(Y,Y), Continuous F ∧ ∀ n : ℕ, F n = g n := by
  let A := closure (range (fun n : ℕ => ((n : ℤ_[p]), g n)))
  have hm (n : ℕ) : ((n : ℤ_[p]),g n) ∈ A := subset_closure (mem_range_self n)
  have hA : IsCompact A := by
    apply (isCompact_univ.prod hc).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_univ.prod isClosed_closure)
    rintro _ ⟨n,rfl⟩
    exact ⟨mem_univ _, subset_closure (mem_range_self n)⟩
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let π : A → ℤ_[p] := fun t => t.val.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have hs : Function.Surjective π := by
    intro z
    change z ∈ range π
    exact PadicInt.denseRange_natCast.induction_on z (isCompact_range hπ).isClosed
      (fun n => ⟨⟨_, hm n⟩, rfl⟩)
  have hi : Function.Injective π := by
    rintro ⟨⟨z,F⟩,hf⟩ ⟨⟨w,G⟩,hg'⟩ he
    change z = w at he
    subst w
    exact Subtype.ext (Prod.ext rfl (fiber_unique f g hg hr hf hg'))
  let e : A ≃ₜ ℤ_[p] :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π ⟨hi,hs⟩) hπ
  refine ⟨fun z => (e.symm z).val.2,
    continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous), fun n => ?_⟩
  have he : e.symm (n : ℤ_[p]) = ⟨_,hm n⟩ := e.symm_apply_apply ⟨_,hm n⟩
  exact congrArg (fun u : A => u.val.2) he

/-- Continuity extends the semigroup identity from natural powers in
both coordinates at once. -/
lemma addition (f : Y ≃ₜ Y) {F : ℤ_[p] → C(Y,Y)} (hF : Continuous F)
    (hn : ∀ n : ℕ, ∀ x, F n x = f^[n] x) (a b : ℤ_[p]) (x : Y) :
    F (a+b) x = F a (F b x) := by
  have h₁ : Continuous (fun t : ℤ_[p] × ℤ_[p] => F (t.1 + t.2) x) :=
    (continuous_eval_const x).comp (hF.comp continuous_add)
  have h₂ : Continuous (fun t : ℤ_[p] × ℤ_[p] => F t.1 (F t.2 x)) :=
    continuous_eval.comp ((hF.comp continuous_fst).prodMk
      ((continuous_eval_const x).comp (hF.comp continuous_snd)))
  refine congrFun ((PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast).equalizer
    h₁ h₂ (funext fun ⟨i,j⟩ => ?_)) (a,b)
  change F ((i : ℤ_[p]) + j) x = F i (F j x)
  rw [← Nat.cast_add, hn, hn, hn, Function.iterate_add_apply]

end CyclicReturn

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R2.H2 := by
  intro Y _ _ _ p _ f
  let g := fun n : ℕ => (⟨f^[n], f.continuous.iterate n⟩ : C(Y,Y))
  constructor
  · rintro ⟨F,hF,hn,ha⟩
    constructor
    · have hc := isCompact_range hF
      apply hc.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hc.isClosed
      rintro _ ⟨n,rfl⟩
      exact ⟨(n : ℤ_[p]), ContinuousMap.ext (hn n)⟩
    · let _ : AddAction ℤ_[p] Y :=
        { vadd := fun a x => F a x
          zero_vadd := fun x => by change F 0 x = x; simpa using hn 0 x
          add_vadd := ha }
      let _ : ContinuousVAdd ℤ_[p] Y :=
        ⟨continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)⟩
      intro K U hK hU hKU
      obtain ⟨m,hm⟩ := OMA.R_Hilbert5_hilbert_smith_conjecture_R1.exists_pow_vadd_compact_subset p hK hU hKU
      refine ⟨m, ?_⟩
      rintro i ⟨j,rfl⟩ x hx
      rw [← hn, Nat.cast_mul, Nat.cast_pow]
      exact hm j x hx
  · rintro ⟨hc,hr⟩
    obtain ⟨F,hF,he⟩ := CyclicReturn.extend f g (fun _ _ => rfl) hc hr
    have hn : ∀ n : ℕ, ∀ x, F n x = f^[n] x := by
      intro n x
      rw [he]
      rfl
    exact ⟨F,hF,hn,CyclicReturn.addition f hF hn⟩

