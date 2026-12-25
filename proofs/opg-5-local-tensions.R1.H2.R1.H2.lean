import OMAReductions.R_opg_5_local_tensions_R1_H2_R1

/-! Integral-period rounding with closed heights preserved. -/
namespace OMA.R_opg_5_local_tensions_R1_H2_R1

section
open OMA.S_opg_5_local_tensions
variable {V E : Type} {s d : E → V}

def realHeight (a : E → ℝ) {u v : V} (p : Walk s d u v) : ℝ :=
  match p with
  | .nil _ => 0
  | .step e r tail => (if r then -a e else a e) + realHeight a tail

def join {u v z : V} (p : Walk s d u v) (q : Walk s d v z) : Walk s d u z :=
  match p with
  | .nil _ => q
  | .step e r t => .step e r (join t q)

theorem height_join (a : E → ℝ) {u v z : V} (p : Walk s d u v) (q : Walk s d v z) :
    realHeight a (join p q) = realHeight a p + realHeight a q := by
  induction p with
  | nil => simp [join,realHeight]
  | step e r t ih => simp [join,realHeight,ih,add_assoc]

def backwardEdge (e : E) : (r : Bool) → Walk s d (endVertex s d e r) (startVertex s d e r)
  | false => .step e true (.nil (s e))
  | true => .step e false (.nil (d e))

def backwards {u v : V} (p : Walk s d u v) : Walk s d v u :=
  match p with
  | .nil u => .nil u
  | .step e r t => join (backwards t) (backwardEdge e r)

theorem height_backwards (a : E → ℝ) {u v : V} (p : Walk s d u v) :
    realHeight a (backwards p) = -realHeight a p := by
  induction p with
  | nil => simp [backwards,realHeight]
  | step e r t ih =>
    rw [backwards,height_join,ih]
    cases r <;> simp [backwardEdge,realHeight]

/-- A path from the same representative to every vertex of each component.
No connectedness, nonemptiness or finiteness assumption is needed. -/
theorem component_paths (s d : E → V) :
    ∃ (base : V → V) (_path : ∀ v, Walk s d (base v) v), ∀ e, base (s e) = base (d e) := by
  classical
  let rel : Setoid V := {
    r := fun u v => Nonempty (Walk s d u v)
    iseqv := ⟨fun u => ⟨.nil u⟩, fun ⟨p⟩ => ⟨backwards p⟩, fun ⟨p⟩ ⟨q⟩ => ⟨join p q⟩⟩ }
  let cls : V → Quotient rel := Quotient.mk rel
  let base (v : V) := (cls v).out
  have reaches (v : V) : Nonempty (Walk s d (base v) v) :=
    @Quotient.exact V rel (base v) v (Quotient.out_eq (cls v))
  refine ⟨base,fun v => (reaches v).some,fun e => ?_⟩
  have same : cls (s e) = cls (d e) := Quotient.sound (show rel.r (s e) (d e) from
    ⟨Walk.step e false (.nil (d e))⟩)
  exact congrArg Quotient.out same

theorem evaluator_unique (a : E → ℝ) (H : ∀ u v, Walk s d u v → ℝ)
    (hz : ∀ u, H u u (.nil u) = 0)
    (hs : ∀ e r v (p : Walk s d (endVertex s d e r) v),
      H _ _ (.step e r p) = (if r then -a e else a e) + H _ _ p)
    {u v : V} (p : Walk s d u v) : H _ _ p = realHeight a p := by
  induction p with
  | nil u => exact hz u
  | step e r t ih => rw [hs,ih,realHeight]
end

section
open OMA.S_opg_5_local_tensions
variable {V E : Type} {s d : E → V}

theorem based_period (a : E → ℝ)
    (integ : ∀ u (p : Walk s d u u), ∃ z : ℤ, realHeight a p = z)
    (e : E) {b c : V} (p : Walk s d b (s e)) (q : Walk s d c (d e)) (hbc : b=c) :
    ∃ z : ℤ, realHeight a p + a e - realHeight a q = z := by
  subst c
  let edge : Walk s d (s e) (d e) := .step e false (.nil (d e))
  obtain ⟨z,hz⟩ := integ b (join (join p edge) (backwards q))
  refine ⟨z,?_⟩
  rw [height_join,height_join,height_backwards] at hz
  simpa [edge,realHeight,sub_eq_add_neg] using hz

/-- Subtract a coboundary of vertex phases in [0,1), keeping the edge
perturbation strictly smaller than one in both directions. -/
theorem phase_round (a : E → ℝ)
    (integ : ∀ u (p : Walk s d u u), ∃ z : ℤ, realHeight a p = z) :
    ∃ (f : V → ℝ) (w : E → ℤ), (∀ v, 0 ≤ f v ∧ f v < 1) ∧
      ∀ e, (w e : ℝ) = a e + f (s e) - f (d e) := by
  classical
  obtain ⟨base,path,hedge⟩ := component_paths s d
  let U := fun v => realHeight a (path v)
  have hp (e : E) : ∃ z : ℤ, U (s e) + a e - U (d e) = z :=
    based_period a integ e (path _) (path _) (hedge e)
  choose z hz using hp
  refine ⟨fun v => Int.fract (U v),fun e => z e - ⌊U (s e)⌋ + ⌊U (d e)⌋,
    fun v => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,fun e => ?_⟩
  push_cast
  linarith [hz e,Int.floor_add_fract (U (s e)),Int.floor_add_fract (U (d e))]

theorem height_round (a : E → ℝ) (f : V → ℝ) (w : E → ℤ)
    (he : ∀ e, (w e : ℝ) = a e + f (s e) - f (d e)) {u v : V} (p : Walk s d u v) :
    (p.height w : ℝ) = realHeight a p + f u - f v := by
  induction p with
  | nil => simp [Walk.height,realHeight]
  | step e r tail ih =>
    cases r <;> simp only [Walk.height,realHeight,Bool.false_eq_true,if_false,if_true,
      Int.cast_add,Int.cast_neg,he,startVertex,endVertex] at ih ⊢ <;> linarith

theorem edge_bounds {a f g : ℝ} {w : ℤ} (ha : 1 ≤ |a| ∧ |a| ≤ 4)
    (hf : 0 ≤ f ∧ f < 1) (hg : 0 ≤ g ∧ g < 1) (he : (w:ℝ)=a+f-g) :
    0 < |w| ∧ |w| < 5 := by
  have hlo : (-5:ℝ) < w := by linarith [(abs_le.mp ha.2).1,hf.1,hg.2]
  have hhi : (w:ℝ) < 5 := by linarith [(abs_le.mp ha.2).2,hf.2,hg.1]
  have hn : (w:ℝ) ≠ 0 := by
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h] at ha
      linarith [ha.1,hf.1,hg.2]
    · rw [abs_of_neg (lt_of_not_ge h)] at ha
      linarith [ha.1,hf.2,hg.1]
  exact_mod_cast (show 0 < |(w:ℝ)| ∧ |(w:ℝ)| < 5 from ⟨abs_pos.mpr hn,abs_lt.mpr ⟨hlo,hhi⟩⟩)

theorem rounding : H2 := by
  intro V E s d a H hb hz hs hi
  have hh {u v : V} (p : Walk s d u v) : H u v p = realHeight a p := evaluator_unique a H hz hs p
  obtain ⟨f,w,hf,hw⟩ := phase_round a (fun u p => (hh p) ▸ hi u p)
  refine ⟨w, fun e => edge_bounds (hb e) (hf _) (hf _) (hw e), fun u p => ?_⟩
  rw [hh,height_round a f w hw]
  ring
end

section
open OMA.S_opg_5_local_tensions

/-- Integral feasibility embeds into real period feasibility with the
very same threshold, test family, and all signed closed-walk heights. -/
theorem lift_integer : OMA.R_opg_5_local_tensions_R1.H2 → H1 := by
  rintro ⟨c,h⟩
  refine ⟨c,?_⟩
  intro S V E _ _ _ _ _ _ _ _ G ht hs hw hn
  dsimp only
  intro m hm b t htests
  obtain ⟨w,hb,hvanish⟩ := h S V E G ht hs hw hn m hm b t htests
  refine ⟨fun e => (w e : ℝ),fun _ _ p => (p.height w : ℝ),fun e => ?_,fun u => ?_,
    fun e r v p => ?_,fun u p => ⟨p.height w,rfl⟩,fun i => ?_⟩
  · change 1 ≤ |(w e:ℝ)| ∧ |(w e:ℝ)| ≤ 4
    have he := hb e
    exact_mod_cast (show (1:ℤ) ≤ |w e| ∧ |w e| ≤ 4 by omega)
  · simp [Walk.height]
  · cases r <;> simp [Walk.height]
  · change ((t i).height w : ℝ) = 0
    exact_mod_cast hvanish i

theorem real_iff_integer : H1 ↔ OMA.R_opg_5_local_tensions_R1.H2 :=
  ⟨fun h => main h rounding, lift_integer⟩

/-- For each edge the corrected weight lies between floor and ceiling.
In particular integral input edges are left fixed. -/
theorem floor_ceiling {a f g : ℝ} {w : ℤ} (hf : 0 ≤ f ∧ f < 1)
    (hg : 0 ≤ g ∧ g < 1) (he : (w:ℝ)=a+f-g) : ⌊a⌋ ≤ w ∧ w ≤ ⌈a⌉ := by
  constructor
  · by_contra! h
    have h' : (w:ℝ)+1 ≤ (⌊a⌋:ℤ) := by exact_mod_cast (show w+1 ≤ ⌊a⌋ by omega)
    linarith [Int.floor_le a,hf.1,hg.2]
  · by_contra! h
    have h' : (⌈a⌉:ℝ)+1 ≤ w := by exact_mod_cast (show ⌈a⌉+1 ≤ w by omega)
    linarith [Int.le_ceil a,hf.2,hg.1]

/-- Every integral-period real cochain rounds simultaneously, without
size bounds, retaining all periods and choosing floor or ceiling per edge. -/
theorem round_between {V E : Type} {s d : E → V} (a : E → ℝ)
    (h : ∀ u (p : Walk s d u u), ∃ z : ℤ, realHeight a p = z) :
    ∃ w : E → ℤ, (∀ e, ⌊a e⌋ ≤ w e ∧ w e ≤ ⌈a e⌉) ∧
      ∀ u (p : Walk s d u u), (p.height w : ℝ) = realHeight a p := by
  obtain ⟨f,w,hf,hw⟩ := phase_round a h
  refine ⟨w,fun e => floor_ceiling (hf _) (hf _) (hw e),fun u p => ?_⟩
  rw [height_round a f w hw]
  ring
end

end OMA.R_opg_5_local_tensions_R1_H2_R1

theorem OMA.solution : OMA.R_opg_5_local_tensions_R1_H2_R1.H2 := OMA.R_opg_5_local_tensions_R1_H2_R1.rounding
