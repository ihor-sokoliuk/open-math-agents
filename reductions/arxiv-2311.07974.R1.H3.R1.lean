import OMAReductions.R_arxiv_2311_07974_R1
import Mathlib

/-!
# A fundamental arc for the half-turn

Credit: @ihor-sokoliuk

The residual obstruction is phrased using two complementary open arcs
of an isotopy endpoint. A single fixed image point and range invariance
already force the fixed set to have cardinality two.
-/

namespace OMA.R_arxiv_2311_07974_R1_H3_R1

open OMA.S_arxiv_2311_07974 Set

/-- Rule out doubling a single arc between axis contacts in the
specified Legendrian isotopy class. -/
def H1 : Prop :=
  ∀ K : Curve, IsLegendrian K → IsMirror10125 K → HasTB K (-6) →
    ∀ J : Curve, LegendrianIsotopic K J →
      ∀ a b : ℝ, a < b → b < a + turn →
        halfTurn (J a) = J a → halfTurn (J b) = J b →
          (deriv J a 0 = 0 ∧ deriv J a 1 ≠ 0 ∧ deriv J a 2 = 0) →
          (deriv J b 0 = 0 ∧ deriv J b 1 ≠ 0 ∧ deriv J b 2 = 0) →
          halfTurn '' (J '' Ioo a b) ≠ J '' Ioo b (a + turn)

/-- A half-turn preserving the range and fixing the cut point acts
as a continuous order-reversing involution on the open parameter interval. -/
def H2 : Prop :=
  ∀ J : Curve, IsKnot J → ∀ a : ℝ, halfTurn (J a) = J a →
    halfTurn '' range J = range J →
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioo a (a + turn)) ∧ StrictAntiOn f (Ioo a (a + turn)) ∧
      ∀ s ∈ Ioo a (a + turn), f s ∈ Ioo a (a + turn) ∧
        f (f s) = s ∧ J (f s) = halfTurn (J s)

lemma period_pos : 0 < turn := by
  unfold turn
  positivity

lemma twice (x : Space) : halfTurn (halfTurn x) = x := by
  funext i
  fin_cases i <;> simp [halfTurn]

lemma one_period {J : Curve} (hj : IsKnot J) (a : ℝ) : InjOn J (Ico a (a + turn)) := by
  rintro x ⟨hxa, hxt⟩ y ⟨hya, hyt⟩ eq
  obtain ⟨n, hn⟩ := hj.2.2.2 x y eq
  rcases lt_trichotomy n 0 with neg | zero | pos
  · have h : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right h period_pos.le]
  · simpa [zero] using hn
  · have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right h period_pos.le]

/-- The orbit of any one point under an interval involution brackets
a fixed point. Strict order reversal ensures uniqueness. -/
lemma second_point {a c : ℝ} (hac : a < c) {f : ℝ → ℝ}
    (cont : ContinuousOn f (Ioo a c)) (anti : StrictAntiOn f (Ioo a c))
    (inv : ∀ t ∈ Ioo a c, f t ∈ Ioo a c ∧ f (f t) = t) :
    ∃! t, t ∈ Ioo a c ∧ f t = t := by
  obtain ⟨u, hu⟩ := exists_between hac
  obtain ⟨hv, he⟩ := inv u hu
  have existsFix : ∃ t ∈ Ioo a c, f t = t := by
    rcases le_total (f u) u with h | h
    · exact isPreconnected_Ioo.intermediate_value₂ hu hv cont continuousOn_id h
        (by change f u ≤ f (f u); rwa [he])
    · exact isPreconnected_Ioo.intermediate_value₂ hv hu cont continuousOn_id
        (by change f (f u) ≤ f u; rwa [he]) h
  obtain ⟨b, hb, hfb⟩ := existsFix
  refine ⟨b, ⟨hb, hfb⟩, ?_⟩
  rintro t ⟨ht, hft⟩
  rcases lt_trichotomy t b with lt | eq | gt
  · have h := anti ht hb lt
    rw [hfb, hft] at h
    exact (h.asymm lt).elim
  · exact eq
  · have h := anti hb ht gt
    rw [hfb, hft] at h
    exact (h.asymm gt).elim

/-- The two fixed image points are exactly the endpoints of a
fundamental arc. The half-turn exchanges its interior and the other
open arc. -/
lemma fundamental_arc (cut : H2) {J : Curve} (hj : IsKnot J)
    {a : ℝ} (ha : halfTurn (J a) = J a)
    (stable : halfTurn '' range J = range J) :
    ∃ b ∈ Ioo a (a + turn), halfTurn (J b) = J b ∧
      halfTurn '' (J '' Ioo a b) = J '' Ioo b (a + turn) ∧
      {x ∈ range J | halfTurn x = x} = {J a, J b} ∧ J a ≠ J b := by
  obtain ⟨f, cont, anti, lift⟩ := cut J hj a ha stable
  have lt : a < a + turn := by linarith [period_pos]
  obtain ⟨b, ⟨hb, hfb⟩, unique⟩ := second_point lt cont anti
    (fun t ht ↦ ⟨(lift t ht).1, (lift t ht).2.1⟩)
  have fixb : halfTurn (J b) = J b := by
    rw [← (lift b hb).2.2, hfb]
  refine ⟨b, hb, fixb, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hi : s ∈ Ioo a (a + turn) := ⟨hs.1, hs.2.trans hb.2⟩
      have ord := anti hi hb hs.2
      rw [hfb] at ord
      exact ⟨f s, ⟨ord, (lift s hi).1.2⟩, (lift s hi).2.2⟩
    · rintro ⟨s, hs, rfl⟩
      have hi : s ∈ Ioo a (a + turn) := ⟨hb.1.trans hs.1, hs.2⟩
      have ord := anti hb hi hs.1
      rw [hfb] at ord
      exact ⟨halfTurn (J s), ⟨f s, ⟨(lift s hi).1.1, ord⟩, (lift s hi).2.2⟩, twice _⟩
  · ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hfix⟩
      obtain ⟨s, hs, he⟩ := hj.1.exists_mem_Ico period_pos t a
      rw [he] at hfix ⊢
      rcases hs.1.eq_or_lt with h | h
      · exact Or.inl (congrArg J h.symm)
      have hi : s ∈ Ioo a (a + turn) := ⟨h, hs.2⟩
      obtain ⟨hfs, _, eq⟩ := lift s hi
      have fs : f s = s := one_period hj a ⟨hfs.1.le, hfs.2⟩ hs (eq.trans hfix)
      exact Or.inr (congrArg J (unique s ⟨hi, fs⟩))
    · intro hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact ⟨mem_range_self _, ha⟩
      rw [mem_singleton_iff.mp hx]
      exact ⟨mem_range_self _, fixb⟩
  · exact fun eq ↦ hb.1.ne (one_period hj a (left_mem_Ico.mpr lt) ⟨hb.1.le, hb.2⟩ eq)

lemma strong_of_contact (cut : H2) {J : Curve} (hj : IsKnot J)
    {a : ℝ} (ha : halfTurn (J a) = J a)
    (stable : halfTurn '' range J = range J) : IsStronglyInvertible J := by
  obtain ⟨_, _, _, _, eq, ne⟩ := fundamental_arc cut hj ha stable
  exact ⟨stable, eq.symm ▸ ncard_pair ne⟩

lemma endpoint {K J : Curve} (iso : LegendrianIsotopic K J) : IsLegendrian J := by
  obtain ⟨F, _, hF, he⟩ := iso
  have eq : (fun s ↦ F (1, s)) = J := funext (fun s ↦ (he s).2)
  rw [← eq]
  exact hF 1 (right_mem_Icc.mpr zero_le_one)

lemma doubled_range {J : Curve} (hj : IsKnot J) {a b : ℝ}
    (ha : halfTurn (J a) = J a) (hb : halfTurn (J b) = J b)
    (double : halfTurn '' (J '' Ioo a b) = J '' Ioo b (a + turn)) :
    halfTurn '' range J = range J := by
  have sub : MapsTo halfTurn (range J) (range J) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, he⟩ := hj.1.exists_mem_Ico period_pos t a
    rw [he]
    rcases hs.1.eq_or_lt with eq | lt
    · rw [← eq, ha]
      exact mem_range_self _
    rcases lt_trichotomy s b with h | eq | h
    · have hm : halfTurn (J s) ∈ J '' Ioo b (a + turn) := by
        rw [← double]
        exact ⟨J s, ⟨s, ⟨lt, h⟩, rfl⟩, rfl⟩
      exact image_subset_range _ _ hm
    · rw [eq, hb]
      exact mem_range_self _
    · have hm : J s ∈ halfTurn '' (J '' Ioo a b) := by
        rw [double]
        exact ⟨s, ⟨h, hs.2⟩, rfl⟩
      obtain ⟨x, hx, eq⟩ := hm
      rw [← eq, twice]
      exact image_subset_range _ _ hx
  exact Subset.antisymm sub.image_subset (fun x hx ↦ ⟨halfTurn x, sub hx, twice x⟩)

open Filter Topology

/-- The first coordinate has no local inverse at a fixed point since
arbitrarily close points on opposite sides share that coordinate.
The Legendrian equation and immersion give a nonzero y-tangent. -/
lemma vertical_at (cut : H2) {J : Curve} (hj : IsLegendrian J)
    {a t : ℝ} (ha : halfTurn (J a) = J a)
    (stable : halfTurn '' range J = range J)
    (ht : t ∈ Ioo a (a + turn)) (fixed : halfTurn (J t) = J t) :
    deriv J t 0 = 0 ∧ deriv J t 1 ≠ 0 ∧ deriv J t 2 = 0 := by
  obtain ⟨f, cont, anti, lift⟩ := cut J hj.1 a ha stable
  obtain ⟨hft, _, eq⟩ := lift t ht
  have ft : f t = t := one_period hj.1 a ⟨hft.1.le, hft.2⟩ ⟨ht.1.le, ht.2⟩ (eq.trans fixed)
  have h0 : deriv J t 0 = 0 := by
    by_contra ne
    have der : HasStrictDerivAt (fun s ↦ J s 0) (deriv J t 0) t :=
      hasStrictDerivAt_pi.mp (hj.1.2.1.hasStrictDerivAt (by simp)) 0
    have local_inv := der.eventually_left_inverse ne
    have lim : Tendsto f (𝓝 t) (𝓝 t) := by
      have h : ContinuousAt f t := cont.continuousAt (isOpen_Ioo.mem_nhds ht)
      simpa only [ft] using h.tendsto
    have good : ∀ᶠ s in 𝓝 t, s ∈ Ioo a (a + turn) ∧ f s = s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht, local_inv, lim.eventually local_inv] with s hs hu hv
      have hsame : J (f s) 0 = J s 0 := congrFun (lift s hs).2.2 0
      exact ⟨hs, hv.symm.trans ((congrArg _ hsame).trans hu)⟩
    obtain ⟨s, ⟨hs, he⟩, hts⟩ := ((good.filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))).and eventually_mem_nhdsWithin).exists
    have h := anti ht hs hts
    rw [he, ft] at h
    exact h.asymm hts
  have h2 : deriv J t 2 = 0 := by rw [hj.2 t, h0, mul_zero]
  refine ⟨h0, ?_, h2⟩
  intro h1
  apply hj.1.2.2.1 t
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem main : H1 → H2 → OMA.R_arxiv_2311_07974_R1.H3 := by
  rintro obstruction cut K hl hm ht ⟨J, ⟨stable, card⟩, iso⟩
  obtain ⟨x, y, _, eq⟩ := ncard_eq_two.mp card
  have hx : x ∈ {p ∈ range J | halfTurn p = p} := eq.symm ▸ mem_insert x {y}
  obtain ⟨⟨a, rfl⟩, ha⟩ := hx
  have hj := (endpoint iso).1
  obtain ⟨b, hb, fixb, arcs, _⟩ := fundamental_arc cut hj ha stable
  have va : halfTurn (J (b - turn)) = J (b - turn) := by
    have e : J (b - turn) = J b := by
      simpa using (hj.1 (b - turn)).symm
    rwa [e]
  have hleft : a ∈ Ioo (b - turn) ((b - turn) + turn) := by
    constructor <;> linarith [hb.1, hb.2]
  exact obstruction K hl hm ht J iso a b hb.1 hb.2 ha fixb
    (vertical_at cut (endpoint iso) va stable hleft ha)
    (vertical_at cut (endpoint iso) ha stable hb fixb) arcs

lemma doubling_iff (cut : H2) : OMA.R_arxiv_2311_07974_R1.H3 ↔ H1 := by
  refine ⟨?_, fun h ↦ main h cut⟩
  intro excl K hl hm ht J iso a b _ _ ha hb _ _ double
  have hj := (endpoint iso).1
  exact excl K hl hm ht ⟨J, strong_of_contact cut hj ha
    (doubled_range hj ha hb double), iso⟩

end OMA.R_arxiv_2311_07974_R1_H3_R1

