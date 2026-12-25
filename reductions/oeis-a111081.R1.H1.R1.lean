import OMAReductions.R_oeis_a111081_R1
import Mathlib

/-!
# First passage times for alternating expansion discrepancy

Credit: @ihor-sokoliuk

Only two-letter seeds are tested. At a candidate depth test all four,
then test the two mixed pairs one step later. These finite tests propagate
to all twelve seeds within two steps. Summing the first passage times
with weights 4^(-j) is equivalent to the parent's square summability.
-/

open Finset Filter OMA.S_oeis_a111081
open scoped Topology

namespace OMA.R_oeis_a111081_R1_H1_R1

/-- First depths passing the four pair tests and the two extra tests. -/
def H1 : Prop :=
  ∃ T : ℕ → ℕ, Summable (fun j => (T j : ℝ) / (4:ℝ)^j) ∧
    ∀ j : ℕ, IsLeast {d : ℕ |
      ∀ a b : ℕ, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) →
        ∀ ss : List Bool, (ss.length = d ∨ (a ≠ b ∧ ss.length = d+1)) →
          let v := ss.foldl (fun q s => expand (if s then 2 else 1) q) [a,b]
          |(v.count 2 : ℝ) - (v.count 1 : ℝ)| ≤ (1/2:ℝ)^j * (v.length : ℝ)}
        (T j)

/-- Sum the same nonnegative array by depths or by thresholds. -/
def H2 : Prop :=
  ∀ T : ℕ → ℕ,
    Summable (fun d : ℕ => ∑' j : ℕ, if d < T j then (1/4:ℝ)^j else 0) ↔
      Summable (fun j : ℕ => (T j : ℝ) / (4:ℝ)^j)

lemma layer_summable (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun j : ℕ => if P j then (1/4:ℝ)^j else 0) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num))
  · split <;> positivity
  · split <;> first | exact le_rfl | positivity

/-- The strict dyadic layers below x carry mass between x²/3 and
4x²/3. Only the lower bound needs x ≤ 1. -/
lemma layer_bounds (x : ℝ) (hx : 0 ≤ x) :
    let F := ∑' j : ℕ, if (1/2:ℝ)^j < x then (1/4:ℝ)^j else 0
    F ≤ (4/3:ℝ)*x^2 ∧ (x ≤ 1 → x^2 ≤ 3*F) := by
  intro F
  rcases hx.eq_or_lt with e|h
  · subst x
    have hf : F = 0 := by
      have nh (j : ℕ) : ¬ (1/2:ℝ)^j < 0 := not_lt.mpr (by positivity)
      simp only [F,if_neg (nh _),tsum_zero]
    simp [hf]
  have hit : ∃ j : ℕ, (1/2:ℝ)^j < x :=
    exists_pow_lt_of_lt_one h (by norm_num)
  let a := Nat.find hit
  have ha : (1/2:ℝ)^a < x := Nat.find_spec hit
  have hm (j : ℕ) (hj : j < a) : ¬ (1/2:ℝ)^j < x :=
    Nat.find_min hit hj
  have eq : F = (4/3:ℝ)*((1/2:ℝ)^a)^2 := by
    have hs := layer_summable (fun j => (1/2:ℝ)^j < x)
    unfold F
    rw [← hs.sum_add_tsum_nat_add a,sum_eq_zero (fun j hj => if_neg (hm j (mem_range.mp hj))),
      zero_add]
    have he (j : ℕ) : (1/2:ℝ)^(j+a) < x :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : a ≤ j+a)) ha
    simp_rw [if_pos (he _),pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      ← pow_mul,mul_comm a, pow_mul]
    norm_num
  rw [eq]
  constructor
  · gcongr
  · intro hx1
    have hp : 0 < a := by
      by_contra! hn
      rw [show a = 0 by omega,pow_zero] at ha
      linarith
    have hu := le_of_not_gt (hm (a-1) (by omega))
    have ht : x ≤ 2*(1/2:ℝ)^a := by
      conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ]
      linarith
    nlinarith

lemma layer_mono (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ j, P j → Q j) :
    (∑' j : ℕ, if P j then (1/4:ℝ)^j else 0) ≤
      ∑' j : ℕ, if Q j then (1/4:ℝ)^j else 0 := by
  refine (layer_summable P).tsum_le_tsum (fun j => ?_) (layer_summable Q)
  by_cases hp : P j
  · simp [hp,h j hp]
  · rw [if_neg hp]
    split <;> positivity

lemma trivial_bound (v : List ℕ) :
    |(v.count 2:ℝ) - v.count 1| ≤ (v.length:ℝ) := by
  have h1 : (v.count 1:ℝ) ≤ v.length := by exact_mod_cast List.count_le_length
  have h2 : (v.count 2:ℝ) ≤ v.length := by exact_mod_cast List.count_le_length
  exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (v.count 1)],
    by linarith [Nat.cast_nonneg (α:=ℝ) (v.count 2)]⟩

-- Credit: @sturdy4days
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fb0f6d227202f1c09580199866a508570c2cd4b/reductions/oeis-a111081.R1.lean#L39-L59 (via LTS Wiki)
lemma expand_join (s : Bool) (u v : List ℕ) :
    ∃ t : Bool, expand (if s then 2 else 1) (u ++ v) =
      expand (if s then 2 else 1) u ++ expand (if t then 2 else 1) v := by
  induction u generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons a u ih =>
    obtain ⟨t, h⟩ := ih (!s)
    refine ⟨t, ?_⟩
    cases s <;> simp [expand,List.append_assoc] at h ⊢ <;> exact h

-- Credit: @sturdy4days
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fb0f6d227202f1c09580199866a508570c2cd4b/reductions/oeis-a111081.R1.lean#L39-L59 (via LTS Wiki)
lemma fold_join (ss : List Bool) (u v : List ℕ) :
    let step := fun (q : List ℕ) (s : Bool) => expand (if s then 2 else 1) q
    ∃ ts : List Bool, ts.length=ss.length ∧
      ss.foldl step (u++v) = ss.foldl step u ++ ts.foldl step v := by
  dsimp only
  induction ss generalizing u v with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨t,ht⟩ := expand_join s u v
    obtain ⟨ts,hlen,he⟩ := ih (expand (if s then 2 else 1) u) (expand (if t then 2 else 1) v)
    exact ⟨t::ts,by simp [hlen],by simpa only [List.foldl_cons,ht] using he⟩

/-- Every short input except 111 expands into pairs and one-step images
of mixed pairs. In particular both expansions of 111 enter this list. -/
lemma blocks {P : List ℕ → Prop} (join : ∀ u v, P u → P v → P (u++v))
    (h : ∀ w ∈ ([[1,1],[1,2],[2,1],[2,2],[1,1,2],[1,2,2],[2,1,1],[2,2,1]] : List (List ℕ)), P w)
    (v : List ℕ) (hv : v ∈ [[1,1],[1,2],[2,1],[2,2],[1,1,2],[1,2,2],[2,1,1],[2,2,1],[1,2,1],[2,1,2],[2,2,2]]) (s : Bool) :
    P (expand (if s then 2 else 1) v) := by
  have h11 := h [1,1] (by decide)
  have h12 := h [1,2] (by decide)
  have h21 := h [2,1] (by decide)
  have h22 := h [2,2] (by decide)
  have h112 := h [1,1,2] (by decide)
  have h122 := h [1,2,2] (by decide)
  have h211 := h [2,1,1] (by decide)
  have h221 := h [2,2,1] (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases s
    · exact h12
    · exact h21
  · cases s
    · exact h122
    · exact h211
  · cases s
    · exact h112
    · exact h221
  · cases s
    · exact (join [1,1] [2,2] h11 h22)
    · exact (join [2,2] [1,1] h22 h11)
  · cases s
    · exact (join [1,2] [1,1] h12 h11)
    · exact (join [2,1] [2,2] h21 h22)
  · cases s
    · exact (join [1,2] [2,1,1] h12 h211)
    · exact (join [2,1] [1,2,2] h21 h122)
  · cases s
    · exact (join [1,1] [2,1] h11 h21)
    · exact (join [2,2] [1,2] h22 h12)
  · cases s
    · exact (join [1,1] [2,2,1] h11 h221)
    · exact (join [2,2] [1,1,2] h22 h112)
  · cases s
    · exact (join [1,2] [2,1] h12 h21)
    · exact (join [2,1] [1,2] h21 h12)
  · cases s
    · exact (join [1,1] [2,1,1] h11 h211)
    · exact (join [2,2] [1,2,2] h22 h122)
  · cases s
    · exact (join [1,1] [2,2,1,1] h11 (join [2,2] [1,1] h22 h11))
    · exact (join [2,2] [1,1,2,2] h22 (join [1,1] [2,2] h11 h22))

lemma short_cases (w : List ℕ) (hw : ∀ a ∈ w, a = 1 ∨ a = 2)
    (lo : 2 ≤ w.length) (hi : w.length ≤ 3) :
    w = [1,1,1] ∨ w ∈ [[1,1],[1,2],[2,1],[2,2],[1,1,2],[1,2,2],[2,1,1],[2,2,1],[1,2,1],[2,1,2],[2,2,2]] := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨e,l⟩⟩⟩⟩
  · simp at lo
  · simp at lo
  · rcases hw a (by simp) with rfl|rfl <;>
      rcases hw b (by simp) with rfl|rfl <;> decide
  · rcases hw a (by simp) with rfl|rfl <;>
      rcases hw b (by simp) with rfl|rfl <;>
      rcases hw c (by simp) with rfl|rfl <;> decide
  · simp at hi
    omega

lemma pair_persists {d : ℕ} {ε : ℝ}
    (pair : ∀ a b : ℕ, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) →
      ∀ ss : List Bool, (ss.length = d ∨ (a ≠ b ∧ ss.length = d+1)) →
        let v := ss.foldl (fun q s => expand (if s then 2 else 1) q) [a,b]
        |(v.count 2 : ℝ) - (v.count 1 : ℝ)| ≤ ε * (v.length : ℝ))
    {m : ℕ} (hm : d+2 ≤ m) (w : List ℕ) (hw : ∀ a ∈ w, a=1 ∨ a=2)
    (lo : 2 ≤ w.length) (ss : List Bool) (hs : ss.length = m) :
    let v := ss.foldl (fun q s => expand (if s then 2 else 1) q) w
    |(v.count 2:ℝ) - (v.count 1:ℝ)| ≤ ε * (v.length:ℝ) := by
  let step := fun (q : List ℕ) (s : Bool) => expand (if s then 2 else 1) q
  let G := fun (v : List ℕ) => |(v.count 2:ℝ)-(v.count 1:ℝ)| ≤ ε * v.length
  let P := fun (k : ℕ) (u : List ℕ) =>
    ∀ ts : List Bool, ts.length = k → G (ts.foldl step u)
  have join (k : ℕ) (u v : List ℕ) (hu : P k u) (hv : P k v) : P k (u++v) := by
    intro ts ht
    obtain ⟨z,hz,he⟩ := fold_join ts u v
    change ts.foldl step (u++v) = _ at he
    rw [he]
    have h1 := hu ts ht
    have h2 := hv z (hz.trans ht)
    change G (ts.foldl step u ++ z.foldl step v)
    generalize ts.foldl step u = a at *
    generalize z.foldl step v = b at *
    simp only [G,List.count_append,List.length_append] at h1 h2 ⊢
    push_cast
    rw [show (a.count 2:ℝ)+b.count 2-(a.count 1+b.count 1) =
        ((a.count 2:ℝ)-a.count 1)+(b.count 2-b.count 1) by ring, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  let A : List (List ℕ) := [[1,1],[1,2],[2,1],[2,2],[1,1,2],[1,2,2],[2,1,1],[2,2,1]]
  let L : List (List ℕ) := [[1,1],[1,2],[2,1],[2,2],[1,1,2],[1,2,2],[2,1,1],[2,2,1],[1,2,1],[2,1,2],[2,2,2]]
  have init : ∀ u ∈ A, P d u := by
    intro u hu ts ht
    simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pair 1 1 (by decide) (by decide) ts (.inl ht)
    · exact pair 1 2 (by decide) (by decide) ts (.inl ht)
    · exact pair 2 1 (by decide) (by decide) ts (.inl ht)
    · exact pair 2 2 (by decide) (by decide) ts (.inl ht)
    · exact pair 2 1 (by decide) (by decide) (false::ts) (.inr ⟨by decide,by simp [ht]⟩)
    · exact pair 1 2 (by decide) (by decide) (false::ts) (.inr ⟨by decide,by simp [ht]⟩)
    · exact pair 1 2 (by decide) (by decide) (true::ts) (.inr ⟨by decide,by simp [ht]⟩)
    · exact pair 2 1 (by decide) (by decide) (true::ts) (.inr ⟨by decide,by simp [ht]⟩)
  have next (k : ℕ) (h : ∀ u ∈ A, P k u) : ∀ u ∈ L, P (k+1) u := by
    rintro u hu (_|⟨s,ts⟩) ht
    · simp at ht
    · exact blocks (join k) h u hu s ts (by simpa using ht)
  have h1 := next d init
  have incl : ∀ u ∈ A, u ∈ L := by unfold A L; decide
  have h2 := next (d+1) (fun u hu => h1 u (incl u hu))
  apply KolakoskiTest.discrepancy_persists (d:=d+2) (ε:=ε) _ hm w hw lo ss hs
  intro u hu hlo hhi
  change P (d+2) u
  rcases short_cases u hu hlo hhi with rfl|h
  · rintro (_|⟨s,ts⟩) ht
    · simp at ht
    · have ht' : ts.length = d+1 := by simpa using ht
      cases s
      · exact h1 [1,2,1] (by unfold L; decide) ts ht'
      · exact h1 [2,1,2] (by unfold L; decide) ts ht'
  · exact h2 u h

lemma enough (h : H1) (hswap : H2) : OMA.R_oeis_a111081_R1.H1 := by
  obtain ⟨T,ht,hl⟩ := h
  let F := fun d : ℕ => ∑' j : ℕ, if d < T j then (1/4:ℝ)^j else 0
  have hf (d : ℕ) : 0 ≤ F d :=
    tsum_nonneg fun j => by split <;> positivity
  have hF : Summable F := (hswap T).mpr ht
  let e := fun d : ℕ => if d < 2 then (1:ℝ) else Real.sqrt (3 * F (d-2))
  refine ⟨e,fun d => by unfold e; split <;> positivity,?_,?_⟩
  · apply (summable_nat_add_iff 2).mp
    refine (hF.mul_left 3).congr fun d => ?_
    simp only [e,show ¬d+2 < 2 by omega,if_false,Nat.add_sub_cancel,
      Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (hf d))]
  intro d w hw lo _ ss hlen
  let v := ss.foldl (fun q s => expand (if s then 2 else 1) q) w
  let D := |(v.count 2:ℝ)-v.count 1|
  change D ≤ e d * v.length
  by_cases h0 : d < 2
  · simpa only [e,if_pos h0,D,one_mul] using trivial_bound v
  by_cases hz : v.length = 0
  · have hu : D ≤ (v.length:ℝ) := trivial_bound v
    simpa [hz] using hu
  have hv : (0:ℝ) < v.length := by exact_mod_cast Nat.pos_of_ne_zero hz
  let x := D / v.length
  have hx : 0 ≤ x := by unfold x D; positivity
  have hx1 : x ≤ 1 := (div_le_one hv).mpr (trivial_bound v)
  have hb (j : ℕ) (hbad : (1/2:ℝ)^j < x) : d-2 < T j := by
    by_contra! hle
    have hu : D ≤ (1/2:ℝ)^j * v.length :=
      pair_persists (d:=T j) (ε:=(1/2:ℝ)^j) (hl j).1 (by omega : T j + 2 ≤ d)
        w hw lo ss hlen
    exact hbad.not_ge ((div_le_iff₀ hv).mpr hu)
  rw [← div_le_iff₀ hv,show e d = Real.sqrt (3*F (d-2)) by exact if_neg h0]
  exact Real.le_sqrt_of_sq_le (((layer_bounds x hx).2 hx1).trans
    (mul_le_mul_of_nonneg_left
      (layer_mono (fun j => (1/2:ℝ)^j < x) (fun j => d-2 < T j) hb) (by norm_num)))

lemma necessary (h : OMA.R_oeis_a111081_R1.H1) (hswap : H2) : H1 := by
  classical
  obtain ⟨e,hn,hs,he⟩ := h
  let good := fun (j d : ℕ) =>
    ∀ a b : ℕ, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) →
      ∀ ss : List Bool, (ss.length = d ∨ (a ≠ b ∧ ss.length = d+1)) →
        let v := ss.foldl (fun q s => expand (if s then 2 else 1) q) [a,b]
        |(v.count 2 : ℝ) - (v.count 1 : ℝ)| ≤ (1/2:ℝ)^j * (v.length : ℝ)
  have pass (j d : ℕ) (hsmall : e d ≤ (1/2:ℝ)^j) : good j d := by
    intro a b ha hb ss hlen
    have bin : ∀ i ∈ [a,b], i = 1 ∨ i = 2 := by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · exact ha
      · exact hb
    have hp := KolakoskiTest.discrepancy_persists (he d) (by omega : d ≤ ss.length)
      [a,b] bin (by simp) ss rfl
    exact hp.trans (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _))
  have hit (j : ℕ) : ∃ d, good j d := by
    obtain ⟨d,hd⟩ := (hs.tendsto_atTop_zero.eventually
      (gt_mem_nhds (show (0:ℝ) < ((1/2:ℝ)^j)^2 by positivity))).exists
    change e d ^ 2 < ((1/2:ℝ)^j)^2 at hd
    exact ⟨d,pass j d (by nlinarith [show 0 ≤ (1/2:ℝ)^j by positivity])⟩
  let T := fun j => Nat.find (hit j)
  refine ⟨T,(hswap T).mp ?_,fun j => ⟨Nat.find_spec (hit j),
    fun _ hd => Nat.find_min' (hit j) hd⟩⟩
  refine Summable.of_nonneg_of_le (fun d => tsum_nonneg fun j => by split <;> positivity)
    (fun d => ?_) (hs.mul_left (4/3:ℝ))
  have hbad (j : ℕ) (hd : d < T j) : (1/2:ℝ)^j < e d :=
    lt_of_not_ge fun hge => hd.not_ge (Nat.find_min' (hit j) (pass j d hge))
  exact (layer_mono (fun j => d < T j) (fun j => (1/2:ℝ)^j < e d) hbad).trans
    (layer_bounds (e d) (hn d)).1

lemma equivalence (hswap : H2) : H1 ↔ OMA.R_oeis_a111081_R1.H1 :=
  ⟨fun h => enough h hswap,fun h => necessary h hswap⟩

theorem main : H1 → H2 → OMA.R_oeis_a111081_R1.H1 := enough

end OMA.R_oeis_a111081_R1_H1_R1

