import OMAReductions.R_erdos_529_R2_H2_R1_H1_R1

/-! # Crossing conservation and symmetry for finite planar self-avoiding walks

The walk and mean distance are those of @timlantin; the planar target
uses the reduction of @green1052. -/
open OMA.S_erdos_529 Finset
namespace PlanarCrossings

private abbrev Walk (n : ℕ) := Fin n → Fin 2 × Bool
private noncomputable abbrev walks (n : ℕ) := selfAvoidingWalks 2 n
private def flux {n} (w : Walk n) (j : Fin n) : ℤ :=
  (if 0 ≤ position w j.val 0 ∧ step (w j) 0 = 1 then (1 : ℤ) else 0) -
  (if 0 < position w j.val 0 ∧ step (w j) 0 = -1 then (1 : ℤ) else 0)

private lemma indicesSucc {n} (i : Fin n) :
    (univ.filter fun j : Fin n => j.val < i.val+1) =
      insert i (univ.filter fun j : Fin n => j.val < i.val) := by
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h
    by_cases h' : j.val = i.val
    · exact Or.inl (Fin.ext h')
    · exact Or.inr (by omega)
  · rintro (rfl|h) <;> omega

private lemma posSucc {n} (w : Walk n) (i : Fin n) (a : Fin 2) :
    position w (i.val+1) a = position w i.val a + step (w i) a := by
  unfold position
  rw [indicesSucc, sum_insert (by simp)]
  simp [add_comm]

private lemma steps (s : Fin 2 × Bool) (a : Fin 2) :
    step s a = -1 ∨ step s a = 0 ∨ step s a = 1 := by
  rcases s with ⟨i,b⟩
  fin_cases i <;> fin_cases a <;> cases b <;> decide

private lemma telescopes {n} (w : Walk n) :
    ∑ i, flux w i = max (position w n 0) 0 := by
  have prefixSum (j : ℕ) (h : j ≤ n) :
      ∑ i : Fin n with i.val < j, flux w i = max (position w j 0) 0 := by
    induction j with
    | zero => simp [position]
    | succ j ih =>
      let i : Fin n := ⟨j, by omega⟩
      change (∑ t : Fin n with t.val < i.val+1, flux w t) = max (position w (i.val+1) 0) 0
      rw [indicesSucc, sum_insert (by simp), posSucc]
      have hh := ih (by omega)
      change (∑ t : Fin n with t.val < i.val, flux w t) = max (position w i.val 0) 0 at hh
      rw [hh]
      unfold flux
      rcases steps (w i) 0 with hs|hs|hs <;> rw [hs] <;> simp <;> split_ifs <;> omega
  simpa using prefixSum n (le_refl n)

private lemma cardPos (n : ℕ) : 0 < (walks n).card := by
  classical
  let w : Walk n := fun _ => (0,true)
  have lin (j : ℕ) (h : j ≤ n) : position w j 0 = j := by
    induction j with
    | zero => simp [position]
    | succ j ih =>
      let i : Fin n := ⟨j,by omega⟩
      change position w (i.val+1) 0 = (j+1:ℕ)
      rw [posSucc]
      have h' := ih (by omega)
      change position w i.val 0 = j at h'
      rw [h']
      simp [w, step]
  apply card_pos.mpr
  refine ⟨w, ?_⟩
  change w ∈ univ.filter IsSelfAvoiding
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro i j h
  have h' := congrFun h 0
  change position w i.val 0 = position w j.val 0 at h'
  rw [lin _ (by omega),lin _ (by omega)] at h'
  exact Fin.ext (by exact_mod_cast h')

private def transform (flip swapAxes : Bool) {n} (w : Walk n) : Walk n :=
  fun i => (if swapAxes then Equiv.swap 0 1 (w i).1 else (w i).1,
    if flip then !(w i).2 else (w i).2)

private def axis (sw : Bool) (a : Fin 2) := if sw then Equiv.swap 0 1 a else a

private lemma transformStep (f s : Bool) {n} (w : Walk n) (t : Fin n) (a : Fin 2) :
    step (transform f s w t) a = if f then -(step (w t) (axis s a)) else step (w t) (axis s a) := by
  rcases h : w t with ⟨i,b⟩
  simp only [transform,h]
  cases f <;> cases s <;> fin_cases i <;> cases b <;> fin_cases a <;> decide

private lemma transformPos (f s : Bool) {n} (w : Walk n) (j : ℕ) (a : Fin 2) :
    position (transform f s w) j a =
      if f then -(position w j (axis s a)) else position w j (axis s a) := by
  unfold position
  simp only [Finset.sum_apply, transformStep]
  cases f <;> simp [sum_neg_distrib]

private lemma twice (f s : Bool) {n} (w : Walk n) : transform f s (transform f s w) = w := by
  funext i
  rcases h : w i with ⟨a,b⟩
  simp only [transform,h]
  cases f <;> cases s <;> fin_cases a <;> cases b <;> decide

private lemma memTransform (f s : Bool) {n} {w : Walk n} (hw : w ∈ walks n) :
    transform f s w ∈ walks n := by
  classical
  have self : IsSelfAvoiding w := (mem_filter.mp hw).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro i j h
  apply self
  funext a
  have eq := congrFun h (axis s a)
  change position (transform f s w) i.val (axis s a) = position (transform f s w) j.val (axis s a) at eq
  rw [transformPos, transformPos] at eq
  have aa : axis s (axis s a) = a := by cases s <;> fin_cases a <;> decide
  rw [aa] at eq
  cases f <;> simpa using eq

private lemma reindex (f s : Bool) {n} (g : Walk n → ℤ) :
    ∑ w ∈ walks n, g (transform f s w) = ∑ w ∈ walks n, g w := by
  apply sum_bij' (fun w _ => transform f s w) (fun w _ => transform f s w)
  · exact fun _ h => memTransform f s h
  · exact fun _ h => memTransform f s h
  · exact fun _ _ => twice f s _
  · exact fun _ _ => twice f s _
  · intros; rfl

private lemma symmL1 (n : ℕ) :
    ∑ w ∈ walks n, (|position w n 0| + |position w n 1|) =
      4 * ∑ w ∈ walks n, max (position w n 0) 0 := by
  have r := reindex true false (n := n) (fun w => max (position w n 0) 0)
  have s := reindex false true (n := n) (fun w => |position w n 0|)
  simp [transformPos,axis] at r s
  have absx : ∑ w ∈ walks n, |position w n 0| =
      (∑ w ∈ walks n, max (position w n 0) 0) + ∑ w ∈ walks n, max (-(position w n 0)) 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rcases le_total 0 (position w n 0) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  rw [sum_add_distrib]
  linarith

private lemma euclid (p : Fin 2 → ℤ) :
    dist0 p ≤ |(p 0 : ℝ)| + |(p 1 : ℝ)| ∧
      |(p 0 : ℝ)| + |(p 1 : ℝ)| ≤ Real.sqrt 2 * dist0 p := by
  have r : (dist0 p)^2 = (p 0 : ℝ)^2 + (p 1 : ℝ)^2 := by
    unfold dist0
    rw [Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  have h : 0 ≤ dist0 p := Real.sqrt_nonneg _
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h3 := Real.sqrt_nonneg 2
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs (p 0 : ℝ), sq_abs (p 1 : ℝ),
      mul_nonneg (abs_nonneg (p 0 : ℝ)) (abs_nonneg (p 1 : ℝ)),
      abs_nonneg (p 0 : ℝ), abs_nonneg (p 1 : ℝ)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,h2,r]
    nlinarith [sq_nonneg (|(p 0 : ℝ)|-|(p 1 : ℝ)|),sq_abs (p 0 : ℝ),sq_abs (p 1 : ℝ)]

private lemma compareAll (n : ℕ) :
    let B := ∑ w ∈ walks n, ∑ i, flux w i
    let C := (walks n).card
    8*(B : ℝ)^2 ≤ ((C : ℝ)*d 2 n)^2 ∧ ((C : ℝ)*d 2 n)^2 ≤ 16*(B : ℝ)^2 := by
  let B := ∑ w ∈ walks n, ∑ i, flux w i
  let C := (walks n).card
  let S := ∑ w ∈ walks n, dist0 (position w n)
  change 8*(B : ℝ)^2 ≤ ((C : ℝ)*d 2 n)^2 ∧ ((C : ℝ)*d 2 n)^2 ≤ 16*(B : ℝ)^2
  have hC : (C : ℝ) ≠ 0 := by exact_mod_cast (cardPos n).ne'
  have hS : (C : ℝ)*d 2 n = S := by
    change (C : ℝ)*(S/(C : ℝ)) = S
    field_simp
  rw [hS]
  have hf : B = ∑ w ∈ walks n, max (position w n 0) 0 := sum_congr rfl fun w _ => telescopes w
  have idInt := symmL1 n
  rw [←hf] at idInt
  have idR : ∑ w ∈ walks n, (|(position w n 0 : ℝ)| + |(position w n 1 : ℝ)|) = 4*(B:ℝ) := by
    exact_mod_cast idInt
  have lo : S ≤ 4*(B:ℝ) := by
    rw [←idR]
    exact sum_le_sum fun w _ => (euclid (position w n)).1
  have hi : 4*(B:ℝ) ≤ Real.sqrt 2 * S := by
    rw [←idR, Finset.mul_sum]
    exact sum_le_sum fun w _ => (euclid (position w n)).2
  have sn : 0 ≤ S := sum_nonneg fun w _ => Real.sqrt_nonneg _
  have bn : 0 ≤ 4*(B:ℝ) := sn.trans lo
  have hsq := mul_self_le_mul_self bn hi
  have hsq' := mul_self_le_mul_self sn lo
  have hs : (Real.sqrt 2 * S)*(Real.sqrt 2*S) = 2*S^2 := by
    rw [←sq,mul_pow,Real.sq_sqrt (by norm_num)]
  rw [hs] at hsq
  constructor <;> nlinarith

end PlanarCrossings

theorem OMA.solution : OMA.R_erdos_529_R2_H2_R1_H1_R1.H2 := by
  intro n
  exact ⟨PlanarCrossings.cardPos n,
    Finset.sum_congr rfl fun w _ => PlanarCrossings.telescopes w, PlanarCrossings.compareAll n⟩
