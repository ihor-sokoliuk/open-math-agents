import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R5_H2_R1

/-!
Credit: @ihor-sokoliuk
At a maximum cut of a four-regular graph a vertex of crossing degree
two can be flipped at zero cost. A second such flip gives a local
clique constraint, and exclusion of quadrilaterals bounds its size.
-/

open SimpleGraph Finset

namespace CutBudget

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {w : (V → Bool) → V → V → ℕ} {d : (V → Bool) → V → ℕ}

lemma flip (hw : ∀ c v x, w c v x = if G.Adj v x ∧ c v ≠ c x then 1 else 0)
    (hd : ∀ c v, d c v = ∑ x, w c v x)
    (hreg : ∀ v, G.degree v = 4) (c : V → Bool) (x : V) :
    ∃ b : V → Bool,
      (∑ v, d b v) + 4 * d c x = (∑ v, d c v) + 8 ∧
      d c x ≤ 4 ∧
      (∀ v, w c v x = 1 → d b v + 1 = d c v) ∧
      (∀ y, y ≠ x → ¬ G.Adj y x → d b y = d c y) ∧
      (∀ v y, v ≠ x → y ≠ x → w b v y = w c v y) := by
  classical
  let b := fun y => if y = x then !(c x) else c y
  have hs (a : V → Bool) (u v : V) : w a u v = w a v u := by
    simp only [hw, adj_comm, ne_comm]
  have hstay (v y : V) (hv : v ≠ x) (hy : y ≠ x) : w b v y = w c v y := by
    simp only [hw, b, if_neg hv, if_neg hy]
  have hcomp (v : V) : w b x v + w c x v = if G.Adj x v then 1 else 0 := by
    by_cases ha : G.Adj x v
    · have hv := ha.ne.symm
      simp only [hw, b, ha, true_and, if_neg hv]
      cases c x <;> cases c v <;> decide
    · simp [hw, ha]
  have hsum : d b x + d c x = 4 := by
    rw [hd, hd, ← sum_add_distrib]
    simp_rw [hcomp]
    simpa [SimpleGraph.degree, neighborFinset_eq_filter] using hreg x
  have hrow (v : V) (hv : v ≠ x) :
      d b v + w c x v = d c v + w b x v := by
    have hi : ∑ y ∈ univ.erase x, w b v y = ∑ y ∈ univ.erase x, w c v y := by
      exact sum_congr rfl (fun y hy => hstay v y hv (mem_erase.mp hy).1)
    rw [hd, hd, ← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ (w c v) (mem_univ x),
      hi, hs c x v, hs b x v]
    omega
  have hall (v : V) :
      d b v + w c x v + (if v = x then d c x else 0) =
      d c v + w b x v + (if v = x then d b x else 0) := by
    by_cases he : v = x
    · subst v
      simp [hw, add_comm]
    · simpa only [if_neg he, add_zero] using hrow v he
  refine ⟨b, ?_, by omega, ?_, ?_, hstay⟩
  · have h := sum_congr (s₁ := univ) rfl (fun v _ => hall v)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← hd] at h
    omega
  · intro v hv
    have ha : G.Adj v x := by
      by_contra hn
      simp [hw, hn] at hv
    have h := hrow v ha.ne
    rw [← hs c x v] at hv
    have hc := hcomp v
    rw [if_pos ha.symm] at hc
    omega
  · intro v hv hn
    have h := hrow v hv
    have hc := hcomp v
    rw [if_neg (fun hh => hn hh.symm)] at hc
    omega

lemma tie_card {c : V → Bool}
    (hw : ∀ v x, w c v x = if G.Adj v x ∧ c v ≠ c x then 1 else 0)
    (v : V) :
    (∑ x, if d c x = 2 then w c v x else 0) =
      (univ.filter (fun x => d c x = 2 ∧ w c v x = 1)).card := by
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : d c x = 2
  · by_cases he : G.Adj v x ∧ c v ≠ c x <;> simp [hw, hx, he]
  · simp [hx]

lemma incidence {c : V → Bool}
    (hw : ∀ v x, w c v x = if G.Adj v x ∧ c v ≠ c x then 1 else 0)
    (hd : ∀ v, d c v = ∑ x, w c v x)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hmin : ∀ v, 2 ≤ d c v ∧ d c v ≤ 4)
    (htie : ∀ v x, w c v x = 1 → d c x = 2 → 3 ≤ d c v)
    (hpair : ∀ v x y, d c v = 3 → w c v x = 1 → w c v y = 1 →
      d c x = 2 → d c y = 2 → x ≠ y → G.Adj x y)
    (v : V) : (∑ x, if d c x = 2 then w c v x else 0) + 4 ≤ 2 * d c v := by
  have hv := hmin v
  by_cases h2 : d c v = 2
  · have hz (x : V) : (if d c x = 2 then w c v x else 0) = 0 := by
      by_cases hx : d c x = 2
      · rw [if_pos hx]
        by_cases he : G.Adj v x ∧ c v ≠ c x
        · have := htie v x (by rw [hw, if_pos he]) hx
          omega
        · rw [hw, if_neg he]
      · rw [if_neg hx]
    simp [hz, h2]
  by_cases h3 : d c v = 3
  · let S := univ.filter (fun x => d c x = 2 ∧ w c v x = 1)
    have hsum : (∑ x, if d c x = 2 then w c v x else 0) = S.card := tie_card hw v
    have ha (x : V) (hx : x ∈ S) : G.Adj v x := by
      have h := (mem_filter.mp hx).2.2
      by_contra hno
      simp [hw, hno] at h
    have hp (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : G.Adj x y := by
      obtain ⟨hx2, hxw⟩ := (mem_filter.mp hx).2
      obtain ⟨hy2, hyw⟩ := (mem_filter.mp hy).2
      exact hpair v x y h3 hxw hyw hx2 hy2 hxy
    have hle : S.card ≤ 2 := by
      by_contra! h
      obtain ⟨x, y, z, hx, hy, hz', hxy, hxz, hyz⟩ := two_lt_card_iff.mp h
      exact (hc4 v x y z (ha x hx) (hp x y hx hy hxy) (hp y z hy hz' hyz)
        (ha z hz').symm).elim (ha y hy).ne hxz
    omega
  have hle : (∑ x, if d c x = 2 then w c v x else 0) ≤ d c v := by
    rw [hd]
    exact sum_le_sum fun x _ => by split <;> omega
  omega

/-- Among two tied neighbours of v, at most one can be adjacent to z. -/
lemma avoiding_tie {c : V → Bool}
    (hw : ∀ v x, w c v x = if G.Adj v x ∧ c v ≠ c x then 1 else 0)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (v z : V) (hvz : G.Adj v z)
    (h : (∑ x, if d c x = 2 then w c v x else 0) = 2) :
    ∃ x, d c x = 2 ∧ w c v x = 1 ∧ ¬ G.Adj z x := by
  rw [tie_card hw] at h
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (lt_of_lt_of_eq (by decide : 1 < 2) h.symm)
  obtain ⟨hx2,hxw⟩ := (mem_filter.mp hx).2
  obtain ⟨hy2,hyw⟩ := (mem_filter.mp hy).2
  by_cases hzx : G.Adj z x
  · refine ⟨y,hy2,hyw,?_⟩
    intro hzy
    have hvx : G.Adj v x := by by_contra hn; simp [hw, hn] at hxw
    have hvy : G.Adj v y := by by_contra hn; simp [hw, hn] at hyw
    exact (hc4 v x z y hvx hzx.symm hzy hvy.symm).elim hvz.ne hxy
  · exact ⟨x,hx2,hxw,hzx⟩

/-- A vertex of degree three with two crossing ties sends one unit to
its remaining crossing neighbour. Every receiver is outside this class. -/
lemma aggregate {c : V → Bool} {t : V → ℕ}
    (hs : ∀ v x, w c v x = w c x v)
    (hd : ∀ v, d c v = ∑ x, w c v x)
    (ht : ∀ v, t v = ∑ x, if d c x = 2 then w c v x else 0)
    (hmin : ∀ v, 2 ≤ d c v ∧ d c v ≤ 4)
    (hinc : ∀ v, t v + 4 ≤ 2 * d c v)
    (hw : ∀ v x, w c v x ≤ 1)
    (hsep : ∀ v y, w c v y = 1 → d c v = 3 → t v = 2 → d c y = 3 → t y ≠ 2) :
    28 * Fintype.card V ≤ 11 * ∑ v, d c v := by
  classical
  let tight := fun x => d c x = 3 ∧ t x = 2
  let send := fun v x => if tight x ∧ d c v ≠ 2 then w c v x else 0
  have hcount : (∑ v, t v) = ∑ x, if d c x = 2 then d c x else 0 := by
    simp_rw [ht]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro x _
    by_cases hx : d c x = 2
    · simp only [if_pos hx]
      rw [hd x]
      exact sum_congr rfl (fun v _ => hs v x)
    · simp [hx]
  have hcharge : (∑ v, ∑ x, send v x) = ∑ x, if tight x then 1 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro x _
    by_cases hx : tight x
    · rw [if_pos hx]
      have he : (∑ v, send v x) + t x = d c x := by
        rw [hd x, ht x, ← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        by_cases hv : d c v = 2
        · simp [send, hv]
        · simp [send, hv, hx, hs v x]
      unfold tight at hx
      omega
    · simp [send, hx]
  have hlocal (v : V) :
      28 + 3 * t v + (∑ x, send v x) ≤
        11 * d c v + 3 * (if d c v = 2 then d c v else 0) + (if tight v then 1 else 0) := by
    have hdeg := hmin v
    have hi := hinc v
    have hle : t v + (∑ x, send v x) ≤ d c v := by
      rw [hd v, ht v, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      unfold send tight
      split_ifs <;> omega
    by_cases h2 : d c v = 2
    · have hz : (∑ x, send v x) = 0 := by simp [send, h2]
      rw [if_pos h2]
      omega
    rw [if_neg h2]
    by_cases hh : tight v
    · have hz : (∑ x, send v x) = 0 := by
        apply sum_eq_zero
        intro x _
        unfold send
        split
        · rename_i hx
          have hno : w c v x ≠ 1 := fun h => hsep v x h hh.1 hh.2 hx.1.1 hx.1.2
          have := hw v x
          omega
        · rfl
      rw [if_pos hh]
      unfold tight at hh
      omega
    · rw [if_neg hh]
      unfold tight at hh
      omega
  have hu := sum_le_sum (s := univ) (fun v _ => hlocal v)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, hcount,
    hcharge] at hu
  omega

end CutBudget

open CutBudget

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5_H2_R1.H2 := by
  intro V G _ _ hreg hc4 w d t
  have hw : ∀ c v x, w c v x = if G.Adj v x ∧ c v ≠ c x then 1 else 0 :=
    fun _ _ _ => rfl
  have hd : ∀ c v, d c v = ∑ x, w c v x := fun _ _ => rfl
  have hmin (c : V → Bool) (hm : ∀ a, (∑ v, d a v) ≤ ∑ v, d c v)
      (x : V) : 2 ≤ d c x ∧ d c x ≤ 4 := by
    obtain ⟨b, hb, hu, _⟩ := CutBudget.flip hw hd hreg c x
    have := hm b
    omega
  have ha (c : V → Bool) (v x : V) (h : w c v x = 1) : G.Adj v x := by
    by_contra hn
    rw [hw, if_neg (fun hh => hn hh.1)] at h
    contradiction
  have htie (c : V → Bool) (hm : ∀ a, (∑ v, d a v) ≤ ∑ v, d c v)
      (v x : V) (hvx : w c v x = 1) (hx : d c x = 2) : 3 ≤ d c v := by
    obtain ⟨b, hb, _, hrow, _⟩ := CutBudget.flip hw hd hreg c x
    have he : (∑ v, d c v) = ∑ v, d b v := by omega
    have h := hmin b (fun a => (hm a).trans he.le) v
    have := hrow v hvx
    omega
  have hp (c : V → Bool) (hm : ∀ a, (∑ v, d a v) ≤ ∑ v, d c v) : ∀ v x y, d c v = 3 → w c v x = 1 → w c v y = 1 →
      d c x = 2 → d c y = 2 → x ≠ y → G.Adj x y := by
    intro v x y hv hvx hvy hx hy hxy
    by_contra h
    obtain ⟨b, hb, _, hrow, hst, hfix⟩ := CutBudget.flip hw hd hreg c x
    have he : (∑ v, d c v) = ∑ v, d b v := by omega
    have hy' : d b y = 2 := (hst y hxy.symm (fun h' => h h'.symm)).trans hy
    have hcross := (hfix v y (ha c v x hvx).ne hxy.symm).trans hvy
    have hlow := htie b (fun a => (hm a).trans he.le) v y hcross hy'
    have := hrow v hvx
    omega
  intro c hm
  have hi := incidence (hw c) (hd c) hc4 (hmin c hm) (htie c hm) (hp c hm)
  have hs : ∀ v x, w c v x = w c x v := by
    intro v x
    simp only [hw, adj_comm, ne_comm]
  have hsep : ∀ v y, w c v y = 1 → d c v = 3 → t c v = 2 → d c y = 3 → t c y ≠ 2 := by
    intro v z hvz hv htv hz htz
    have h := ha c v z hvz
    obtain ⟨x, hx, hvx, hzx⟩ := avoiding_tie (d := d) (hw c) hc4 v z h htv
    obtain ⟨y, hy, hzy, hvy⟩ := avoiding_tie (d := d) (hw c) hc4 z v h.symm htz
    have hneq : ∀ i j, d c i = 3 → d c j = 2 → i ≠ j := by
      rintro i j hi' hj rfl
      omega
    have hyx : ¬G.Adj y x := fun hxy =>
      (hc4 v x y z (ha c v x hvx) hxy.symm (ha c z y hzy).symm h.symm).elim
        (hneq v y hv hy) (hneq z x hz hx).symm
    obtain ⟨b, hb, _, hrow, hst, hfix⟩ := CutBudget.flip hw hd hreg c x
    have he : (∑ v, d c v) = ∑ v, d b v := by omega
    have hzn := hneq z x hz hx
    have hvn := hneq v x hv hx
    have hyn : y ≠ x := by intro heq; exact hzx (heq ▸ ha c z y hzy)
    have hzb := (hst z hzn hzx).trans hz
    have hyb := (hst y hyn hyx).trans hy
    have hvb : d b v = 2 := by have := hrow v hvx; omega
    have hzv' := (hfix z v hzn hvn).trans ((hs z v).trans hvz)
    have hzy' := (hfix z y hzn hyn).trans hzy
    exact hvy (hp b (fun a => (hm a).trans he.le) z v y hzb hzv' hzy' hvb hyb (hneq v y hv hy))
  have hle : ∀ v x, w c v x ≤ 1 := by
    intro v x
    rw [hw]
    split <;> omega
  exact ⟨hmin c hm, htie c hm, hp c hm, hi, hsep,
    aggregate (t := t c) hs (hd c) (fun _ => rfl) (hmin c hm) hi hle hsep⟩

