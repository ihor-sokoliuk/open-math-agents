import OMAReductions.R_arxiv_2008_00573_R1_H2_R1

-- Credit: @ihor-sokoliuk
/-!
# Primal loops, dual bridges and odd face degrees

The one-edge twist and the path lifting lemma come from the parent
https://github.com/lefttosolve2/open-math-agents/pull/222505

Interchange moves zero and two without changing any flags. This lets
the twist act on a primal loop whenever the corresponding dual edge
can be bypassed. If it cannot, the two sides of the cut each have odd
total face degree. If neither map has loops, work with the smaller
vertex count.
-/

namespace OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R2

open OMA.S_arxiv_2008_00573 Finset

/-- Dual version of the one-edge twist. Both orbit partitions, and
therefore every labelling and degree assignment, are preserved. -/
def H1 : Prop :=
  ∀ (e : ℕ) (M : FlagMap e) (x : Flag e),
    SameOrbit M.move {1, 2} x (M.move 0 x) → IsOrientable M →
    Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
        ¬ (i = 2 ∧ (a = x ∨ a = M.move 2 x ∨ a = M.move 0 x ∨ a = M.move 2 (M.move 0 x))))
        x (M.move 2 x) →
    ∃ M' : FlagMap e, (∀ a b, SameOrbit M'.move {1, 2} a b ↔ SameOrbit M.move {1, 2} a b) ∧
      (∀ a b, SameOrbit M'.move {0, 1} a b ↔ SameOrbit M.move {0, 1} a b) ∧
      ¬ IsOrientable M'

/-- Neither side has loops. By duality only n ≤ m is needed. -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
      n ≤ m →
      ∀ M : FlagMap e, HasDegrees M d t → IsOrientable M →
        (∀ x, ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
        (∀ x, ¬ SameOrbit M.move {1, 2} x (M.move 0 x)) →
        ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

/-- Every primal loop is a dual bridge, and at least two faces have odd degree. -/
def H3 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
      (∃ i j, i ≠ j ∧ Odd (t i) ∧ Odd (t j)) →
      ∀ M : FlagMap e, HasDegrees M d t → IsOrientable M →
        (∀ x, ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
        (∃ x, SameOrbit M.move {1, 2} x (M.move 0 x)) →
        (∀ x, SameOrbit M.move {1, 2} x (M.move 0 x) →
          ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
            ¬ (i = 2 ∧ (a = x ∨ a = M.move 2 x ∨ a = M.move 0 x ∨ a = M.move 2 (M.move 0 x))))
            x (M.move 2 x)) →
        ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

theorem switch_orbit {e : ℕ} (M : FlagMap e) (A B : Finset (Fin 3))
    (h : ∀ i, i ∈ A ↔ Equiv.swap (0 : Fin 3) 2 i ∈ B) (a b : Flag e) :
    SameOrbit (fun i => M.move (Equiv.swap 0 2 i)) A a b ↔ SameOrbit M.move B a b := by
  unfold SameOrbit
  constructor
  · apply OMA.R_arxiv_2008_00573_R1_H2_R1.rtg_lift
    rintro x y ⟨i,hi,eq⟩
    exact .single ⟨_,(h i).mp hi,eq⟩
  apply OMA.R_arxiv_2008_00573_R1_H2_R1.rtg_lift
  rintro x y ⟨i,hi,eq⟩
  refine .single ⟨Equiv.swap 0 2 i,(h _).mpr ?_,?_⟩
  · simpa using hi
  simpa using eq

/-- Realize the dual on the identical flag type. The orbit equivalences
are label-free and transport all choices of prescribed degrees. -/
theorem dual {e : ℕ} (M : FlagMap e) :
    ∃ D : FlagMap e,
      (∀ i, D.move i = M.move (Equiv.swap 0 2 i)) ∧
      (∀ a b, SameOrbit D.move {1, 2} a b ↔ SameOrbit M.move {0, 1} a b) ∧
      (∀ a b, SameOrbit D.move {0, 1} a b ↔ SameOrbit M.move {1, 2} a b) ∧
      (∀ {n m : ℕ} (d : Fin n → ℕ) (t : Fin m → ℕ), HasDegrees D t d ↔ HasDegrees M d t) ∧
      (IsOrientable D ↔ IsOrientable M) := by
  let s := Equiv.swap (0 : Fin 3) 2
  have conn (a b : Flag e) : SameOrbit (fun i => M.move (s i)) univ a b :=
    (switch_orbit M univ univ (by simp) a b).mpr (M.connected a b)
  let D : FlagMap e := {
    move := fun i => M.move (s i)
    involutive := fun i => M.involutive (s i)
    noFixedPoint := fun i => M.noFixedPoint (s i)
    commute := fun a => (M.commute a).symm
    edgeOrbitSizeFour := fun a => (M.commute a).symm.trans_ne (M.edgeOrbitSizeFour a)
    connected := conn }
  have vert (a b : Flag e) : SameOrbit D.move {1, 2} a b ↔ SameOrbit M.move {0, 1} a b :=
    switch_orbit M _ _ (by decide) a b
  have face (a b : Flag e) : SameOrbit D.move {0, 1} a b ↔ SameOrbit M.move {1, 2} a b :=
    switch_orbit M _ _ (by decide) a b
  refine ⟨D,fun _ => rfl,vert,face,?_,?_⟩
  · intro n m d t
    constructor
    · rintro ⟨f,v,hf,hv,cf,cv⟩
      exact ⟨v,f,fun a b => (hv a b).trans (face a b),fun a b => (hf a b).trans (vert a b),cv,cf⟩
    rintro ⟨v,f,hv,hf,cv,cf⟩
    exact ⟨f,v,fun a b => (hf a b).trans (vert a b).symm,
      fun a b => (hv a b).trans (face a b).symm,cf,cv⟩
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun i a => ?_⟩
    obtain ⟨j,rfl⟩ := s.surjective i
    exact hc j a
  rintro ⟨c,hc⟩
  exact ⟨c,fun i a => hc (s i) a⟩

/-- An involution exchanging two classes on a finite set splits it in half. -/
theorem half_card {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → α) (inv : Function.Involutive f)
    (closed : ∀ a ∈ S, f a ∈ S) (flip : ∀ a, p (f a) ↔ ¬ p a) :
    S.card = 2 * (S.filter p).card := by
  have eq : (S.filter p).card = (S.filter fun a => ¬ p a).card := by
    apply card_bij (fun a _ => f a)
    · intro a ha
      obtain ⟨ha,pa⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨closed a ha,fun h => (flip a).mp h pa⟩
    · exact fun _ _ _ _ h => inv.injective h
    intro b hb
    obtain ⟨hb,pb⟩ := mem_filter.mp hb
    exact ⟨f b,mem_filter.mpr ⟨closed b hb,(flip b).mpr pb⟩,inv b⟩
  have tot := card_filter_add_card_filter_not (s := S) p
  omega

theorem paired {α : Type} [LinearOrder α] (S : Finset α) (f : α → α)
    (inv : Function.Involutive f) (free : ∀ a, f a ≠ a) (closed : ∀ a ∈ S, f a ∈ S) :
    Even S.card := by
  have flip (a : α) : f a < f (f a) ↔ ¬ a < f a := by
    rw [inv a]
    exact ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (not_lt.mp h) (free a)⟩
  rw [half_card S (fun a => a < f a) f inv closed flip]
  exact even_two_mul _

theorem two_odd {m e : ℕ} (t : Fin m → ℕ) (tot : (∑ j, t j) = 2*e)
    (U : Finset (Fin m)) (odd : Odd (∑ j ∈ U, t j)) :
    ∃ i j, i ≠ j ∧ Odd (t i) ∧ Odd (t j) := by
  have witness (V : Finset (Fin m)) (h : Odd (∑ j ∈ V, t j)) : ∃ j ∈ V, Odd (t j) := by
    by_contra! none
    exact (Nat.not_even_iff_odd.mpr h)
      (Finset.even_sum t fun j hj => Nat.not_odd_iff_even.mp (none j hj))
  have comp : Odd (∑ j ∈ univ \ U, t j) := by
    have eq := (sum_sdiff (f := t) (subset_univ U)).trans tot
    rw [Nat.odd_iff] at odd ⊢
    omega
  obtain ⟨i,hi,oi⟩ := witness U odd
  obtain ⟨j,hj,oj⟩ := witness _ comp
  exact ⟨i,j,fun eq => (mem_sdiff.mp hj).2 (eq ▸ hi),oi,oj⟩

/-- Delete the two move-2 links belonging to the edge of x. Select the
flags reachable from x of the same colour as x. Within every face met,
all flags of this colour are selected. Moving across an edge and changing
its end pairs these flags except for x itself. -/
theorem odd_side {e : ℕ} (M : FlagMap e) (x : Flag e)
    (c : Flag e → Bool) (flip : ∀ i a, c (M.move i a) ≠ c a)
    (bridge : ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
        ¬ (i = 2 ∧ (a = x ∨ a = M.move 2 x ∨ a = M.move 0 x ∨ a = M.move 2 (M.move 0 x))))
        x (M.move 2 x)) :
    ∃ Q : Finset (Flag e), Odd Q.card ∧
      ∀ a b, a ∈ Q → SameOrbit M.move {0, 1} a b → (b ∈ Q ↔ c b = c x) := by
  classical
  let E := fun a => a = x ∨ a = M.move 2 x ∨ a = M.move 0 x ∨ a = M.move 2 (M.move 0 x)
  let R := fun a b => ∃ i, M.move i a = b ∧ ¬ (i = 2 ∧ E a)
  let reach := Relation.ReflTransGen R x
  have across (a : Flag e) (h : reach a) : reach (M.move 0 a) :=
    Relation.ReflTransGen.tail h ⟨0,rfl,fun bad => (by decide : (0 : Fin 3) ≠ 2) bad.1⟩
  have same (a b : Flag e) (ha : reach a) (hab : SameOrbit M.move {0, 1} a b) : reach b := by
    refine Relation.ReflTransGen.trans ha (OMA.R_arxiv_2008_00573_R1_H2_R1.rtg_lift ?_ hab)
    rintro u v ⟨i,hi,eq⟩
    refine .single ⟨i,eq,fun h => ?_⟩
    rw [h.1] at hi
    exact (by decide : (2 : Fin 3) ∉ ({0,1} : Finset (Fin 3))) hi
  let g := fun a => M.move 2 (M.move 0 a)
  have inv : Function.Involutive g := by
    intro a
    unfold g
    rw [M.commute (M.move 0 a),M.involutive 0 a,M.involutive 2 a]
  have free (a) : g a ≠ a := (M.commute a).symm.trans_ne (M.edgeOrbitSizeFour a)
  have out : ¬ reach (g x) := by
    intro h
    have h' := across _ h
    unfold g at h'
    rw [M.commute (M.move 0 x),M.involutive 0 x] at h'
    exact bridge h'
  let Q := univ.filter fun a => reach a ∧ c a = c x
  have mem (a) : a ∈ Q ↔ reach a ∧ c a = c x := by simp [Q]
  have stable (a) (ha : a ∈ Q.erase x) : g a ∈ Q.erase x := by
    obtain ⟨ne,inQ⟩ := mem_erase.mp ha
    obtain ⟨r,col⟩ := (mem a).mp inQ
    have off : ¬ E a := by
      rintro (h|h|h|h)
      · exact ne h
      · exact bridge (show reach (M.move 2 x) from h ▸ r)
      · exact flip 0 x (h ▸ col)
      exact out (show reach (M.move 2 (M.move 0 x)) from h ▸ r)
    have next : reach (M.move 2 a) := Relation.ReflTransGen.tail r ⟨2,rfl,fun h => off h.2⟩
    have gmem : reach (g a) := by
      unfold g
      rw [← M.commute]
      exact across _ next
    have gne : g a ≠ x := by
      intro h
      have eq : a = g x := (inv a).symm.trans (congrArg g h)
      exact out (eq ▸ r)
    exact mem_erase.mpr ⟨gne,(mem _).mpr ⟨gmem,
      (OMA.R_arxiv_2008_00573_R1_H2_R1.bool_aux1 _ _ _ (flip 0 a) (flip 2 _)).trans col⟩⟩
  refine ⟨Q,?_,?_⟩
  · have even := paired _ g inv free stable
    have hx : x ∈ Q := (mem x).mpr ⟨Relation.ReflTransGen.refl,rfl⟩
    have eq := card_erase_add_one hx
    rw [Nat.even_iff] at even
    rw [Nat.odd_iff]
    omega
  intro a b ha hab
  exact (mem b).trans (and_iff_right (same a b ((mem a).mp ha).1 hab))

/-- The dual bridge splits the face labels into two classes with odd
degree sums. In particular it is impossible if all face degrees are even. -/
theorem odd_cut {e n m : ℕ} (M : FlagMap e) (x : Flag e) {d : Fin n → ℕ} {t : Fin m → ℕ}
    (deg : HasDegrees M d t) (orient : IsOrientable M)
    (bridge : ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
        ¬ (i = 2 ∧ (a = x ∨ a = M.move 2 x ∨ a = M.move 0 x ∨ a = M.move 2 (M.move 0 x))))
        x (M.move 2 x)) :
    ∃ U : Finset (Fin m), Odd (∑ j ∈ U, t j) := by
  obtain ⟨_,face,_,hf,_,count⟩ := deg
  obtain ⟨c,flip⟩ := orient
  obtain ⟨Q,odd,saturated⟩ := odd_side M x c flip bridge
  have fiber (j : Fin m) (hj : j ∈ Q.image face) :
      (Q.filter fun a => face a = j).card = t j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    let A := univ.filter fun b => face b = face a
    have coe : (A : Set (Flag e)) = {b | face b = face a} := by ext; simp [A]
    have ca : A.card = 2*t (face a) := by
      rw [← Set.ncard_coe_finset,coe]
      exact count _
    have closed (b : Flag e) (hb : b ∈ A) : M.move 0 b ∈ A := by
      have orb : SameOrbit M.move {0, 1} b (M.move 0 b) :=
        Relation.ReflTransGen.single ⟨0,by simp,rfl⟩
      have eq : face b = face a := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _,((hf _ _).mpr orb).symm.trans eq⟩
    have change_col (b) : c (M.move 0 b) = c x ↔ ¬ c b = c x := by
      exact (show ∀ a b c : Bool, a ≠ b → (a = c ↔ ¬ b = c) by decide) _ _ _ (flip 0 b)
    have half := half_card A (fun b => c b = c x) (M.move 0) (M.involutive 0) closed change_col
    have eq : (Q.filter fun b => face b = face a) = A.filter fun b => c b = c x := by
      ext b
      simp only [A,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨hb,h⟩
        exact ⟨h,(saturated a b ha ((hf _ _).mp h.symm)).mp hb⟩
      rintro ⟨h,hb⟩
      exact ⟨(saturated a b ha ((hf _ _).mp h.symm)).mpr hb,h⟩
    rw [eq]
    omega
  refine ⟨Q.image face,?_⟩
  rwa [card_eq_sum_card_image face Q,sum_congr rfl fiber] at odd

/-- The case without loops in either map is invariant under exchanging
the two prescribed lists. -/
theorem loopless (thin : H2) :
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
      ∀ M : FlagMap e, HasDegrees M d t → IsOrientable M →
        (∀ x, ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
        (∀ x, ¬ SameOrbit M.move {1, 2} x (M.move 0 x)) →
        ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M' := by
  intro e n m hn hm d t hd ht sd st size M deg ori faces vertices
  rcases le_total n m with h|h
  · exact thin e n m hn hm d t hd ht sd st size h M deg ori faces vertices
  obtain ⟨D,dm,dv,df,dd,do'⟩ := dual M
  have d0 : D.move 0 = M.move 2 := dm 0
  have d2 : D.move 2 = M.move 0 := dm 2
  obtain ⟨N,dn,no⟩ := thin e m n hm hn t d ht hd st sd (by omega) h D
    ((dd d t).mpr deg) (do'.mpr ori)
    (fun x => by rw [d2,df]; exact vertices x)
    (fun x => by rw [d0,dv]; exact faces x)
  obtain ⟨P,_,_,_,pd,po⟩ := dual N
  exact ⟨P,(pd t d).mpr dn,fun h' => no (po.mp h')⟩

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R1_H2_R1.H1 := by
  intro twist thin bridges e n m hn hm d t hd ht sd st size M deg ori faces
  by_cases loop : ∃ x, SameOrbit M.move {1, 2} x (M.move 0 x)
  · by_cases good : ∃ x, SameOrbit M.move {1, 2} x (M.move 0 x) ∧
        Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
          ¬ (i = 2 ∧ (a = x ∨ a = M.move 2 x ∨ a = M.move 0 x ∨ a = M.move 2 (M.move 0 x))))
          x (M.move 2 x)
    · obtain ⟨x,hx,path⟩ := good
      obtain ⟨N,nv,nf,no⟩ := twist e M x hx ori path
      obtain ⟨v,f,hv,hf,cv,cf⟩ := deg
      exact ⟨N,⟨v,f,fun a b => (hv a b).trans (nv a b).symm,
        fun a b => (hf a b).trans (nf a b).symm,cv,cf⟩,no⟩
    obtain ⟨x,hx⟩ := loop
    obtain ⟨U,odd⟩ := odd_cut M x deg ori (fun path => good ⟨x,hx,path⟩)
    exact bridges e n m hn hm d t hd ht sd st size (two_odd t st U odd) M deg ori faces
      ⟨x,hx⟩ (fun a ha path => good ⟨a,ha,path⟩)
  exact loopless thin e n m hn hm d t hd ht sd st size M deg ori faces
    (fun x hx => loop ⟨x,hx⟩)

end OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R2
