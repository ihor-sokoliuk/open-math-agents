import OMAReductions.R_mo_316709_R2

/-!
# Sun's disjoint-coset problem via normal subgroups

For each proper nontrivial normal N, a minimal finite counterexample
must project to a family having an overlapping pair but no common point.
Every overlapping pair has noncoprime relative indices in N. Furthermore
the projected indices cannot be pairwise coprime. These restrictions
hold simultaneously for all N and do not require any of the H i to
contain N or to be normal.

Credit: @ihor-sokoliuk
-/

namespace OMA.R_mo_316709_R2_H2_R2

open scoped Pointwise

/-- The residual case has a nontrivial gcd on both sides of every
proper nontrivial normal subgroup. The relative-index obstruction can
be witnessed by two cosets meeting the very same fiber. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (k : ℕ), 2 < k →
    ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
      Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ →
        (¬ ∃ g : G, ∀ i, g ∈ a i • (↑(H i ⊔ N) : Set G)) ∧
        (∃ i j : Fin k, i ≠ j ∧ ∃ p : ℕ, p.Prime ∧ p < k ∧ p ∣ N.index ∧
          p ∣ (H i ⊔ N).index ∧ p ∣ (H j ⊔ N).index) ∧
        ∃ i j : Fin k, i ≠ j ∧ ∃ p : ℕ, p.Prime ∧ p < k ∧ p ∣ Nat.card N ∧
          p ∣ (H i).relIndex N ∧ p ∣ (H j).relIndex N ∧
          ∃ g : G, g ∈ a i • (↑(H i ⊔ N) : Set G) ∧ g ∈ a j • (↑(H j ⊔ N) : Set G)) →
      ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index

/-- Simultaneous Chinese remainder theorem for arbitrary left cosets
of subgroups of pairwise coprime index. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (I : Type) [Fintype I]
    (H : I → Subgroup G) (a : I → G),
    Pairwise (fun i j => Nat.Coprime (H i).index (H j).index) →
    ∃ g : G, ∀ i, g ∈ a i • (H i : Set G)

variable {G : Type} [Group G]

lemma fiber_coset (N : Subgroup G) [N.Normal] (H : Subgroup G) (a g : G)
    (hg : g ∈ a • (↑(H ⊔ N) : Set G)) :
    ∃ b : N, ∀ x : N, x ∈ b • (H.subgroupOf N : Set N) → g*x.val ∈ a • (H : Set G) := by
  rw [mem_leftCoset_iff,SetLike.mem_coe,Subgroup.mem_sup_of_normal_right] at hg
  obtain ⟨u,hu,v,hv,he⟩ := hg
  refine ⟨(⟨v,hv⟩ : N)⁻¹,?_⟩
  intro x hx
  rw [mem_leftCoset_iff, inv_inv] at hx
  have hvx : v*x.val ∈ H := hx
  rw [mem_leftCoset_iff,SetLike.mem_coe,← mul_assoc,← he,mul_assoc]
  exact H.mul_mem hu hvx

lemma quotient_mem (N : Subgroup G) [N.Normal] (H : Subgroup G) (a g : G) :
    QuotientGroup.mk' N g ∈ QuotientGroup.mk' N a •
      (H.map (QuotientGroup.mk' N) : Set (G ⧸ N)) ↔
    g ∈ a • (↑(H ⊔ N) : Set G) := by
  rw [mem_leftCoset_iff, SetLike.mem_coe, mem_leftCoset_iff, SetLike.mem_coe,
    ← map_inv, ← map_mul, ← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']

lemma lift_gcd {A B a b k : ℕ} (ha : a ∣ A) (hb : b ∣ B) (hp : 0 < A)
    (h : k ≤ Nat.gcd a b) : k ≤ Nat.gcd A B :=
  h.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left B hp)
    (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans ha) ((Nat.gcd_dvd_right _ _).trans hb)))

variable [Finite G]

lemma relative_factor (H N : Subgroup G) [N.Normal] :
    H.relIndex N * (H ⊔ N).index = H.index := by
  have hN : N.relIndex H * (H ⊔ N).index = N.index := by
    rw [← Subgroup.relIndex_sup_right H N]
    exact Subgroup.relIndex_mul_index le_sup_right
  have h1 : (H ⊓ N).index = H.relIndex N * N.index := by
    rw [← Subgroup.relIndex_mul_index (show H ⊓ N ≤ N from inf_le_right),
      Subgroup.inf_relIndex_right]
  have h2 : (H ⊓ N).index = N.relIndex H * H.index := by
    rw [← Subgroup.relIndex_mul_index (show H ⊓ N ≤ H from inf_le_left),
      Subgroup.inf_relIndex_left]
  have hne : N.relIndex H ≠ 0 := (N.subgroupOf H).index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne)
  rw [← h2,h1,← hN]
  ring

lemma overlap_obstruction (crt : H2) (N : Subgroup G) [N.Normal]
    (A B : Subgroup G) (a b g : G)
    (hdis : Disjoint (a • (A : Set G)) (b • (B : Set G)))
    (ha : g ∈ a • (↑(A ⊔ N) : Set G)) (hb : g ∈ b • (↑(B ⊔ N) : Set G)) :
    ¬ Nat.Coprime (A.relIndex N) (B.relIndex N) := by
  intro hc
  obtain ⟨u,hu⟩ := fiber_coset N A a g ha
  obtain ⟨v,hv⟩ := fiber_coset N B b g hb
  let K := fun i : Bool => if i then A.subgroupOf N else B.subgroupOf N
  let c := fun i : Bool => if i then u else v
  obtain ⟨x,hx⟩ := crt N Bool K c (by
    intro i j hij
    cases i <;> cases j
    · contradiction
    · exact hc.symm
    · exact hc
    · contradiction)
  exact Set.disjoint_left.mp hdis (hu x (hx true)) (hv x (hx false))

omit [Finite G] in
lemma fiber_disjoint {k : ℕ} {H : Fin k → Subgroup G} {a : Fin k → G}
    (hdis : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))))
    (N : Subgroup G) [N.Normal] (g : G) (hg : ∀ i, g ∈ a i • (↑(H i ⊔ N) : Set G)) :
    ∃ b : Fin k → N, Pairwise (fun i j =>
      Disjoint (b i • ((H i).subgroupOf N : Set N)) (b j • ((H j).subgroupOf N : Set N))) := by
  choose b hb using fun i => fiber_coset N (H i) (a i) g (hg i)
  refine ⟨b,?_⟩
  intro i j hij
  exact Set.disjoint_left.mpr fun {x} hx hy =>
    Set.disjoint_left.mp (hdis hij) (hb i x hx) (hb j x hy)


lemma small_prime {a b A B k : ℕ} (ha : a ∣ A) (hb : b ∣ B) (hp : 0 < A)
    (hc : ¬ Nat.Coprime a b) (hlt : Nat.gcd A B < k) :
    ∃ p : ℕ, p.Prime ∧ p < k ∧ p ∣ a ∧ p ∣ b := by
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd a b ≠ 1 from hc)
  have hpa := hd.trans (Nat.gcd_dvd_left a b)
  have hpb := hd.trans (Nat.gcd_dvd_right a b)
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left B hp)
    (Nat.dvd_gcd (hpa.trans ha) (hpb.trans hb))
  exact ⟨p,hp',hle.trans_lt hlt,hpa,hpb⟩

lemma finite_bound (h₁ : H1) (crt : H2) (m : ℕ) :
    ∀ (F : Type) [Group F] [Finite F], Nat.card F ≤ m →
      ∀ k : ℕ, 2 < k → ∀ (H : Fin k → Subgroup F) (a : Fin k → F),
      Pairwise (fun i j => Disjoint (a i • (H i : Set F)) (a j • (H j : Set F))) →
      ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  induction m with
  | zero =>
    intro F _ _ h
    exact False.elim ((Nat.card_pos (α := F)).not_ge h)
  | succ m ih =>
    intro F _ _ hF k hk H a hdis
    by_contra hbad
    have hlt (i j : Fin k) (hij : i ≠ j) : Nat.gcd (H i).index (H j).index < k := by
      apply lt_of_not_ge
      intro h
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hbad ⟨i,j,hlt,h⟩
      · exact hbad ⟨j,i,hgt,by rwa [Nat.gcd_comm]⟩
    have hpos (i : Fin k) : 0 < (H i).index :=
      Nat.pos_of_ne_zero (H i).index_ne_zero_of_finite
    apply hbad
    apply h₁ F k hk H a hdis
    intro N hnormal hbot htop
    have hNI : 1 < N.index := by
      have hne := N.index_ne_zero_of_finite
      have hne' : N.index ≠ 1 := mt Subgroup.index_eq_one.mp htop
      omega
    have hNC : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hbot
    have hsub : Nat.card N ≤ m := by
      rw [← N.card_mul_index] at hF
      have := lt_mul_of_one_lt_right (by omega : 0 < Nat.card N) hNI
      omega
    have hquo : Nat.card (F ⧸ N) ≤ m := by
      rw [← N.index_mul_card] at hF
      have := lt_mul_of_one_lt_right (by omega : 0 < N.index) hNC
      change N.index ≤ m
      omega
    have hdiv (i) : (H i).relIndex N ∣ (H i).index :=
      ⟨(H i ⊔ N).index,(relative_factor (H i) N).symm⟩
    have hno : ¬ ∃ g : F, ∀ i, g ∈ a i • (↑(H i ⊔ N) : Set F) := by
      rintro ⟨g,hg⟩
      obtain ⟨b,hb⟩ := fiber_disjoint hdis N g hg
      obtain ⟨i,j,hij,hgcd⟩ :=
        ih N hsub k hk (fun i => (H i).subgroupOf N) b hb
      exact hbad ⟨i,j,hij,lift_gcd (hdiv i) (hdiv j) (hpos i) hgcd⟩
    refine ⟨hno,?_,?_⟩
    · by_contra hnone
      apply hno
      apply crt F (Fin k) (fun i => H i ⊔ N) a
      intro i j hij
      by_contra hc
      obtain ⟨p,hp,hpk,hi,hj⟩ := small_prime
        (Subgroup.index_dvd_of_le (show H i ≤ H i ⊔ N from le_sup_left))
        (Subgroup.index_dvd_of_le (show H j ≤ H j ⊔ N from le_sup_left))
        (hpos i) hc (hlt i j hij)
      exact hnone ⟨i,j,hij,p,hp,hpk,hi.trans (Subgroup.index_dvd_of_le le_sup_right),hi,hj⟩
    · by_contra hnone
      let f := QuotientGroup.mk' N
      have hsur : Function.Surjective f := QuotientGroup.mk'_surjective N
      have hdq : Pairwise (fun i j => Disjoint
          (f (a i) • ((H i).map f : Set (F ⧸ N))) (f (a j) • ((H j).map f : Set (F ⧸ N)))) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro y hyi hyj
        obtain ⟨g,rfl⟩ := hsur y
        have hi := (quotient_mem N (H i) (a i) g).mp hyi
        have hj := (quotient_mem N (H j) (a j) g).mp hyj
        have hc := overlap_obstruction crt N _ _ _ _ g (hdis hij) hi hj
        obtain ⟨p,hp,hpk,hpi,hpj⟩ :=
          small_prime (hdiv i) (hdiv j) (hpos i) hc (hlt i j hij)
        exact hnone ⟨i,j,hij,p,hp,hpk,hpi.trans ((H i).relIndex_dvd_card N),hpi,hpj,g,hi,hj⟩
      obtain ⟨i,j,hij,hgcd⟩ := ih (F ⧸ N) hquo k hk (fun i => (H i).map f)
        (fun i => f (a i)) hdq
      exact hbad ⟨i,j,hij,lift_gcd ((H i).index_map_dvd hsur)
        ((H j).index_map_dvd hsur) (hpos i) hgcd⟩

/-- Pass to the finite normal-core quotient, as in the parent
mo-316709.R2 by @bigdegenenergy, lines 43–81. Since G is already
small, the quotient itself is an admissible finite group. -/
theorem main : H1 → H2 → OMA.R_mo_316709_R2.H2 := by
  intro h₁ crt F _ k hk H a hfin hdis
  have hfi : ∀ i, (H i).FiniteIndex := fun i => ⟨hfin i⟩
  have : (⨅ i, H i).FiniteIndex := Subgroup.finiteIndex_iInf hfi
  let N := (⨅ i, H i).normalCore
  let f := QuotientGroup.mk' N
  have hsur : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hmem (i : Fin k) (g : F) (h : f g ∈ f (a i) • ((H i).map f : Set (F ⧸ N))) :
      g ∈ a i • (H i : Set F) := by
    have h' := (quotient_mem N (H i) (a i) g).mp h
    have hle : N ≤ H i := (Subgroup.normalCore_le _).trans (iInf_le _ i)
    rwa [sup_of_le_left hle] at h'
  have hdq : Pairwise (fun i j => Disjoint
      (f (a i) • ((H i).map f : Set (F ⧸ N))) (f (a j) • ((H j).map f : Set (F ⧸ N)))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    obtain ⟨g,rfl⟩ := hsur y
    exact Set.disjoint_left.mp (hdis hij) (hmem i g hyi) (hmem j g hyj)
  obtain ⟨i,j,hij,hgcd⟩ := finite_bound h₁ crt (Nat.card (F ⧸ N)) (F ⧸ N) le_rfl k hk
    (fun i => (H i).map f) (fun i => f (a i)) hdq
  exact ⟨i,j,hij,lift_gcd ((H i).index_map_dvd hsur)
    ((H j).index_map_dvd hsur) (Nat.pos_of_ne_zero (hfin i)) hgcd⟩

end OMA.R_mo_316709_R2_H2_R2
