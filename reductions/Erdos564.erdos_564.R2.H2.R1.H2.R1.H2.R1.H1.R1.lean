import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1

/-!
# Squaring a labelled three-color triple system

Color the distinct-coordinate triples using an outer coloring and the
single-fiber triples using an inner coloring. When exactly two first
coordinates coincide, the repeated pair is read in a binary palette.
The two directions of a pair of fibers have different omitted colors.
-/

namespace OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1_H1_R1
open Finset

/-- At bounded additive cost in the triple clique bound, put a color
on each pair so that no large set agrees on pairs and triples. -/
def H1 : Prop :=
  ∃ d : ℕ, ∀ n k : ℕ,
    let small := fun (f : Finset (Fin n) → Fin 3) (t : ℕ) =>
      ∀ S : Finset (Fin n), ∀ c : Fin 3,
        (∀ e ⊆ S, e.card = 3 → f e = c) → S.card ≤ t
    let avoid := fun (f m : Finset (Fin n) → Fin 3) (t : ℕ) =>
      ∀ S : Finset (Fin n), ∀ c : Fin 3,
        (∀ e ⊆ S, e.card = 3 → f e = c) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → m {x,y} = c) → S.card ≤ t
    (∃ f, small f k) → ∃ f m, small f (k+d) ∧ avoid f m d

/-- On instances admitting the single pair labeling, replace it by
three pair labelings, each omitting a prescribed color. The triple
coloring can change, with bounded additional cost. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ b : ℕ, ∀ n k : ℕ,
    let small := fun (f : Finset (Fin n) → Fin 3) (t : ℕ) =>
      ∀ S : Finset (Fin n), ∀ c : Fin 3,
        (∀ e ⊆ S, e.card = 3 → f e = c) → S.card ≤ t
    let avoid := fun (f m : Finset (Fin n) → Fin 3) (t : ℕ) =>
      ∀ S : Finset (Fin n), ∀ c : Fin 3,
        (∀ e ⊆ S, e.card = 3 → f e = c) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → m {x,y} = c) → S.card ≤ t
    (∃ f m, small f k ∧ avoid f m d) →
    ∃ g, ∃ h : Fin 3 → Finset (Fin n) → Fin 3, small g (k+b) ∧
      (∀ q e, h q e ≠ q) ∧ ∀ q, avoid g (h q) b

/-- The ordered pair of omitted colors determines the outer tag. -/
theorem omitted {n : ℕ} (m : Finset (Fin n) → Fin 3) (i j : Fin n) (ne : i ≠ j)
    (c : Fin 3)
    (a : c ≠ (if i < j then m {i,j} + 1 else m {i,j} + 2))
    (b : c ≠ (if j < i then m {j,i} + 1 else m {j,i} + 2)) :
    m {i,j} = c := by
  rw [pair_comm j i] at b
  have aux : ∀ x y : Fin 3, y ≠ x + 1 → y ≠ x + 2 → x = y := by decide
  rcases lt_or_gt_of_ne ne with h | h
  · rw [if_pos h] at a
    rw [if_neg (not_lt.mpr h.le)] at b
    exact aux _ _ a b
  · rw [if_pos h] at b
    rw [if_neg (not_lt.mpr h.le)] at a
    exact aux _ _ b a

/-- Product construction, allowing independent outer and inner
triple colorings. Only mixed triples consult pair labels. -/
theorem product {n k d b : ℕ}
    (f g m : Finset (Fin n) → Fin 3) (h : Fin 3 → Finset (Fin n) → Fin 3)
    (outer : ∀ S : Finset (Fin n), ∀ c : Fin 3,
      (∀ e ⊆ S, e.card = 3 → f e = c) → S.card ≤ k)
    (inner : ∀ S : Finset (Fin n), ∀ c : Fin 3,
      (∀ e ⊆ S, e.card = 3 → g e = c) → S.card ≤ k+b)
    (outPairs : ∀ S : Finset (Fin n), ∀ c : Fin 3,
      (∀ e ⊆ S, e.card = 3 → f e = c) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → m {x,y} = c) → S.card ≤ d)
    (omitColor : ∀ q e, h q e ≠ q)
    (inPairs : ∀ q, ∀ S : Finset (Fin n), ∀ c : Fin 3,
      (∀ e ⊆ S, e.card = 3 → g e = c) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → h q {x,y} = c) → S.card ≤ b) :
    ∃ F : Finset (Fin n × Fin n) → Fin 3,
      ∀ S : Finset (Fin n × Fin n), ∀ c : Fin 3,
        (∀ e ⊆ S, e.card = 3 → F e = c) → S.card ≤ k + b + d*b := by
  classical
  let tag := fun i j : Fin n => if i < j then m {i,j} + 1 else m {i,j} + 2
  let slice := fun (E : Finset (Fin n × Fin n)) (i : Fin n) =>
    (E.filter (fun p => p.1 = i)).image Prod.snd
  let F := fun E : Finset (Fin n × Fin n) =>
    let P := E.image Prod.fst
    if P.card = 3 then f P
    else if P.card = 1 then g (E.image Prod.snd)
    else ∑ i ∈ P, if (slice E i).card = 2 then
      ∑ j ∈ P.erase i, h (tag i j) (slice E i) else 0
  have mixed (i j x y z : Fin n) (ij : i ≠ j) (xy : x ≠ y) :
      F {(i,x),(i,y),(j,z)} = h (tag i j) {x,y} := by
    have proj : ({(i,x),(i,y),(j,z)} : Finset _).image Prod.fst = {i,j} := by simp
    have si : slice {(i,x),(i,y),(j,z)} i = {x,y} := by
      simp [slice,filter_insert,filter_singleton,ij.symm]
    have sj : slice {(i,x),(i,y),(j,z)} j = {z} := by
      simp [slice,filter_insert,filter_singleton,ij]
    simp [F,proj,si,sj,ij,xy]
  refine ⟨F,?_⟩
  intro S c mono
  let A := S.image Prod.fst
  let T := slice S
  have memT (i x : Fin n) : x ∈ T i ↔ (i,x) ∈ S := by
    constructor
    · intro hx
      obtain ⟨⟨u,v⟩,hw,e⟩ := mem_image.mp hx
      obtain ⟨hs,hu⟩ := mem_filter.mp hw
      change u = i at hu
      change v = x at e
      subst u v
      exact hs
    · intro h'
      exact mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨h',rfl⟩,rfl⟩
  have projMono : ∀ e ⊆ A, e.card = 3 → f e = c := by
    intro e sub sz
    obtain ⟨i,j,l,ij,il,jl,rfl⟩ := card_eq_three.mp sz
    have ext (u : Fin n) (hu : u ∈ A) : ∃ x, (u,x) ∈ S := by
      obtain ⟨⟨v,x⟩,hv,he⟩ := mem_image.mp hu
      exact ⟨x,by rwa [← show v = u from he]⟩
    obtain ⟨x,hx⟩ := ext i (sub (by simp))
    obtain ⟨y,hy⟩ := ext j (sub (by simp))
    obtain ⟨z,hz⟩ := ext l (sub (by simp))
    have eq : ({(i,x),(j,y),(l,z)} : Finset _).image Prod.fst = {i,j,l} := by simp
    have hh := mono {(i,x),(j,y),(l,z)} (by simp [insert_subset_iff,singleton_subset_iff,hx,hy,hz])
      (by simp [ij,il,jl])
    simpa only [F,eq,show ({i,j,l} : Finset _).card = 3 from
      card_eq_three.mpr ⟨i,j,l,ij,il,jl,rfl⟩,if_true] using hh
  have fiberMono (i : Fin n) : ∀ e ⊆ T i, e.card = 3 → g e = c := by
    intro e sub sz
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp sz
    have sx := (memT i x).mp (sub (by simp))
    have sy := (memT i y).mp (sub (by simp))
    have sz := (memT i z).mp (sub (by simp))
    have hh := mono {(i,x),(i,y),(i,z)} (by simp [insert_subset_iff,singleton_subset_iff,sx,sy,sz]) (by simp [xy,xz,yz])
    simpa [F] using hh
  have agree (i j : Fin n) (hj : j ∈ A) (ne : i ≠ j) :
      ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → h (tag i j) {x,y} = c := by
    intro x hx y hy xy
    obtain ⟨⟨v,z⟩,hv,he⟩ := mem_image.mp hj
    change v = j at he
    subst v
    rw [← mixed i j x y z ne xy]
    exact mono _ (by simp [insert_subset_iff,singleton_subset_iff,(memT i x).mp hx,(memT i y).mp hy,hv]) (by simp [xy,ne])
  let U := A.filter (fun i => 2 ≤ (T i).card)
  have outside (i j : Fin n) (hi : i ∈ U) (hj : j ∈ A) (ne : i ≠ j) : c ≠ tag i j := by
    obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (mem_filter.mp hi).2
    rw [← agree i j hj ne x hx y hy xy]
    exact omitColor _ _
  have usub : U ⊆ A := filter_subset _ _
  have small : U.card ≤ d := by
    apply outPairs U c (fun _ he => projMono _ (he.trans usub))
    intro i hi j hj ne
    exact omitted m i j ne c (outside i j hi (usub hj) ne) (outside j i hj (usub hi) ne.symm)
  have count : ∑ i ∈ A, (T i).card = S.card := by
    have eq (i : Fin n) : (T i).card = (S.filter fun p => p.1 = i).card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      exact Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) hxy
    simp_rw [eq]
    rw [sum_card_fiberwise_eq_card_filter S A Prod.fst]
    exact congrArg Finset.card (filter_true_of_mem (fun x hx => mem_image_of_mem _ hx))
  rw [← count]
  by_cases many : 1 < A.card
  · have tiny (i : Fin n) (hi : i ∈ A) : (T i).card ≤ b := by
      obtain ⟨j,hj,ne⟩ := exists_mem_ne many i
      exact inPairs (tag i j) _ c (fiberMono i) (agree i j hj ne.symm)
    have le : ∑ i ∈ A, (T i).card ≤ ∑ i ∈ A, (1 + if 2 ≤ (T i).card then b else 0) := by
      apply sum_le_sum
      intro i hi
      split_ifs <;> have := tiny i hi <;> omega
    rw [sum_add_distrib,← sum_filter] at le
    have eq : ∑ _ ∈ U, b = U.card * b := by simp
    change _ ≤ (∑ _ ∈ A, 1) + ∑ _ ∈ U, b at le
    rw [eq] at le
    simp only [sum_const,smul_eq_mul,mul_one] at le
    have := outer A c projMono
    have := Nat.mul_le_mul_right b small
    omega
  · have le : ∑ i ∈ A, (T i).card ≤ ∑ _ ∈ A, (k+b) :=
      sum_le_sum (fun i _ => inner (T i) c (fiberMono i))
    have hA : A.card ≤ 1 := by omega
    simp only [sum_const,smul_eq_mul] at le
    have := Nat.mul_le_mul_right (k+b) hA
    omega

/-- A constant loss per squaring gives a linear bound on the clique size
after s squarings, starting with the two-element ground set. -/
theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨d,weak⟩ strong
  obtain ⟨b,upgrade⟩ := strong d
  let C := d + b + d*b
  let N : ℕ → ℕ := fun s => 2 ^ (2 ^ s)
  let good := fun s k : ℕ => ∃ f : Finset (Fin (N s)) → Fin 3,
      ∀ S : Finset (Fin (N s)), ∀ c : Fin 3,
        (∀ e ⊆ S, e.card = 3 → f e = c) → S.card ≤ k
  have all (s : ℕ) : good s (2 + C*s) := by
    induction s with
    | zero =>
      refine ⟨fun _ => 0,fun S _ _ => ?_⟩
      simpa [N] using card_le_univ S
    | succ s ih =>
      obtain ⟨f,m,hf,hm⟩ := weak (N s) (2+C*s) ih
      obtain ⟨g,h,hg,omitC,agree⟩ := upgrade (N s) (2+C*s+d) ⟨f,m,hf,hm⟩
      obtain ⟨F,hF⟩ := product f g m h hf hg hm omitC agree
      have size : N (s+1) = N s * N s := by
        unfold N
        rw [pow_succ 2 s,mul_two,pow_add]
      let e : Fin (N (s+1)) ↪ Fin (N s) × Fin (N s) :=
        (Fintype.equivOfCardEq (by simp [size])).toEmbedding
      refine ⟨fun E => F (E.map e),?_⟩
      intro S c hc
      have cap := hF (S.map e) c (by
        intro E he sz
        obtain ⟨t,ht,rfl⟩ := subset_map_iff.mp he
        exact hc t ht (by simpa using sz))
      rw [card_map] at cap
      rw [Nat.mul_succ]
      unfold C at *
      omega
  refine ⟨C+2,1,by omega,?_⟩
  intro s hs
  obtain ⟨f,hf⟩ := all s
  refine ⟨f,?_⟩
  intro S c hc
  have h := hf S c hc
  rw [Nat.add_mul]
  omega

end OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1_H2_R1_H1_R1
