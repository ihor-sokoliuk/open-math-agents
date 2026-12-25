import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1_H1_R1

/-! Exact Sidon window counts and endpoint compression. The pair double count adapts @Lexovian (PR 174551). -/
namespace OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1_H1_R1

section
open Finset

def occupied (A : Finset ℕ) (w j : ℕ) := (A.filter fun x => x < j ∧ j ≤ x+w).card

/-- The weights w-d of positive differences d < w actually represented by A. -/
def hit (A : Finset ℕ) (w : ℕ) : Finset ℕ :=
  (((A ×ˢ A).filter fun p => p.1 < p.2 ∧ p.2-p.1 < w).image fun p => w-(p.2-p.1))

/-- Summing the absent weights, including a harmless zero at d=w. -/
def missing (A : Finset ℕ) (w : ℕ) : ℕ := ∑ k ∈ range w \ hit A w, k


/-- The Sidon square-root strip balances its discarded second moment against one unit of excess. -/
def width (t r : ℕ) : ℕ := min ((t^2+r*t)/2) (min (r*t) (Nat.sqrt (r*(r*t)/3)))

/-- Total edge-window mass as two truncated linear weights per mark. -/
def edgeMass (A : Finset ℕ) (L w h : ℕ) : ℕ :=
  ∑ a ∈ A, (min w (h-a) + min w ((a+w)-(L+w-h)))

/-- Keep the interior variance, replace each endpoint square by its tangent at zero,
and retain the weighted sum of all missing short differences. -/
def credit (A : Finset ℕ) (t r : ℕ) : ℤ :=
  let w := r*t
  let h := width t r
  (∑ i ∈ Ioc h (t^2+w-h), ((occupied A w i : ℤ)-r)^2)
    + 2*(missing A w : ℤ) + 2*(h:ℤ)*(r:ℤ)^2 - 2*(r:ℤ)*edgeMass A (t^2) w h

def base (t r : ℕ) : ℤ := (r*t:ℕ)*((t:ℤ)-1+(r:ℤ)^2)
def unit (t r : ℕ) : ℤ := (2*(r:ℤ)-1)*(r*t:ℕ)
end

section
open Finset
theorem two_mul_sum_range (w : ℕ) :
    2 * ∑ k ∈ Finset.range w, k = w * (w - 1) := by
  induction w with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases n with _ | n
    · simp
    · simp [Nat.mul_add, Nat.add_mul]
      ring


/-- The weight w-d is present exactly when the positive difference d is realized. -/
theorem hit_iff {A : Finset ℕ} {d w : ℕ} (hd : 0 < d) (dw : d < w) :
    w-d ∈ hit A w ↔ ∃ a∈A, a+d∈A := by
  constructor
  · intro hk
    obtain ⟨p,mem,eq⟩ := mem_image.mp hk
    obtain ⟨pair,lt,small⟩ := mem_filter.mp mem
    obtain ⟨a,b⟩ := mem_product.mp pair
    change w-(p.2-p.1)=w-d at eq
    exact ⟨p.1,a,by rwa [show p.1+d=p.2 by omega]⟩
  · rintro ⟨a,ha,hb⟩
    apply mem_image.mpr
    refine ⟨(a,a+d),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_,?_⟩,?_⟩ <;> dsimp <;> omega

theorem moments (L w : ℕ) (hw : 1 ≤ w) (A : Finset ℕ) (hA : A⊆Icc 1 L)
    (hSid : IsSidon (A : Set ℕ)) :
    (∑ j ∈ Icc 1 (L+w), occupied A w j) = w*A.card ∧
    (∑ j ∈ Icc 1 (L+w), (occupied A w j)^2) + 2*missing A w = w*A.card+w*(w-1) := by
  let J : Finset ℕ := Finset.Icc 1 (L + w)
  let win (x j : ℕ) : Prop := x < j ∧ j ≤ x+w
  let cnt (j : ℕ) : ℕ := (A.filter (fun x ↦ win x j)).card
  have hsum1 : ∑ j ∈ J, cnt j = w * A.card := by
    calc
      ∑ j ∈ J, cnt j
          = ∑ j ∈ J, ∑ x ∈ A, (if win x j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [cnt]
            rw [Finset.card_filter]
      _ = ∑ x ∈ A, ∑ j ∈ J, (if win x j then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, w := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxI := Finset.mem_Icc.mp (hA hx)
            rw [← Finset.card_filter]
            have hfilt : J.filter (fun j ↦ win x j) = Finset.Ioc x (x + w) := by
              ext j
              simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
              omega
            rw [hfilt, Nat.card_Ioc]
            omega
      _ = w * A.card := by simp [mul_comm]

  have hpair_card (p : ℕ × ℕ) (hp : p ∈ A ×ˢ A) :
      (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card =
        (if p.1 = p.2 then w else 0) +
        (if p.1 < p.2 ∧ p.2 - p.1 < w then w - (p.2 - p.1) else 0) +
        (if p.2 < p.1 ∧ p.1 - p.2 < w then w - (p.1 - p.2) else 0) := by
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    have ax := mem_Icc.mp (hA hp1)
    have ay := mem_Icc.mp (hA hp2)
    have ix : J.filter (fun j => win p.1 j ∧ win p.2 j) =
        Ioc (max p.1 p.2) (min (p.1+w) (p.2+w)) := by
      ext j
      simp only [J,win,mem_filter,mem_Icc,mem_Ioc,max_lt_iff,le_min_iff]
      omega
    rw [ix,Nat.card_Ioc]
    split_ifs <;> omega
  have hdiag_sum : ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0) = w * A.card := by
    rw [Finset.sum_product]
    have hinner (x : ℕ) (hx : x ∈ A) : ∑ y ∈ A, (if x = y then w else 0) = w := by
      simp [hx]
    rw [Finset.sum_congr rfl hinner]
    simp [mul_comm]
  let P_lt := (A ×ˢ A).filter (fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w)
  have hlt_sum : ∑ p ∈ P_lt, (w - (p.2 - p.1)) = ∑ k ∈ hit A w, k := by
    let g : ℕ × ℕ → ℕ := fun p ↦ w - (p.2 - p.1)
    have hinj : Set.InjOn g (P_lt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hplt, hpdiff⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hqlt, hqdiff⟩ := hq
      have hsum_eq : p.2 + q.1 = q.2 + p.1 := by dsimp [g] at heq; omega
      rcases hSid p.2 hp2 q.2 hq2 q.1 hq1 p.1 hp1 hsum_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h2.symm h1
      · omega
    exact (Finset.sum_image (f := fun k : ℕ ↦ k) hinj).symm

  have hsub : hit A w ⊆ range w := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have h := (mem_filter.mp hp).2
    rw [mem_range]
    omega
  have sumMiss : missing A w + (∑ k ∈ hit A w, k) = ∑ k ∈ range w, k :=
    Finset.sum_sdiff hsub
  let P_gt := (A ×ˢ A).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < w)
  have hgt_sum : ∑ p ∈ P_gt, (w - (p.1 - p.2)) = ∑ k ∈ hit A w, k := by
    let g' : ℕ × ℕ → ℕ := fun p ↦ w - (p.1 - p.2)
    have hinj : Set.InjOn g' (P_gt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hpgt, hpdiff⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hqgt, hqdiff⟩ := hq
      have hsum_eq : p.1 + q.2 = q.1 + p.2 := by dsimp [g'] at heq; omega
      rcases hSid p.1 hp1 q.1 hq1 q.2 hq2 p.2 hp2 hsum_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2.symm
      · omega

    have same : P_gt.image g' = hit A w := by
      ext k
      simp only [P_gt,hit,mem_image,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hlt,hd⟩,heq⟩
        exact ⟨(y,x),⟨⟨hy,hx⟩,hlt,hd⟩,heq⟩
      · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hlt,hd⟩,heq⟩
        exact ⟨(y,x),⟨⟨hy,hx⟩,hlt,hd⟩,heq⟩
    rw [←same]
    exact (Finset.sum_image (f := fun k : ℕ ↦ k) hinj).symm
  have hcnt_sq (j : ℕ) : cnt j ^ 2 =
      ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) := by
    have hprod : ((A.filter (fun x ↦ win x j)) ×ˢ (A.filter (fun x ↦ win x j))) =
        (A ×ˢ A).filter (fun p ↦ win p.1 j ∧ win p.2 j) := by
      ext ⟨x, y⟩
      simp [Finset.mem_product, Finset.mem_filter, and_assoc, and_left_comm]
    rw [sq, ← Finset.card_product, hprod, Finset.card_filter]
  refine ⟨hsum1,?_⟩
  change (∑ j ∈ J, cnt j^2) + 2*missing A w = _
  have splitMoment : (∑ j ∈ J, cnt j^2) = w*A.card+2*(∑ k ∈ hit A w, k) := by
    have hswap : ∑ j ∈ J, cnt j ^ 2 =
        ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
      calc
        ∑ j ∈ J, cnt j ^ 2
            = ∑ j ∈ J, ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
              Finset.sum_congr rfl fun j _ ↦ hcnt_sq j
        _ = ∑ p ∈ A ×ˢ A, ∑ j ∈ J, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.card_filter]
    have heq_split : ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card =
        (∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0)) +
        (∑ p ∈ P_lt, (w - (p.2 - p.1))) +
        (∑ p ∈ P_gt, (w - (p.1 - p.2))) := by
      have h1 := Finset.sum_congr rfl hpair_card
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      rw [← Finset.sum_filter (s := A ×ˢ A) (p := fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w),
        ← Finset.sum_filter (s := A ×ˢ A) (p := fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < w)] at h1
      exact h1
    rw [hswap,heq_split,hdiag_sum,hlt_sum,hgt_sum]
    ring
  have tri := two_mul_sum_range w
  omega
end

section
open Finset

theorem width_bounds (t r : ℕ) :
    2*width t r ≤ t^2+r*t ∧ width t r ≤ r*t ∧ 3*(width t r)^2 ≤ r*(r*t) := by
  have a : width t r ≤ (t^2+r*t)/2 := min_le_left _ _
  have b : width t r ≤ min (r*t) (Nat.sqrt (r*(r*t)/3)) := min_le_right _ _
  have c := Nat.le_sqrt'.mp (b.trans (min_le_right _ _))
  exact ⟨by omega,b.trans (min_le_left _ _),by omega⟩

/-- Sum over two disjoint endpoint strips with the remaining middle. -/
theorem split_sum {M : Type*} [AddCommMonoid M] (N h : ℕ) (hh : 2*h ≤ N) (f : ℕ→M) :
    (∑ j ∈ Icc 1 N, f j) = (∑ j ∈ Icc 1 h, f j) + (∑ j ∈ Ioc h (N-h), f j) +
        (∑ j ∈ Ioc (N-h) N, f j) := by
  have eq : Icc 1 N = (Icc 1 h ∪ Ioc h (N-h)) ∪ Ioc (N-h) N := by
    ext j
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have dj : Disjoint (Icc 1 h ∪ Ioc h (N-h)) (Ioc (N-h) N) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    simp only [mem_union,mem_Icc,mem_Ioc] at hj hk
    omega
  have dk : Disjoint (Icc 1 h) (Ioc h (N-h)) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    have := mem_Icc.mp hj
    have := mem_Ioc.mp hk
    omega
  rw [eq,sum_union dj,sum_union dk]

theorem mass_on (A J : Finset ℕ) (w : ℕ) :
    (∑ j ∈ J, occupied A w j) =
      ∑ a ∈ A, (J.filter fun j => a < j ∧ j ≤ a+w).card := by
  simp only [occupied,card_filter]
  exact Finset.sum_comm

theorem edge_mass_eq (A : Finset ℕ) (L w h : ℕ) (sub : A⊆Icc 1 L) :
    (∑ j ∈ Icc 1 h, occupied A w j) + (∑ j ∈ Ioc (L+w-h) (L+w), occupied A w j) =
      edgeMass A L w h := by
  rw [mass_on,mass_on,edgeMass,←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have ah := mem_Icc.mp (sub ha)
  have hl : (Icc 1 h).filter (fun j => a < j ∧ j ≤ a+w) = Ioc a (min h (a+w)) := by
    ext j
    simp only [mem_filter,mem_Icc,mem_Ioc,le_min_iff]
    omega
  have hr : (Ioc (L+w-h) (L+w)).filter (fun j => a < j ∧ j ≤ a+w) =
      Ioc (max a (L+w-h)) (a+w) := by
    ext j
    simp only [mem_filter,mem_Ioc,max_lt_iff]
    omega
  rw [hl,hr,Nat.card_Ioc,Nat.card_Ioc]
  omega

theorem tangent (J : Finset ℕ) (f : ℕ→ℕ) (r : ℕ) :
    (∑ j ∈ J, ((f j:ℤ)-r)^2) =
      (∑ j ∈ J, (f j:ℤ)^2) - 2*(r:ℤ)*(∑ j ∈ J, (f j:ℤ)) + (J.card:ℤ)*(r:ℤ)^2 := by
  calc
    _ = ∑ j ∈ J, ((f j:ℤ)^2-2*(r:ℤ)*f j+(r:ℤ)^2) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
end

section
open Finset

theorem packing {B : Finset ℕ} {a h : ℕ} (sub : B⊆Ioc a (a+h))
    (sid : IsSidon (B:Set ℕ)) : B.card^2 ≤ 3*h := by
  let f (p : ℕ×ℕ) := p.1+h-p.2
  have incl : Set.MapsTo f (B.offDiag : Set (ℕ×ℕ)) (range (2*h)) := by
    intro p hp
    obtain ⟨x,y,_⟩ := mem_offDiag.mp hp
    have := mem_Ioc.mp (sub x)
    have := mem_Ioc.mp (sub y)
    change p.1+h-p.2∈range (2*h)
    rw [mem_range]
    omega
  have inj : Set.InjOn f (B.offDiag : Set (ℕ×ℕ)) := by
    intro p hp q hq eq
    obtain ⟨px,py,pne⟩ := mem_offDiag.mp hp
    obtain ⟨qx,qy,_⟩ := mem_offDiag.mp hq
    have := mem_Ioc.mp (sub px)
    have := mem_Ioc.mp (sub py)
    have := mem_Ioc.mp (sub qx)
    have := mem_Ioc.mp (sub qy)
    dsimp [f] at eq
    have sum : p.1+q.2=q.1+p.2 := by omega
    rcases sid p.1 px q.1 qx q.2 qy p.2 py sum with ⟨l,r⟩ | ⟨bad,_⟩
    · exact Prod.ext l r.symm
    · exact (pne bad).elim
  have cap := Finset.card_le_card_of_injOn f incl inj
  rw [offDiag_card,card_range] at cap
  have bound := card_le_card sub
  rw [Nat.card_Ioc] at bound
  rw [sq]
  omega

theorem left_packing {A : Finset ℕ} {L w h j : ℕ} (sub : A⊆Icc 1 L)
    (sid : IsSidon (A:Set ℕ)) (hj : j∈Icc 1 h) : (occupied A w j)^2 ≤ 3*h := by
  apply packing (a := 0)
  · intro x hx
    obtain ⟨ax,sm,_⟩ := mem_filter.mp hx
    have := mem_Icc.mp (sub ax)
    have := mem_Icc.mp hj
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · exact Set.IsSidon.subset sid (fun _ hx => (mem_filter.mp hx).1)

theorem right_packing {A : Finset ℕ} {L w h j : ℕ} (sub : A⊆Icc 1 L)
    (sid : IsSidon (A:Set ℕ)) (hj : j∈Ioc (L+w-h) (L+w)) : (occupied A w j)^2 ≤ 3*h := by
  apply packing (a := L-h)
  · intro x hx
    obtain ⟨ax,_,sm⟩ := mem_filter.mp hx
    have := mem_Icc.mp (sub ax)
    have := mem_Ioc.mp hj
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · exact Set.IsSidon.subset sid (fun _ hx => (mem_filter.mp hx).1)

theorem sidon_strip_bound (J : Finset ℕ) (f : ℕ→ℕ) (h : ℕ) (card : J.card=h)
    (bound : ∀ j∈J, (f j)^2 ≤ 3*h) : (∑ j ∈ J, (f j:ℤ)^2) ≤ 3*(h:ℤ)^2 := by
  calc
    _ ≤ ∑ _j ∈ J, 3*(h:ℤ) := by
      apply sum_le_sum
      intro j hj
      exact_mod_cast bound j hj
    _ = _ := by simp [card];ring
end

section
open Finset

def energy (A : Finset ℕ) (t r : ℕ) : ℤ :=
  (∑ j ∈ Icc 1 (t^2+r*t), ((occupied A (r*t) j:ℤ)-r)^2) + 2*(missing A (r*t):ℤ)

/-- The exact variance plus weighted missing-difference identity. -/
theorem energy_eq {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (A : Finset ℕ)
    (sub : A⊆Icc 1 (t^2)) (sid : IsSidon (A : Set ℕ)) :
    energy A t r = base t r - unit t r*((A.card:ℤ)-t) := by
  let w := r*t
  have wp : 0 < w := Nat.mul_pos hr ht
  obtain ⟨first,second⟩ := moments (t^2) w wp A sub sid
  have sec :  (∑ i ∈ Icc 1 (t^2+w), (occupied A w i:ℤ)^2) + 2*(missing A w:ℤ) =
      (w:ℤ)*A.card+(w:ℤ)*((w:ℤ)-1) := by
    zify [show 1 ≤ w from wp] at second
    exact second
  have fst : (∑ i ∈ Icc 1 (t^2+w), (occupied A w i:ℤ)) = (w:ℤ)*A.card := by exact_mod_cast first
  unfold energy
  change (∑ j ∈ Icc 1 (t^2+w), ((occupied A w j:ℤ)-r)^2)+2*(missing A w:ℤ)=_
  rw [tangent,fst]
  simp only [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_pow] 
  unfold base unit
  dsimp [w] at *
  nlinarith only [sec]

/-- The loss is exactly the uncentred second moment of the two endpoint strips. -/
theorem endpoint_loss (A : Finset ℕ) (t r : ℕ) (sub : A⊆Icc 1 (t^2)) :
    let w := r*t
    let h := width t r
    energy A t r-credit A t r =
      (∑ i ∈ Icc 1 h, (occupied A w i:ℤ)^2) +
      (∑ i ∈ Ioc (t^2+w-h) (t^2+w), (occupied A w i:ℤ)^2) := by
  dsimp only
  let w := r*t
  let h := width t r
  let N := t^2+w
  have hb : 2*h ≤ N := (width_bounds t r).1
  have mass := edge_mass_eq A (t^2) w h sub
  have mz : (∑ i ∈ Icc 1 h, (occupied A w i:ℤ)) +
      (∑ i ∈ Ioc (N-h) N, (occupied A w i:ℤ)) = (edgeMass A (t^2) w h:ℤ) := by exact_mod_cast mass
  have lc : (Icc 1 h).card=h := by simp
  have rc : (Ioc (N-h) N).card=h := by rw [Nat.card_Ioc];omega
  unfold energy credit
  dsimp only
  change (∑ j ∈ Icc 1 N, ((occupied A w j:ℤ)-r)^2) + _ - ((∑ i ∈ Ioc h (N-h), _) + _ + _ - _) = _
  rw [split_sum N h hb,tangent (Icc 1 h),tangent (Ioc (N-h) N),lc,rc,←mz]
  ring

theorem comparison : H2 := by
  intro t r ht hr _ A sub sid
  change credit A t r ≤ base t r - unit t r*((A.card:ℤ)-t) ∧
    base t r - unit t r*((A.card:ℤ)-t) ≤ credit A t r + 2*unit t r
  rw [←energy_eq ht hr A sub sid]
  let w := r*t
  let h := width t r
  let N := t^2+w
  have hb := (width_bounds t r).1
  have hrw := (width_bounds t r).2.2
  have L := sidon_strip_bound (Icc 1 h) (occupied A w) h (by simp)
    (fun _ j => left_packing sub sid j)
  have R := sidon_strip_bound (Ioc (N-h) N) (occupied A w) h
    (by rw [Nat.card_Ioc];change t^2+r*t-(t^2+r*t-width t r)=width t r;omega)
    (fun _ j => right_packing sub sid j)
  have G : 3*(h:ℤ)^2 ≤ r*(w:ℤ) := by exact_mod_cast hrw
  have loss := endpoint_loss A t r sub
  change energy A t r-credit A t r = (∑ i ∈ Icc 1 h, (occupied A w i:ℤ)^2) +
      (∑ i ∈ Ioc (N-h) N, (occupied A w i:ℤ)^2) at loss
  have non : 0 ≤ energy A t r-credit A t r := by rw [loss];positivity
  have bound : (r:ℤ)*w ≤ unit t r := by
    change (r:ℤ)*w ≤ (2*(r:ℤ)-1)*w
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  constructor <;> linarith

/-- Conversely a uniform excess bound K supplies the certificate with slack two,
even at any prescribed admissible scale. -/
theorem reverse (up : OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1.H1) : H1 := by
  obtain ⟨K,hK⟩ := up
  refine ⟨K+2,?_⟩
  intro s m hs hm A sub sid card left right mid
  have bd := hK s m hs hm ⟨A,sub,sid,card,left,right,mid⟩
  refine ⟨1,le_rfl,by omega,?_⟩
  have e := (comparison (6*s) 1 (by omega) le_rfl (by omega) A sub sid).2
  change base (6*s) 1 - unit (6*s) 1*((A.card:ℤ)-(6*s:ℕ)) ≤ credit A (6*s) 1+2*unit (6*s) 1 at e
  change base (6*s) 1 ≤ credit A (6*s) 1 + unit (6*s) 1*((K+2:ℕ):ℤ)
  rw [card] at e
  have pos : 0 ≤ unit (6*s) 1 := by unfold unit;norm_num
  have b : (m:ℤ)-(6*s:ℕ) ≤ K := by omega
  have p := mul_le_mul_of_nonneg_left b pos
  push_cast
  linarith
end

section
open Finset

def ramp (A : Finset ℕ) (w lo hi : ℕ) : ℕ :=
  ∑ a ∈ A, (min hi (a+w) - max lo a)

theorem ramp_mass (A : Finset ℕ) (w lo hi : ℕ) :
    (∑ i ∈ Ioc lo hi, occupied A w i) = ramp A w lo hi := by
  rw [mass_on,ramp]
  apply sum_congr rfl
  intro a _
  have eq : (Ioc lo hi).filter (fun j => a < j ∧ j ≤ a+w) = Ioc (max lo a) (min hi (a+w)) := by
    ext j
    simp only [mem_filter,mem_Ioc,max_lt_iff,le_min_iff]
    tauto
  rw [eq,Nat.card_Ioc]

/-- A signed mean displacement b certifies this much variance on one block. -/
def block (A : Finset ℕ) (w r lo hi : ℕ) (b : ℤ) : ℤ :=
  2*b*((ramp A w lo hi:ℤ) - ((hi-lo:ℕ):ℤ)*r) - ((hi-lo:ℕ):ℤ)*b^2

theorem block_le (A : Finset ℕ) (w r lo hi : ℕ) (b : ℤ) :
    block A w r lo hi b ≤ ∑ i ∈ Ioc lo hi, ((occupied A w i:ℤ)-r)^2 := by
  let S := Ioc lo hi
  let f (i : ℕ) : ℤ := occupied A w i
  have loss : 0 ≤ ∑ i ∈ S, (f i-(r:ℤ)-b)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have id : (∑ i ∈ S, (f i-(r:ℤ)-b)^2) =
      (∑ i ∈ S, (f i-r)^2) - 2*b*((∑ i ∈ S, f i)-(S.card:ℤ)*r) + (S.card:ℤ)*b^2 := by
    calc
      _ = ∑ i ∈ S, ((f i-r)^2-2*b*(f i-r)+b^2) := by apply sum_congr rfl;intros;ring
      _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have mass : (∑ i ∈ S, f i) = ramp A w lo hi := by
    dsimp only [S,f]
    exact_mod_cast ramp_mass A w lo hi
  have card : S.card=hi-lo := Nat.card_Ioc lo hi
  rw [id,mass,card] at loss
  unfold block
  change _ ≤ ∑ i ∈ S, (f i-r)^2
  linarith

/-- Two interior blocks can be certified by their signed discrepancies.
Only missing differences and explicit per-mark ramps enter the lower bound. -/
theorem ramps_certificate (A : Finset ℕ) (t r cut : ℕ) (b c : ℤ)
    (l : width t r ≤ cut) (u : cut ≤ t^2+r*t-width t r) :
    let h := width t r
    let w := r*t
    block A w r h cut b + block A w r cut (t^2+w-h) c +
      2*(missing A w:ℤ) + 2*(h:ℤ)*(r:ℤ)^2 - 2*(r:ℤ)*edgeMass A (t^2) w h ≤ credit A t r := by
  dsimp only
  let h := width t r
  let w := r*t
  let N := t^2+w
  have eq : Ioc h (N-h) = Ioc h cut ∪ Ioc cut (N-h) := by
    ext i
    simp only [mem_Ioc,mem_union]
    change h ≤ cut at l
    change cut ≤ N-h at u
    omega
  have dj : Disjoint (Ioc h cut) (Ioc cut (N-h)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hj).1
  have a := block_le A w r h cut b
  have d := block_le A w r cut (N-h) c
  unfold credit
  dsimp only
  change _ ≤ (∑ i ∈ Ioc h (N-h), ((occupied A w i:ℤ)-r)^2) + _ + _ - _
  rw [eq,sum_union dj]
  linarith
end

end OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1_H1_R1.H2 := OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1_H1_R1.comparison
