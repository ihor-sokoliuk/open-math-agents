import OMAReductions.R_oeis_a263998_R1

-- Reduction oeis-a263998.R1.H1.R2 of A263998
-- Credit: @ihor-sokoliuk

/-!
Completing the square transforms the tuple equation into
  16 n + 2 = (4 x)^2 + (2 p + d + 4 y)^2 + (2 p + d - 4 y)^2.
For fixed x, fold the last two coordinates into u ≥ v ≥ 0. Their residues modulo
eight recover the lost sign. The two remaining tags test consecutive neighbors
of the triangular index, and retaining d preserves the multiplicity at index two.

The unconditional formula sphere_count counts canonical pairs and corrects
for their two possible tags. Jacobi's two-square identity would replace the
unrestricted count by a divisor sum. H2 isolates the resulting sieve estimate.
-/

namespace OMA.R_oeis_a263998_R1_H1_R2

open Finset OMA.S_oeis_a263998

theorem pair_norm (j y : ℕ) :
    let z := 2*j+1
    (z+4*y)^2 + (if 4*y ≤ z then z-4*y else 4*y-z)^2 = 8*(j*(j+1)+4*y^2)+2 := by
  intro z
  apply Int.ofNat_inj.mp
  split
  · push_cast [Nat.cast_sub (show 4*y ≤ z by assumption)]
    dsimp [z]
    ring
  · push_cast [Nat.cast_sub (show z ≤ 4*y by omega)]
    dsimp [z]
    ring

/-- The sign of the folded coordinate is recovered modulo eight. -/
theorem pair_forward (j y : ℕ) :
    let z := 2*j+1
    let u := z+4*y
    let v := if 4*y ≤ z then z-4*y else 4*y-z
    v ≤ u ∧ (if u%8 = v%8 then (u+v)/4 else (u-v)/4) = j ∧
      (if u%8 = v%8 then (u-v)/8 else (u+v)/8) = y := by
  dsimp only
  split_ifs <;> omega

theorem slice_residue {u v t : ℕ} (he : u^2+v^2 = 16*t+2) :
    u%2 = 1 ∧ v%2 = 1 ∧ (u%8 = v%8 ∨ (u+v)%8 = 0) := by
  have hm : ((u%16) ^ 2 + (v%16) ^ 2) % 16 = 2 := by
    rw [Nat.add_mod, ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, he]
    omega
  have ht : ∀ i j : Fin 16, (i.val^2+j.val^2)%16 = 2 →
      i.val%2=1 ∧ j.val%2=1 ∧ (i.val%8=j.val%8 ∨ (i.val+j.val)%8=0) := by decide +kernel
  have hh := ht ⟨u%16, by omega⟩ ⟨v%16, by omega⟩ hm
  dsimp only at hh
  omega

/-- Every ordered pair in a slice has exactly one nonnegative triangular index
and transverse coordinate. -/
theorem pair_backward {u v t : ℕ} (hv : v ≤ u) (he : u^2+v^2 = 16*t+2) :
    let j := if u%8 = v%8 then (u+v)/4 else (u-v)/4
    let y := if u%8 = v%8 then (u-v)/8 else (u+v)/8
    u = 2*j+1+4*y ∧ v = (if 4*y ≤ 2*j+1 then 2*j+1-4*y else 4*y-(2*j+1)) ∧
      j*(j+1)+4*y^2 = 2*t := by
  intro j y
  obtain ⟨hu8, hv8, huv⟩ := slice_residue he
  have hpair : u = 2*j+1+4*y ∧ v = (if 4*y ≤ 2*j+1 then 2*j+1-4*y else 4*y-(2*j+1)) := by
    dsimp only [j,y]
    split_ifs <;> omega
  refine ⟨hpair.1, hpair.2, ?_⟩
  rw [hpair.1, hpair.2, pair_norm] at he
  omega

theorem index_eq {n x y p : ℕ} {d : ℤ} (hx : x^2 ≤ n) (hp : p.Prime)
    (hd : d=1 ∨ d = -1) :
    let j := if d=1 then p else p-1
    ((x:ℤ)^2 + 2*(y:ℤ)^2 + (p:ℤ)*(p+d)/2 = n) ↔
      j*(j+1) + 4*y^2 = 2*(n-x^2) := by
  intro j
  have ht : (p:ℤ)*(p+d) = (j:ℤ)*(j+1) := by
    rcases hd with rfl | rfl
    · simp [j]
    · have hpos := hp.one_lt
      simp [j, Nat.cast_sub (show 1 ≤ p by omega)]
      ring
  rw [ht]
  have hh := Int.mul_ediv_cancel' (Int.two_dvd_mul_add_one (j : ℤ))
  have hz : ((n-x^2:ℕ):ℤ) = n-(x:ℤ)^2 := by rw [Nat.cast_sub hx, Nat.cast_pow]
  rw [← Int.ofNat_inj]
  push_cast
  constructor <;> intro h <;> linarith

theorem index_bounds {n x y j : ℕ} (he : j*(j+1)+4*y^2 = 2*(n-x^2)) :
    y < n.sqrt+1 ∧ j < n+1 := by
  have hu : 2*j ≤ j*(j+1) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · simp [hj]
    · nlinarith
  exact ⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega)), by omega⟩

/-- Exact slice bijection. Retaining the sign distinguishes the two prime tags
attached to triangular index 2. -/
theorem slice_bijection {n x : ℕ} (hx : x^2 ≤ n) :
    let t := n-x^2
    let L := (16*t+2).sqrt+1
    let P := (range L ×ˢ range L).filter fun w => w.2 ≤ w.1 ∧ w.1^2+w.2^2 = 16*t+2
    let J := fun w : ℕ × ℕ => if w.1%8=w.2%8 then (w.1+w.2)/4 else (w.1-w.2)/4
    ((range (n.sqrt+1) ×ˢ (range (n+2)).filter Nat.Prime ×ˢ ({1,-1} : Finset ℤ)).filter
      fun ⟨y,p,d⟩ => (x:ℤ)^2 + 2*(y:ℤ)^2 + (p:ℤ)*(p+d)/2 = n).card =
      ((P ×ˢ ({1,-1} : Finset ℤ)).filter
        fun ⟨w,d⟩ => Nat.Prime (if d=1 then J w else J w+1)).card := by
  intro t L P J
  let Y := fun w : ℕ × ℕ => if w.1%8=w.2%8 then (w.1-w.2)/8 else (w.1+w.2)/8
  let W := fun j y : ℕ =>
    (2*j+1+4*y, if 4*y ≤ 2*j+1 then 2*j+1-4*y else 4*y-(2*j+1))
  let I := fun (p : ℕ) (d : ℤ) => if d=1 then p else p-1
  let Q := fun (j : ℕ) (d : ℤ) => if d=1 then j else j+1
  have hQ (p : ℕ) (d : ℤ) (hp : p.Prime) : Q (I p d) d = p := by
    have := hp.one_lt
    dsimp only [Q,I]
    split_ifs <;> omega
  have hI (j : ℕ) (d : ℤ) : I (Q j d) d = j := by
    dsimp only [Q,I]
    split_ifs <;> omega
  have hJ (j y : ℕ) : J (W j y) = j := (pair_forward j y).2.1
  have hY (j y : ℕ) : Y (W j y) = y := (pair_forward j y).2.2
  have hP (w : ℕ × ℕ) (hw : w ∈ P) :
      W (J w) (Y w) = w ∧ J w*(J w+1)+4*(Y w)^2 = 2*t := by
    obtain ⟨hv, he⟩ := (mem_filter.mp hw).2
    obtain ⟨hu, hv', ht⟩ := pair_backward hv he
    exact ⟨Prod.ext hu.symm hv'.symm, ht⟩
  refine card_bij' (fun ⟨y,p,d⟩ _ => (W (I p d) y,d))
    (fun ⟨w,d⟩ _ => (Y w,Q (J w) d,d)) ?_ ?_ ?_ ?_
  · rintro ⟨y,p,d⟩ hw
    obtain ⟨hmem,he⟩ := mem_filter.mp hw
    obtain ⟨_,hr⟩ := mem_product.mp hmem
    obtain ⟨hpm,hdm⟩ := mem_product.mp hr
    have hp := (mem_filter.mp hpm).2
    have hd : d=1 ∨ d = -1 := by simpa using hdm
    have hi : I p d*(I p d+1)+4*y^2 = 2*t := (index_eq hx hp hd).mp he
    have hs : (W (I p d) y).1^2 + (W (I p d) y).2^2 = 16*t+2 := by
      rw [show (W (I p d) y).1^2 + (W (I p d) y).2^2 =
        8*(I p d*(I p d+1)+4*y^2)+2 from pair_norm (I p d) y, hi]
      ring
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨?_,?_⟩, (pair_forward (I p d) y).1, hs⟩, hdm⟩, ?_⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by dsimp only; omega)))
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by dsimp only; omega)))
    · change (Q (J (W (I p d) y)) d).Prime
      rwa [hJ, hQ _ _ hp]
  · rintro ⟨w,d⟩ hw
    obtain ⟨hmem,hq⟩ := mem_filter.mp hw
    obtain ⟨hw',hdm⟩ := mem_product.mp hmem
    have hd : d=1 ∨ d = -1 := by simpa using hdm
    change (Q (J w) d).Prime at hq
    obtain ⟨hy,hj⟩ := index_bounds (n := n) (x := x) (hP w hw').2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hy,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hq⟩,hdm⟩⟩,?_⟩
    · dsimp only [Q]
      split <;> omega
    · apply (index_eq hx hq hd).mpr
      change I (Q (J w) d) d * (I (Q (J w) d) d+1) + 4*(Y w)^2 = 2*t
      rw [hI]
      exact (hP w hw').2
  · rintro ⟨y,p,d⟩ hw
    obtain ⟨hmem,_⟩ := mem_filter.mp hw
    have hp := (mem_filter.mp (mem_product.mp (mem_product.mp hmem).2).1).2
    dsimp only
    rw [hY, hJ, hQ _ _ hp]
  · rintro ⟨w,d⟩ hw
    have hw' := (mem_product.mp (mem_filter.mp hw).1).1
    dsimp only
    rw [hI, (hP w hw').1]

/-- Adjacent primes can occur only at the triangular index 2. -/
theorem double_index {j : ℕ} (hp : j.Prime) (hq : (j+1).Prime) : j=2 := by
  rcases hp.eq_two_or_odd with ht | ho
  · exact ht
  rcases hq.eq_two_or_odd with ht | ho'
  · have := hp.two_le
    omega

  omega

/-- Counting the signs gives a unit weight per pair, with one correction in
each direction for adjacent primes and for two nonprimes. -/
theorem pair_weights (P : Finset (ℕ × ℕ)) (J : ℕ × ℕ → ℕ) :
    (((P ×ˢ ({1,-1} : Finset ℤ)).filter
      fun ⟨w,d⟩ => Nat.Prime (if d=1 then J w else J w+1)).card : ℤ) =
    P.card + ((P.filter (fun w => J w = 2)).card : ℤ) -
      ((P.filter (fun w => ¬ (J w).Prime ∧ ¬ (J w+1).Prime)).card : ℤ) := by
  simp only [card_eq_sum_ones, sum_filter, sum_product, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [sum_insert (by decide : (1:ℤ) ∉ ({-1} : Finset ℤ)), sum_singleton]
  by_cases hj : J w = 2
  · rw [hj]
    decide
  by_cases hp : (J w).Prime
  · have hq : ¬(J w+1).Prime := fun h => hj (double_index hp h)
    simp [hj, hp, hq]
  · by_cases hq : (J w+1).Prime <;> simp [hj, hp, hq]

/-- Exact global formula, without any number theoretic assumptions. -/
theorem sphere_count (n : ℕ) :
    (a n : ℤ) = ∑ x ∈ range (n.sqrt+1),
      let t := n-x^2
      let L := (16*t+2).sqrt+1
      let P := (range L ×ˢ range L).filter fun w => w.2 ≤ w.1 ∧ w.1^2+w.2^2 = 16*t+2
      let J := fun w : ℕ × ℕ => if w.1%8=w.2%8 then (w.1+w.2)/4 else (w.1-w.2)/4
      P.card + ((P.filter (fun w => J w = 2)).card : ℤ) -
        ((P.filter (fun w => ¬ (J w).Prime ∧ ¬ (J w+1).Prime)).card : ℤ) := by
  rw [a, card_eq_sum_ones, sum_filter, sum_product, Nat.cast_sum]
  apply sum_congr rfl
  intro x hx
  have hx2 : x^2 ≤ n := Nat.le_sqrt'.mp (Nat.le_of_lt_succ (mem_range.mp hx))
  have hbij := slice_bijection hx2
  dsimp only at hbij
  rw [← sum_filter, ← card_eq_sum_ones, hbij]
  exact pair_weights _ (fun w => if w.1%8=w.2%8 then (w.1+w.2)/4 else (w.1-w.2)/4)

/-- Except for index zero, a pair is lost precisely when its unique odd
neighbor has a nontrivial divisor up to its square root. -/
theorem bad_index (j : ℕ) :
    (¬ j.Prime ∧ ¬ (j+1).Prime) ↔
      j=0 ∨ ∃ d ∈ Icc 2 (2*(j/2)+1).sqrt, d ∣ 2*(j/2)+1 := by
  by_cases small : j ≤ 2
  · interval_cases j <;> decide +kernel
  have hc : (¬ j.Prime ∧ ¬ (j+1).Prime) ↔ ¬ (2*(j/2)+1).Prime := by
    rcases Nat.even_or_odd j with he | ho
    · rw [Nat.even_iff] at he
      have hn : ¬ j.Prime := fun h => by rcases h.eq_two_or_odd with h | h <;> omega
      rw [show 2*(j/2)+1 = j+1 by omega]
      exact and_iff_right hn
    · rw [Nat.odd_iff] at ho
      have hn : ¬ (j+1).Prime := fun h => by rcases h.eq_two_or_odd with h | h <;> omega
      rw [show 2*(j/2)+1 = j by omega]
      exact and_iff_left hn
  rw [hc, Nat.prime_def_le_sqrt, and_iff_right (by omega : 2 ≤ 2*(j/2)+1),
    or_iff_right (by omega : j ≠ 0)]
  push Not
  simp only [mem_Icc, and_assoc]

/-- The diagonal of an unrestricted two-square slice has size zero or one. -/
theorem ordered_count (t : ℕ) :
    let L := (16*t+2).sqrt+1
    let Q := (range L ×ˢ range L).filter fun w => w.1^2+w.2^2=16*t+2
    let P := (range L ×ˢ range L).filter fun w => w.2 ≤ w.1 ∧ w.1^2+w.2^2=16*t+2
    2*P.card = Q.card + if (8*t+1).sqrt^2=8*t+1 then 1 else 0 := by
  intro L Q P
  let R := (range L ×ˢ range L).filter fun w => w.1 ≤ w.2 ∧ w.1^2+w.2^2=16*t+2
  have hswap : P.card = R.card := by
    refine card_bij' (fun w _ => w.swap) (fun w _ => w.swap) ?_ ?_
      (fun w _ => Prod.swap_swap w) (fun w _ => Prod.swap_swap w)
    · rintro ⟨u,v⟩ hw
      simp only [P, R, mem_filter, mem_product, Prod.swap_prod_mk] at hw ⊢
      exact ⟨⟨hw.1.2,hw.1.1⟩, hw.2.1, by rw [add_comm]; exact hw.2.2⟩
    · rintro ⟨u,v⟩ hw
      simp only [P, R, mem_filter, mem_product, Prod.swap_prod_mk] at hw ⊢
      exact ⟨⟨hw.1.2,hw.1.1⟩, hw.2.1, by rw [add_comm]; exact hw.2.2⟩
  have hu : P ∪ R = Q := by
    ext ⟨u,v⟩
    simp only [P, R, Q, mem_union, mem_filter, mem_product]
    rcases le_total u v with h | h <;> tauto
  have hi : (P ∩ R).card = if (8*t+1).sqrt^2=8*t+1 then 1 else 0 := by
    have he (u v : ℕ) : (u,v) ∈ P ∩ R ↔
        u = (8*t+1).sqrt ∧ v = (8*t+1).sqrt ∧ (8*t+1).sqrt^2=8*t+1 := by
      simp only [P, R, mem_inter, mem_filter, mem_product, mem_range]
      constructor
      · rintro ⟨⟨_,hvu,hs⟩,_,huv,_⟩
        have huv' := le_antisymm huv hvu
        subst v
        have hu2 : u^2 = 8*t+1 := by omega
        rw [← hu2, Nat.sqrt_eq']
        simp
      · rintro ⟨rfl,rfl,hs⟩
        have hb : (8*t+1).sqrt < L := Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega))
        exact ⟨⟨⟨hb,hb⟩,le_rfl,by omega⟩,⟨hb,hb⟩,le_rfl,by omega⟩
    split
    next h =>
      have ht : P ∩ R = {((8*t+1).sqrt,(8*t+1).sqrt)} := by
        ext ⟨u,v⟩
        simp [he,h]
      rw [ht,card_singleton]
    next h =>
      have ht : P ∩ R = ∅ := by
        ext ⟨u,v⟩
        simp [he,h]
      rw [ht,card_empty]
  have he := card_union_add_card_inter P R
  rw [hu,hi,← hswap] at he
  omega

/-- Jacobi's two-square formula on the required progression. Neither coordinate
can vanish, so counting nonnegative ordered pairs divides the signed count by four. -/
def H1 : Prop :=
  ∀ t : ℕ, let L := (16*t+2).sqrt+1
    let Q := (range L ×ˢ range L).filter fun w => w.1^2+w.2^2=16*t+2
    (Q.card : ℤ) = ∑ d ∈ (16*t+2).divisors, ZMod.χ₄ d

/-- A sieve on canonical sphere points. The double correction records index two.
The loss consists of index zero and an odd neighbor with a small divisor. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n → Even n →
    (4 : ℤ) ≤ ∑ x ∈ range (n.sqrt+1),
      let t := n-x^2
      let L := (16*t+2).sqrt+1
      let P := (range L ×ˢ range L).filter fun w => w.2 ≤ w.1 ∧ w.1^2+w.2^2=16*t+2
      let J := fun w : ℕ × ℕ => if w.1%8=w.2%8 then (w.1+w.2)/4 else (w.1-w.2)/4
      (∑ d ∈ (16*t+2).divisors, ZMod.χ₄ d) +
        (if (8*t+1).sqrt^2=8*t+1 then 1 else 0) +
        2*((P.filter (fun w => J w = 2)).card : ℤ) -
        2*((P.filter (fun w => J w=0 ∨
          ∃ d ∈ Icc 2 (2*(J w/2)+1).sqrt, d ∣ 2*(J w/2)+1)).card : ℤ)

theorem arithmetic_count (h : H1) (n : ℕ) :
    2*(a n : ℤ) = ∑ x ∈ range (n.sqrt+1),
      let t := n-x^2
      let L := (16*t+2).sqrt+1
      let P := (range L ×ˢ range L).filter fun w => w.2 ≤ w.1 ∧ w.1^2+w.2^2=16*t+2
      let J := fun w : ℕ × ℕ => if w.1%8=w.2%8 then (w.1+w.2)/4 else (w.1-w.2)/4
      (∑ d ∈ (16*t+2).divisors, ZMod.χ₄ d) +
        (if (8*t+1).sqrt^2=8*t+1 then 1 else 0) +
        2*((P.filter (fun w => J w = 2)).card : ℤ) -
        2*((P.filter (fun w => J w=0 ∨
          ∃ d ∈ Icc 2 (2*(J w/2)+1).sqrt, d ∣ 2*(J w/2)+1)).card : ℤ) := by
  rw [sphere_count, mul_sum]
  apply sum_congr rfl
  intro x _
  let t := n-x^2
  have ho := congrArg (Nat.cast : ℕ → ℤ) (ordered_count t)
  have hd := h t
  dsimp only at ho hd ⊢
  push_cast at ho
  rw [hd] at ho
  simp_rw [bad_index]
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a263998_R1.H1 := by
  intro h1 h2 n hn he
  have h := h2 n hn he
  rw [← arithmetic_count h1 n] at h
  omega

end OMA.R_oeis_a263998_R1_H1_R2
