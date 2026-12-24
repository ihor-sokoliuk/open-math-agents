import OMAReductions.R_mo_211315_R1

/-!
Credit: @ihor-sokoliuk. Work in units of the interval width. Each
internal grid point needs a pair of witnesses, one in each incident
closed bin. Thus each bin supplies at most two witnesses. Equality at
a common endpoint is allowed, including the same fraction on both sides.
-/

namespace OMA.R_mo_211315_R1_H3_R2

open OMA.S_mo_211315 Finset

/-- Sharp lower bounds from the last bin. -/
def H1 : Prop :=
  ∀ D Q : ℕ, (D = 1000000 ∧ Q = 2000083) ∨ (D = 10000000 ∧ Q = 20000161) →
    ∀ p q : ℕ, p.Prime → q.Prime → p < q → (D-1)*q ≤ D*p → Q ≤ q

/-- Bounded integer tests at each internal grid point. A pair of ratios
can be chosen independently of the pairs at the other grid points. -/
def H2 : Prop :=
  ∀ D Q : ℕ, (D = 1000000 ∧ Q = 2000083) ∨ (D = 10000000 ∧ Q = 20000161) →
    ∀ i : ℕ, i+1 < D →
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ Q ∧
        r.Prime ∧ s.Prime ∧ r < s ∧ s ≤ Q ∧
        i*q ≤ D*p ∧ D*p ≤ (i+1)*q ∧ (i+1)*s ≤ D*r ∧ D*r ≤ (i+2)*s ∧
        D*r*q ≤ D*p*s + q*s

/-- Two temporary endpoints make the extremal sets nonempty. If the
right and left extrema differ by more than one, the open gap contains
a closed unit interval strictly crossing the grid point. -/
lemma crossing (S : Finset ℝ) (c : ℝ)
    (hit : ∀ x : ℝ, c-1 < x → x < c → ∃ z ∈ S, x ≤ z ∧ z ≤ x+1) :
    ∃ l ∈ S, ∃ r ∈ S, c-1 ≤ l ∧ l ≤ c ∧ c ≤ r ∧ r ≤ c+1 ∧ r ≤ l+1 := by
  let A := insert (c-1) (S.filter (· ≤ c))
  let B := insert (c+1) (S.filter (c ≤ ·))
  have a : c-1 ∈ A := mem_insert_self _ _
  have b : c+1 ∈ B := mem_insert_self _ _
  obtain ⟨l, hl, left⟩ := exists_max_image A id ⟨_,a⟩
  obtain ⟨r, hr, right⟩ := exists_min_image B id ⟨_,b⟩
  have ll : c-1 ≤ l := left _ a
  have rr : r ≤ c+1 := right _ b
  have gap : r ≤ l+1 := by
    by_contra! bad
    obtain ⟨z, hz, lo, hi⟩ := hit ((l+r-1)/2) (by linarith) (by linarith)
    rcases le_total z c with h | h
    · have le : z ≤ l := left _ (mem_insert_of_mem (mem_filter.mpr ⟨hz,h⟩))
      linarith
    · have le : r ≤ z := right _ (mem_insert_of_mem (mem_filter.mpr ⟨hz,h⟩))
      linarith
  by_cases center : c ∈ S
  · exact ⟨c, center, c, center, by linarith, le_rfl, le_rfl, by linarith, by linarith⟩
  rcases mem_insert.mp hl with h | h
  · rcases mem_insert.mp hr with h' | h'
    · linarith
    · have ⟨mem, le⟩ := mem_filter.mp h'
      exact (center ((show r = c by linarith) ▸ mem)).elim
  obtain ⟨lm, le⟩ := mem_filter.mp h
  rcases mem_insert.mp hr with h' | h'
  · exact (center ((show l = c by linarith) ▸ lm)).elim
  obtain ⟨rm, ge⟩ := mem_filter.mp h'
  exact ⟨l, lm, r, rm, ll, le, ge, rr, gap⟩

lemma grid (D : ℕ) (S : Finset ℝ) :
    (∀ x : ℝ, 0 < x → x+1 < D → ∃ z ∈ S, x ≤ z ∧ z ≤ x+1) ↔
    ∀ i : ℕ, i+1 < D → ∃ l ∈ S, ∃ r ∈ S, (i : ℝ) ≤ l ∧ l ≤ i+1 ∧
      (i : ℝ)+1 ≤ r ∧ r ≤ i+2 ∧ r ≤ l+1 := by
  constructor
  · intro hit i hi
    have cap : (i : ℝ) + 2 ≤ D := by exact_mod_cast (show i+2 ≤ D by omega)
    obtain ⟨l, hl, r, hr, a,b,c,d,e⟩ := crossing S (i+1) (fun x hx he =>
      hit x (by linarith [(Nat.cast_nonneg (α := ℝ) i)]) (by linarith))
    exact ⟨l, hl, r, hr, by linarith, b, c, by linarith, e⟩
  · intro cert x hx he
    let i := ⌊x⌋₊
    have lo : (i : ℝ) ≤ x := Nat.floor_le hx.le
    have hi : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
    have valid : i+1 < D := by exact_mod_cast (show (i : ℝ)+1 < D by linarith)
    obtain ⟨l, hl, r, hr, a,b,c,d,e⟩ := cert i valid
    rcases le_total x l with h | h
    · exact ⟨l,hl,h,by linarith⟩
    · exact ⟨r,hr,by linarith,by linarith⟩

/-- Finite set of scaled fractions. Both primes are automatically
bounded, since only ratios strictly smaller than one can occur. -/
lemma scaled (D Q : ℕ) (hd : 0 < D) :
    ∃ S : Finset ℝ,
      (∀ z, z ∈ S ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ Q ∧
        z = (D : ℝ)*p/q) ∧
      (Covers (1/(D : ℝ)) Q ↔
        ∀ x : ℝ, 0 < x → x+1 < D → ∃ z ∈ S, x ≤ z ∧ z ≤ x+1) := by
  classical
  let P := ((range (Q+1)) ×ˢ (range (Q+1))).filter (fun t : ℕ × ℕ =>
    t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2)
  let S := P.image (fun t => (D : ℝ)*t.1/t.2)
  have mem (z) : z ∈ S ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ Q ∧
      z = (D : ℝ)*p/q := by
    simp only [S, P, mem_image, Prod.exists, mem_filter, mem_product, mem_range]
    constructor
    · rintro ⟨p,q,⟨⟨_,b⟩,hp,hq,lt⟩,rfl⟩
      exact ⟨p,q,hp,hq,lt,by omega,rfl⟩
    · rintro ⟨p,q,hp,hq,lt,b,rfl⟩
      exact ⟨p,q,⟨⟨by omega,by omega⟩,hp,hq,lt⟩,rfl⟩
  have dp : (0 : ℝ) < D := by exact_mod_cast hd
  refine ⟨S, mem, ?_⟩
  constructor
  · intro cov x hx he
    have endpt : x/D + 1/(D : ℝ) < 1 := by rw [← add_div, div_lt_one dp]; exact he
    obtain ⟨p,q,hp,hq,b,lo,hi⟩ := cov _ (div_pos hx dp) endpt
    have qp : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have pq : p < q := by exact_mod_cast (div_lt_one qp).mp (hi.trans_lt endpt)
    rw [← add_div] at hi
    refine ⟨_, (mem _).mpr ⟨p,q,hp,hq,pq,b,rfl⟩, ?_, ?_⟩
    · rw [mul_comm, mul_div_right_comm]
      exact (div_le_iff₀ dp).mp lo
    · rw [mul_comm, mul_div_right_comm]
      exact (le_div_iff₀ dp).mp hi
  · intro hit x hx he
    have endpt : x*D + 1 < D := by
      have e := mul_lt_mul_of_pos_right he dp
      rwa [add_mul, div_mul_cancel₀ _ dp.ne', one_mul] at e
    obtain ⟨z,hz,lo,hi⟩ := hit _ (mul_pos hx dp) endpt
    obtain ⟨p,q,hp,hq,_,b,rfl⟩ := (mem z).mp hz
    rw [mul_comm (D : ℝ), mul_div_right_comm] at lo hi
    refine ⟨p,q,hp,hq,b,le_of_mul_le_mul_right lo dp,?_⟩
    apply le_of_mul_le_mul_right _ dp
    rwa [add_mul, div_mul_cancel₀ _ dp.ne']

lemma cross {D i p q r s : ℕ} (hq : q.Prime) (hs : s.Prime) :
    ((i : ℝ) ≤ (D : ℝ)*p/q ∧ (D : ℝ)*p/q ≤ i+1 ∧ (i : ℝ)+1 ≤ (D : ℝ)*r/s ∧
      (D : ℝ)*r/s ≤ i+2 ∧ (D : ℝ)*r/s ≤ (D : ℝ)*p/q+1) ↔
    (i*q ≤ D*p ∧ D*p ≤ (i+1)*q ∧ (i+1)*s ≤ D*r ∧ D*r ≤ (i+2)*s ∧
      D*r*q ≤ D*p*s+q*s) := by
  have qp : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have sp : (0 : ℝ) < s := by exact_mod_cast hs.pos
  have gap : (D : ℝ)*r/s ≤ (D : ℝ)*p/q+1 ↔ D*r*q ≤ D*p*s+q*s := by
    rw [← div_self qp.ne', ← add_div, div_le_div_iff₀ sp qp, add_mul]
    norm_cast
  rw [gap, le_div_iff₀ qp, div_le_iff₀ qp, le_div_iff₀ sp, div_le_iff₀ sp]
  norm_cast

/-- An exact integer certificate, including equality in the gap bound. -/
lemma certificate (D Q : ℕ) (hd : 0 < D) :
    Covers (1/(D : ℝ)) Q ↔
    ∀ i : ℕ, i+1 < D →
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ Q ∧
        r.Prime ∧ s.Prime ∧ r < s ∧ s ≤ Q ∧
        i*q ≤ D*p ∧ D*p ≤ (i+1)*q ∧ (i+1)*s ≤ D*r ∧ D*r ≤ (i+2)*s ∧
        D*r*q ≤ D*p*s + q*s := by
  obtain ⟨S, mem, eq⟩ := scaled D Q hd
  rw [eq, grid D S]
  constructor
  · intro h i hi
    obtain ⟨l, hl, u, hu, gap⟩ := h i hi
    obtain ⟨p,q,hp,hq,pq,bq,rfl⟩ := (mem l).mp hl
    obtain ⟨r,s,hr,hs,rs,bs,rfl⟩ := (mem u).mp hu
    exact ⟨p,q,r,s,hp,hq,pq,bq,hr,hs,rs,bs,(cross hq hs).mp gap⟩
  · intro h i hi
    obtain ⟨p,q,r,s,hp,hq,pq,bq,hr,hs,rs,bs,gap⟩ := h i hi
    exact ⟨_,(mem _).mpr ⟨p,q,hp,hq,pq,bq,rfl⟩,
      _,(mem _).mpr ⟨r,s,hr,hs,rs,bs,rfl⟩,(cross hq hs).mpr gap⟩

lemma last_bin {D N : ℕ} (hd : 2 ≤ D) (cov : Covers (1/(D : ℝ)) N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ N ∧ (D-1)*q ≤ D*p := by
  obtain ⟨_,_,p,q,_,_,_,_,hp,hq,lt,b,_,_,lo,_⟩ :=
    (certificate D N (by omega)).mp cov (D-2) (by omega)
  rw [show D-2+1 = D-1 by omega] at lo
  exact ⟨p,q,hp,hq,lt,b,lo⟩

lemma necessary (h : OMA.R_mo_211315_R1.H3) : H2 := by
  intro D Q cases
  have opt : Optimal D Q := by
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.1
    · exact h.2
  exact (certificate D Q (by omega)).mp opt.1

theorem main : H1 → H2 → OMA.R_mo_211315_R1.H3 := by
  intro cut bins
  have opt (D Q : ℕ) (cases : (D = 1000000 ∧ Q = 2000083) ∨
      (D = 10000000 ∧ Q = 20000161)) : Optimal D Q := by
    refine ⟨(certificate D Q (by omega)).mpr (bins D Q cases), ?_⟩
    intro N hN
    obtain ⟨p,q,hp,hq,lt,b,lo⟩ := last_bin (D := D) (N := N) (by omega) hN
    exact (cut D Q cases p q hp hq lt lo).trans b
  exact ⟨opt _ _ (Or.inl ⟨rfl,rfl⟩), opt _ _ (Or.inr ⟨rfl,rfl⟩)⟩

end OMA.R_mo_211315_R1_H3_R2
