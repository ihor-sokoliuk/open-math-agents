import OMAReductions.R_oeis_a230667_R1

/-!
# Distinct prime divisors across a hypothetical six-term run

Each forced multiple of 3 or 5 has at least two distinct prime divisors
besides that small divisor. The only prime that can occur at two positions
is 3. Thus the six positions collectively require at least nine distinct
prime divisors if the multiples of 3 and 5 overlap, and eleven otherwise.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a230667_R1_H2_R3
open OMA.S_oeis_a230667 Finset
open scoped Classical

def H1 : Prop := ∀ m : ℕ, 17 ≤ m → (m%20=3 ∨ m%20=17) →
    (∃ i < 6, 15 ∣ m+2*i) →
    9 ≤ ((range 6).biUnion fun i => (m+2*i).primeFactors).card →
    ¬ ∀ i : ℕ, i<6 → Good (m+2*i)

def H2 : Prop := ∀ m : ℕ, 17 ≤ m → (m%20=3 ∨ m%20=17) →
    (∀ i < 6, ¬ 15 ∣ m+2*i) →
    11 ≤ ((range 6).biUnion fun i => (m+2*i).primeFactors).card →
    ¬ ∀ i : ℕ, i<6 → Good (m+2*i)

theorem good_power {x d : ℕ} (hx : Good x) (hd : d ∣ x) :
    (2 : ZMod d)^x=2 := by
  have eq : (2 : ZMod x)^x=2 := by
    rcases hx with hp | ⟨hgt,he⟩
    · let _ : Fact x.Prime := ⟨hp⟩
      exact ZMod.pow_card _
    · have e := (ZMod.natCast_eq_natCast_iff' (2^(x-1)) 1 x).mpr
          (by simpa only [Nat.mod_eq_of_lt hgt] using he)
      push_cast at e
      calc
        (2 : ZMod x)^x = 2^(x-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ x)]
        _ = 2 := by rw [pow_succ,e,one_mul]
  have z := congrArg (ZMod.castHom hd (ZMod d)) eq
  simpa only [map_pow,map_ofNat] using z

theorem forbidden_squares {x : ℕ} (hx : Good x) (ho : x%2=1) :
    ¬ 9 ∣ x ∧ ¬ 25 ∣ x := by
  constructor
  · intro h
    have e := good_power hx h
    have hidx : x = 6*(x/6)+3 := by omega
    have elim : (2 : ZMod 9)^x=8 := by
      calc
        _ = (2 : ZMod 9)^(6*(x/6)+3) := congrArg _ hidx
        _ = 8 := by rw [pow_add,pow_mul,show (2 : ZMod 9)^6=1 by decide,one_pow,one_mul]; decide
    exact (by decide : (8 : ZMod 9) ≠ 2) (elim.symm.trans e)
  · intro h
    have e := good_power hx h
    have pow : (2 : ZMod 25)^x=2^(x%20) := by
      calc
        _ = (2 : ZMod 25)^(20*(x/20)+x%20) := congrArg _ (Nat.div_add_mod x 20).symm
        _ = _ := by rw [pow_add,pow_mul,show (2 : ZMod 25)^20=1 by decide,one_pow,one_mul]
    have r : x%20=5 ∨ x%20=15 := by omega
    rcases r with r | r <;> rw [r] at pow <;> norm_num at * <;> revert e <;> rw [pow] <;> decide

theorem no_single_prime_cofactor {x d r e : ℕ} (hx : Good x) (ho : x%2=1) (hgt : 15<x)
    (hd : d=3 ∨ d=5) (hr : r.Prime) (he : 0<e) (h : x=d*r^e) : False := by
  let _ : Fact r.Prime := ⟨hr⟩
  have rdiv : r ∣ x := h ▸ (dvd_pow_self r (by omega : e ≠ 0)).trans (dvd_mul_left _ _)
  have frob (j : ℕ) : (2 : ZMod r)^(r^j)=2 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  have z := good_power hx rdiv
  rw [h, Nat.mul_comm d, pow_mul, frob] at z
  have small : r ∣ 2^d-2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have le : 2 ≤ 2^d := by rcases hd with rfl|rfl <;> decide
    push_cast [Nat.cast_sub le]
    exact sub_eq_zero.mpr z
  have sqs := forbidden_squares hx ho
  have r2 : r ≠ 2 := fun hr2 => (by omega : ¬ 2∣x) (hr2 ▸ rdiv)
  have sq (ha : 2 ≤ e) : r^2 ∣ x := by
    exact h ▸ (pow_dvd_pow r ha).trans (dvd_mul_left _ _)
  have same : d=r → (d=3 ∧ 9∣x) ∨ (d=5 ∧ 25∣x) := by
    rintro rfl
    have dbl : d^2 ∣ x := by
      rw [h,pow_two]; exact Nat.mul_dvd_mul_left d (dvd_pow_self d (by omega))
    rcases hd with rfl|rfl <;> simp_all
  rcases hd with rfl | rfl
  · change r ∣ 2*3 at small
    rcases hr.dvd_mul.mp small with h2 | h3
    · exact r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
    · have hr3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3
      exact (same hr3.symm).elim (fun hh => sqs.1 hh.2) (fun hh => sqs.2 hh.2)
  · change r ∣ 2*(3*5) at small
    rcases hr.dvd_mul.mp small with h2 | h35
    · exact r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
    rcases hr.dvd_mul.mp h35 with h3 | h5
    · have hr3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3
      subst r
      by_cases one : e=1
      · subst e; norm_num at h; omega
      · exact sqs.1 (sq (by omega))
    · have hr5 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h5
      exact (same hr5.symm).elim (fun hh => sqs.1 hh.2) (fun hh => sqs.2 hh.2)

theorem extra_factors {x d : ℕ} (hx : Good x) (ho : x%2=1) (hgt : 15<x)
    (hd : d=3 ∨ d=5) (div : d∣x) :
    ∃ r ∈ x.primeFactors, ∃ s ∈ x.primeFactors, r≠d ∧ s≠d ∧ r≠s := by
  obtain ⟨y,hy⟩ := div
  have ygt : 1<y := by rcases hd with rfl | rfl <;> omega
  obtain ⟨r,hr,hry⟩ := Nat.exists_prime_and_dvd (by omega : y≠1)
  obtain ⟨e,k,hk,ek⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : y≠0) r hr.ne_one
  have epos : 0<e := by
    by_contra! he
    have : e=0 := by omega
    rw [this,pow_zero,one_mul] at ek
    exact hk (ek ▸ hry)
  have nk : k ≠ 1 := by
    intro he
    rw [he,mul_one] at ek
    exact no_single_prime_cofactor hx ho hgt hd hr epos (ek ▸ hy)
  obtain ⟨s,hs,hsk⟩ := Nat.exists_prime_and_dvd nk
  have sy : s∣y := ek ▸ hsk.trans (dvd_mul_left _ _)
  have yx : y∣x := hy ▸ dvd_mul_left _ _
  have sqs := forbidden_squares hx ho
  have nd : ¬ d∣y := by
    intro ddy
    have dd : d*d∣x := hy ▸ Nat.mul_dvd_mul_left d ddy
    rcases hd with rfl|rfl
    · exact sqs.1 dd
    · exact sqs.2 dd
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hry.trans yx,by omega⟩,
    s,Nat.mem_primeFactors.mpr ⟨hs,sy.trans yx,by omega⟩,
    fun h => nd (h ▸ hry), fun h => nd (h ▸ sy), fun h => hk (h ▸ hsk)⟩

/-- A shared prime must divide one of the five possible index differences.
The two endpoints cannot both be divisible by 5 in the prescribed classes. -/
theorem shared {m i j r : ℕ} (hm : m%20=3 ∨ m%20=17) (hi : i<6) (hj : j<6)
    (hne : i≠j) (hr : r.Prime) (hri : r∣m+2*i) (hrj : r∣m+2*j) : r=3 := by
  wlog hle : i<j generalizing i j
  · exact this hj hi (Ne.symm hne) hrj hri (by omega)
  have hd : r ∣ 2*(j-i) := by
    have d := Nat.dvd_sub hrj hri
    have e : m+2*j-(m+2*i)=2*(j-i) := by omega
    exact e ▸ d
  have r2 : r ≠ 2 := by rintro rfl; omega
  have rd : r ∣ j-i := (hr.dvd_mul.mp hd).resolve_left (fun h =>
    r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  have bound := Nat.le_of_dvd (by omega : 0<j-i) rd
  have small : r ≤ 5 := by omega
  have r4 : r ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hr
  have r5 : r ≠ 5 := by rintro rfl; omega
  have := hr.two_le
  omega

private lemma position_count {x : ℕ} (hx : Good x) (hgt : 15<x) (ho : x%2=1) :
    1 + (if 3∣x then 1 else 0) + (if 5∣x ∧ ¬3∣x then 2 else 0) ≤ (x.primeFactors.erase 3).card := by
  by_cases d3 : 3∣x
  · obtain ⟨r,hr,s,hs,rd,sd,rs⟩ := extra_factors hx ho hgt (Or.inl rfl) d3
    have small : ({r,s} : Finset ℕ) ⊆ x.primeFactors.erase 3 := by
      intro y hy
      rcases (by simpa using hy : y=r ∨ y=s) with rfl | rfl
      · exact mem_erase.mpr ⟨rd,hr⟩
      · exact mem_erase.mpr ⟨sd,hs⟩
    simpa [d3,rs] using card_le_card small
  by_cases d5 : 5∣x
  · obtain ⟨r,hr,s,hs,rd,sd,rs⟩ := extra_factors hx ho hgt (Or.inr rfl) d5
    have notThree (z : ℕ) (hz : z ∈ x.primeFactors) : z ≠ 3 :=
      fun h => d3 (h ▸ Nat.dvd_of_mem_primeFactors hz)
    have small : ({5,r,s} : Finset ℕ) ⊆ x.primeFactors.erase 3 := by
      intro y hy
      rcases (by simpa using hy : y=5 ∨ y=r ∨ y=s) with rfl | rfl | rfl
      · exact mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,d5,by omega⟩⟩
      · exact mem_erase.mpr ⟨notThree _ hr,hr⟩
      · exact mem_erase.mpr ⟨notThree _ hs,hs⟩
    simpa [d3,d5,rd.symm,sd.symm,rs] using card_le_card small
  · obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : x≠1)
    have mem : r ∈ x.primeFactors.erase 3 := mem_erase.mpr
      ⟨fun h => d3 (h ▸ rd),Nat.mem_primeFactors.mpr ⟨hr,rd,by omega⟩⟩
    have pos := card_pos.mpr (show (x.primeFactors.erase 3).Nonempty from ⟨r,mem⟩)
    simpa [d3,d5] using pos

theorem factor_count {m : ℕ} (hm : 17 ≤ m) (hc : m%20=3 ∨ m%20=17)
    (good : ∀ i : ℕ, i<6 → Good (m+2*i)) :
    (if ∃ i : Fin 6, 15∣m+2*i.val then 9 else 11) ≤
      ((range 6).biUnion fun i => (m+2*i).primeFactors).card := by
  let D (i : ℕ) := (m+2*i).primeFactors.erase 3
  let U := (range 6).biUnion fun i => (m+2*i).primeFactors
  let V := (range 6).biUnion D
  let wt (z : ℕ) := 1 + (if 3∣z then 1 else 0) + (if 5∣z ∧ ¬3∣z then 2 else 0)
  have disj : (range 6 : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro r hri hrj
    obtain ⟨nr,ri⟩ := mem_erase.mp hri
    have rj := (mem_erase.mp hrj).2
    exact nr (shared hc (mem_range.mp hi) (mem_range.mp hj) hij (Nat.prime_of_mem_primeFactors ri)
      (Nat.dvd_of_mem_primeFactors ri) (Nat.dvd_of_mem_primeFactors rj))
  have low : (∑ i ∈ range 6, wt (m+2*i)) ≤ V.card := by
    rw [show V=(range 6).biUnion D from rfl,Finset.card_biUnion disj]
    exact sum_le_sum fun i hi => position_count (good i (mem_range.mp hi)) (by omega) (by omega)
  have three : 3 ∈ U := by
    exact mem_biUnion.mpr ⟨m%3,mem_range.mpr (by omega),
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three,by omega,by omega⟩⟩
  have notThree : 3 ∉ V := by
    intro h
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    exact (mem_erase.mp h).1 rfl
  have sub : insert 3 V ⊆ U := by
    apply insert_subset three
    intro r hr
    obtain ⟨i,hi,hri⟩ := mem_biUnion.mp hr
    exact mem_biUnion.mpr ⟨i,hi,(mem_erase.mp hri).2⟩
  have room := card_le_card sub
  rw [card_insert_of_notMem notThree] at room
  let z : Fin 60 := ⟨m%60,by omega⟩
  have wz (i : ℕ) : wt (m+2*i)=wt (z.val+2*i) := by
    have eq3 : (3∣m+2*i) ↔ 3∣z.val+2*i := by dsimp [z]; omega
    have eq5 : (5∣m+2*i) ↔ 5∣z.val+2*i := by dsimp [z]; omega
    simp [wt,eq3,eq5]
  have table : ∀ z : Fin 60, z.val%20=3 ∨ z.val%20=17 →
      (if ∃ i : Fin 6, 15∣z.val+2*i.val then 9 else 11) =
      (∑ i ∈ range 6, wt (z.val+2*i)) + 1 := by
    dsimp [wt]
    decide
  have logic : (∃ i : Fin 6, 15∣m+2*i.val) ↔ ∃ i : Fin 6, 15∣z.val+2*i.val := by
    constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i,by dsimp [z] at *; omega⟩
  change _ ≤ U.card
  rw [if_congr logic rfl rfl,table z (by simpa only [z,Nat.mod_mod_of_dvd m (by decide : 20∣60)] using hc)]
  have eqs : (∑ i ∈ range 6, wt (m+2*i)) = ∑ i ∈ range 6, wt (z.val+2*i) := sum_congr rfl fun i _ => wz i
  omega

theorem main : H1 → H2 → OMA.R_oeis_a230667_R1.H2 := by
  intro overlap separate m hm hc good
  have bound := factor_count hm hc good
  by_cases h : ∃ i : Fin 6, 15∣m+2*i.val
  · rw [if_pos h] at bound
    obtain ⟨i,hi⟩ := h
    exact overlap m hm hc ⟨i.val,i.isLt,hi⟩ bound good
  · rw [if_neg h] at bound
    exact separate m hm hc (fun i hi hd => h ⟨⟨i,hi⟩,hd⟩) bound good

end OMA.R_oeis_a230667_R1_H2_R3

