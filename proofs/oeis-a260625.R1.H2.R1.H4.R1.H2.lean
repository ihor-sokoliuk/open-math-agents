import OMAReductions.R_oeis_a260625_R1_H2_R1_H4_R1

/-! Parity restrictions and exact bounded square tests for the primitive slope. -/
namespace OMA.R_oeis_a260625_R1_H2_R1_H4_R1

section
def Candidate (m y z d q : ℕ) : Prop := y∈Finset.Icc 1 (Nat.sqrt m) ∧ z∈Finset.Icc 1 y ∧ d∈((3*y+13*z)*y*z).divisors ∧
    let k := (3*y+13*z)*y*z/d
    let bound := min (Nat.nthRoot 4 m) (Nat.sqrt (Nat.sqrt (m-1-y^2-z^2)/k))
    let s := (q^2*k)^2+y^2+z^2
    let a := y*z*q^2+d
    q∈Finset.Icc 1 bound ∧ q%2=1 ∧ d.Coprime q ∧
    ((k%2=1 ∧ y%2=1 ∧ z%2=1) ∨ (k%4=2 ∧ y%2=1 ∧ z%2=1) ∨
      (k%2=1 ∧ y%4=2 ∧ z%2=1) ∨ (k%2=1 ∧ y%2=1 ∧ z%4=2)) ∧
    ((y*z+d)%8=0 ∨ (y*z+d)%8=1 ∨ (y*z+d)%8=4) ∧
    s < m ∧ (Nat.sqrt a)^2=a ∧ (Nat.sqrt (m-s))^2=m-s

def Witness (m y z d q w p k : ℕ) : Prop := 0 < z ∧ z ≤ y ∧ 0 < q ∧ 0 < k ∧ 0 < d ∧ p.Coprime q ∧
    p^2=y*z*q^2+d ∧ k*d=(3*y+13*z)*y*z ∧ m=(q^2*k)^2+y^2+z^2+w^2
end

section
def Pattern (x y z w : ℕ) : Prop :=
  (x%4=2 ∧ y%2=1 ∧ z%2=1 ∧ w%2=1) ∨
  (x%2=1 ∧ y%4=2 ∧ z%2=1 ∧ w%2=1) ∨
  (x%2=1 ∧ y%2=1 ∧ z%4=2 ∧ w%2=1) ∨
  (x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ w%4=2)

def FirstThree (k y z : ℕ) : Prop :=
  (k%2=1 ∧ y%2=1 ∧ z%2=1) ∨ (k%4=2 ∧ y%2=1 ∧ z%2=1) ∨
  (k%2=1 ∧ y%4=2 ∧ z%2=1) ∨ (k%2=1 ∧ y%2=1 ∧ z%4=2)

def oct (a : ℕ) : Fin 8 := ⟨a%8,Nat.mod_lt _ (by decide)⟩

theorem oct_congr (a : ℕ) : (oct a).val ≡ a [MOD 8] := by
  simp [oct,Nat.ModEq]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem pattern_of_sum (x y z w : ℕ) (sum : (x^2+y^2+z^2+w^2)%8=7) :
    Pattern x y z w := by
  have table : ∀ a b c d : Fin 8, (a.val^2+b.val^2+c.val^2+d.val^2)%8=7 →
      Pattern a.val b.val c.val d.val := by unfold Pattern;decide +kernel
  have rel := ((((oct_congr x).pow 2).add ((oct_congr y).pow 2)).add
    ((oct_congr z).pow 2)).add ((oct_congr w).pow 2)
  have r := table (oct x) (oct y) (oct z) (oct w) (Eq.trans rel sum)
  simpa only [Pattern,oct,Nat.mod_mod_of_dvd _ (by decide : 2∣8),
    Nat.mod_mod_of_dvd _ (by decide : 4∣8)] using r

theorem odd_q {q k : ℕ} (h : (q^2*k)%4≠0) :
    q%2=1 ∧ (q^2*k)%2=k%2 ∧ (q^2*k)%4=k%4 := by
  have table : ∀ a b : Fin 8, (a.val^2*b.val)%4≠0 →
    a.val%2=1 ∧ (a.val^2*b.val)%2=b.val%2 ∧ (a.val^2*b.val)%4=b.val%4 := by decide
  have rel := ((oct_congr q).pow 2).mul (oct_congr k)
  have four := rel.of_dvd (by decide : 4∣8)
  have two := rel.of_dvd (by decide : 2∣8)
  have r := table (oct q) (oct k) (fun bad => h (Eq.trans (Eq.symm four) bad))
  change (oct q).val%2=1 ∧ _ at r
  obtain ⟨hq,a,b⟩ := r
  have simp2 (n : ℕ) : (oct n).val%2=n%2 := (oct_congr n).of_dvd (by decide : 2∣8)
  have simp4 (n : ℕ) : (oct n).val%4=n%4 := (oct_congr n).of_dvd (by decide : 4∣8)
  exact ⟨(simp2 q).symm.trans hq,two.symm.trans (a.trans (simp2 k)),
    four.symm.trans (b.trans (simp4 k))⟩

theorem pattern_slope {q k y z w : ℕ} (pat : Pattern (q^2*k) y z w) :
    q%2=1 ∧ FirstThree k y z ∧ 0 < w := by
  have nx : (q^2*k)%4≠0 := by
    unfold Pattern at pat
    omega
  obtain ⟨oddq,two,four⟩ := odd_q nx
  unfold Pattern at pat
  rw [two,four] at pat
  refine ⟨oddq,?_,?_⟩
  · unfold FirstThree
    omega
  · omega

theorem local_square {p y z q d : ℕ} (oddq : q%2=1) (hp : p^2=y*z*q^2+d) :
    (y*z+d)%8=0 ∨ (y*z+d)%8=1 ∨ (y*z+d)%8=4 := by
  have tab : ∀ j : Fin 8, j.val%2=1 → j.val^2%8=1 := by decide
  have root : q^2 ≡ 1 [MOD 8] := by
    have o : (oct q).val%2=1 := Eq.trans ((oct_congr q).of_dvd (by decide : 2∣8)) oddq
    exact ((oct_congr q).pow 2).symm.trans (tab _ o)
  have re : p^2 ≡ y*z+d [MOD 8] := by
    rw [hp]
    simpa using ((Nat.ModEq.refl (y*z)).mul root).add (Nat.ModEq.refl d)
  have checks : ∀ j : Fin 8, j.val^2%8=0 ∨ j.val^2%8=1 ∨ j.val^2%8=4 := by decide
  have final : (oct p).val^2%8=(y*z+d)%8 := ((oct_congr p).pow 2).trans re
  simpa only [←final] using checks (oct p)
end

section
open Finset

theorem coprime_replace {p q d c : ℕ} (eq : p^2=c*q^2+d) :
    p.Coprime q ↔ d.Coprime q := by
  rw [←Nat.coprime_pow_left_iff (by decide : 0 < 2) p q,eq]
  exact Nat.add_coprime_iff_right ⟨c*q,by ring⟩

theorem reconstruct {m y z d q : ℕ} (h : Candidate m y z d q) :
    ∃ w p k, Witness m y z d q w p k := by
  obtain ⟨hy,hz,hd,hq,_,cop,_,_,lt,sp,sw⟩ := h
  let a := (3*y+13*z)*y*z
  let k := a/d
  let s := (q^2*k)^2+y^2+z^2
  let v := y*z*q^2+d
  have dd : d∣a := Nat.dvd_of_mem_divisors hd
  have pos : 0 < a := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)
  have pp : 0 < d := Nat.pos_of_mem_divisors hd
  have kp : 0 < k := Nat.div_pos (Nat.le_of_dvd pos dd) pp
  change (Nat.sqrt v)^2=v at sp
  change (Nat.sqrt (m-s))^2=m-s at sw
  change s < m at lt
  refine ⟨Nat.sqrt (m-s),Nat.sqrt v,k,(mem_Icc.mp hz).1,(mem_Icc.mp hz).2,
    (mem_Icc.mp hq).1,kp,pp,(coprime_replace sp).mpr cop,sp,Nat.div_mul_cancel dd,?_⟩
  change m=s+(Nat.sqrt (m-s))^2
  omega

/-- Once y,z,d,q are fixed, all the eliminated coordinates are unique. -/
theorem determined {m y z d q w p k : ℕ} (h : Witness m y z d q w p k) :
    k=(3*y+13*z)*y*z/d ∧ p=Nat.sqrt (y*z*q^2+d) ∧
    w=Nat.sqrt (m-((q^2*k)^2+y^2+z^2)) := by
  obtain ⟨_,_,_,_,hd,_,hp,div,eq⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [←div,Nat.mul_div_cancel _ hd]
  · rw [←hp,Nat.sqrt_eq']
  · have minus : m-((q^2*k)^2+y^2+z^2)=w^2 := by omega
    rw [minus,Nat.sqrt_eq']

theorem cap_bounds {m y z q k w : ℕ} (hk : 0 < k) (hw : 0 < w)
    (eq : m=(q^2*k)^2+y^2+z^2+w^2) :
    q^4 ≤ m ∧ q ≤ Nat.sqrt (Nat.sqrt (m-1-y^2-z^2)/k) := by
  have pos : 0 < w^2 := pow_pos hw 2
  have lim : (q^2*k)^2 ≤ m-1-y^2-z^2 := by omega
  have first : q^2 ≤ q^2*k := by simpa using (Nat.mul_le_mul_left (q^2) hk)
  have small : (q^2)^2 ≤ (q^2*k)^2 := Nat.pow_le_pow_left first 2
  constructor
  · calc
      q^4=(q^2)^2 := by ring
      _ ≤ (q^2*k)^2 := small
      _ ≤ m := by omega
  · exact Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hk).mpr (Nat.le_sqrt'.mpr lim))
end

section
open Finset

theorem forward {m y z d q w p k : ℕ} (mod : m%8=7) (h : Witness m y z d q w p k) :
    Candidate m y z d q := by
  have kval := (determined h).1
  obtain ⟨hz,zy,hq,hk,hd,cop,hp,div,eq⟩ := h
  have pat := pattern_of_sum (q^2*k) y z w (by rwa [←eq])
  obtain ⟨oddq,three,hw⟩ := pattern_slope pat
  obtain ⟨four,cap⟩ := cap_bounds hk hw eq
  have minBound : q ≤ min (Nat.nthRoot 4 m) (Nat.sqrt (Nat.sqrt (m-1-y^2-z^2)/k)) :=
    le_min ((Nat.le_nthRoot_iff (by decide : 4≠0)).mpr four) cap
  have ybound : y ≤ Nat.sqrt m := Nat.le_sqrt'.mpr (by omega)
  have ypositive : 0 < y := hz.trans_le zy
  have member : d∈((3*y+13*z)*y*z).divisors :=
    Nat.mem_divisors.mpr ⟨⟨k,by rw [←div,mul_comm]⟩,by positivity⟩
  refine ⟨mem_Icc.mpr ⟨ypositive,ybound⟩,mem_Icc.mpr ⟨hz,zy⟩,member,?_⟩
  dsimp only
  rw [←kval]
  refine ⟨mem_Icc.mpr ⟨hq,minBound⟩,oddq,(coprime_replace hp).mp cop,three,
    local_square oddq hp,?_,?_,?_⟩
  · have : 0 < w^2 := pow_pos hw 2
    omega
  · rw [←hp,Nat.sqrt_eq']
  · rw [show m-((q^2*k)^2+y^2+z^2)=w^2 by omega,Nat.sqrt_eq']

theorem transfer : H2 := by
  intro m y z d q hm
  exact ⟨reconstruct,fun ⟨w,p,k,h⟩ => forward hm h⟩

theorem converse : OMA.R_oeis_a260625_R1_H2_R1.H4 → H1 := by
  intro all m sf hm large
  obtain ⟨y,z,w,p,q,k,d,h⟩ := all m sf hm large
  exact ⟨y,z,d,q,forward hm h⟩

theorem coverage_iff : H1 ↔ OMA.R_oeis_a260625_R1_H2_R1.H4 := ⟨fun h => main h transfer,converse⟩
end

section
instance instCandidateDecidable (m y z d q : ℕ) : Decidable (Candidate m y z d q) := by
  unfold Candidate
  infer_instance

def scan (s : Finset ℕ) (f : ℕ → Bool) : Bool := decide ((s.filter fun a => f a=true).Nonempty)

theorem scan_iff (s : Finset ℕ) (f : ℕ → Bool) :
    scan s f=true ↔ ∃ a∈s, f a=true := by
  simp only [scan,decide_eq_true_eq,Finset.filter_nonempty_iff]

def candidatesExist (m : ℕ) : Bool :=
  scan (Finset.Icc 1 (Nat.sqrt m)) fun y => scan (Finset.Icc 1 y) fun z =>
    scan ((3*y+13*z)*y*z).divisors fun d =>
      scan (Finset.Icc 1 (min (Nat.nthRoot 4 m) (Nat.sqrt (Nat.sqrt (m-1-y^2-z^2)/
        ((3*y+13*z)*y*z/d))))) fun q => decide (Candidate m y z d q)

theorem search_iff (m : ℕ) :
    candidatesExist m=true ↔ ∃ y z d q, Candidate m y z d q := by
  simp only [candidatesExist,scan_iff,decide_eq_true_eq]
  refine ⟨fun ⟨y,_,z,_,d,_,q,_,ok⟩ => ⟨y,z,d,q,ok⟩,?_⟩
  rintro ⟨y,z,d,q,h⟩
  exact ⟨y,h.1,z,h.2.1,d,h.2.2.1,q,h.2.2.2.1,h⟩

theorem executable_iff {m : ℕ} (hm : m%8=7) :
    candidatesExist m=true ↔ ∃ y z w p q k d, Witness m y z d q w p k := by
  rw [search_iff]
  constructor
  · rintro ⟨y,z,d,q,h⟩
    obtain ⟨w,p,k,ok⟩ := reconstruct h
    exact ⟨y,z,w,p,q,k,d,ok⟩
  · rintro ⟨y,z,w,p,q,k,d,h⟩
    exact ⟨y,z,d,q,forward hm h⟩
end

section
open Finset

def product (y z : ℕ) := (3*y+13*z)*y*z
def budget (m y z : ℕ) := Nat.sqrt (m-1-y^2-z^2)
def cap (m y z k : ℕ) := min (Nat.nthRoot 4 m) (Nat.sqrt (budget m y z/k))
def screen (m y z d q k : ℕ) : Prop :=
  let s := (q^2*k)^2+y^2+z^2
  let a := y*z*q^2+d
  q%2=1 ∧ d.Coprime q ∧ FirstThree k y z ∧
    ((y*z+d)%8=0 ∨ (y*z+d)%8=1 ∨ (y*z+d)%8=4) ∧
    s < m ∧ (Nat.sqrt a)^2=a ∧ (Nat.sqrt (m-s))^2=m-s

instance screenDecidable (m y z d q k : ℕ) : Decidable (screen m y z d q k) := by
  unfold screen FirstThree
  infer_instance

theorem candidate_parts (m y z d q : ℕ) :
    Candidate m y z d q ↔ y∈Icc 1 (Nat.sqrt m) ∧ z∈Icc 1 y ∧ d∈(product y z).divisors ∧
      q∈Icc 1 (cap m y z (product y z/d)) ∧ screen m y z d q (product y z/d) := Iff.rfl

theorem complements {a k d : ℕ} (eq : k*d=a) (hk : 0 < k) (hd : 0 < d) :
    a/d=k ∧ a/k=d := by
  constructor
  · rw [←eq,Nat.mul_div_cancel _ hd]
  · rw [←eq,mul_comm,Nat.mul_div_cancel _ hk]

/-- This version avoids constructing the divisor finset of the (potentially
large) product. First try k only up to the residual square-root budget. -/
def boundedSearch (m : ℕ) : Bool :=
  scan (Icc 1 (Nat.sqrt m)) fun y => scan (Icc 1 y) fun z => scan (Icc 1 (budget m y z)) fun k =>
    decide (k∣product y z) && (scan (Icc 1 (cap m y z k)) fun q => decide (screen m y z (product y z/k) q k))

theorem fast_iff (m : ℕ) :
    boundedSearch m=true ↔ ∃ y z d q, Candidate m y z d q := by
  simp only [boundedSearch,scan_iff,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,z,hz,k,hk,dvd,q,hq,ok⟩
    have ypos := (mem_Icc.mp hy).1
    have zpos := (mem_Icc.mp hz).1
    have kpos := (mem_Icc.mp hk).1
    have apos : 0 < product y z := by unfold product;positivity
    let d := product y z/k
    have dpos : 0 < d := Nat.div_pos (Nat.le_of_dvd apos dvd) kpos
    have eq : k*d=product y z := by rw [mul_comm];exact Nat.div_mul_cancel dvd
    have back := (complements eq kpos dpos).1
    have mem : d∈(product y z).divisors := Nat.mem_divisors.mpr
      ⟨⟨k,eq.symm.trans (mul_comm _ _)⟩,apos.ne'⟩
    exact ⟨y,z,d,q,(candidate_parts m y z d q).mpr ⟨hy,hz,mem,back.symm ▸ hq,back.symm ▸ ok⟩⟩
  · rintro ⟨y,z,d,q,h⟩
    obtain ⟨hy,hz,hd,hq,ok⟩ := (candidate_parts m y z d q).mp h
    let k := product y z/d
    have dd := Nat.dvd_of_mem_divisors hd
    have apos : 0 < product y z := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)
    have dpos := Nat.pos_of_mem_divisors hd
    have kpos : 0 < k := Nat.div_pos (Nat.le_of_dvd apos dd) dpos
    have eq : k*d=product y z := Nat.div_mul_cancel dd
    have qpos := (mem_Icc.mp hq).1
    have qcap : q ≤ Nat.sqrt (budget m y z/k) := (mem_Icc.mp hq).2.trans (min_le_right _ _)
    have qb := (Nat.le_div_iff_mul_le kpos).mp (Nat.le_sqrt'.mp qcap)
    have kb : k ≤ budget m y z := (by simpa using Nat.mul_le_mul_right k (show 1 ≤ q^2 from pow_pos (show 0 < q from qpos) 2) : k ≤ q^2*k).trans qb
    have back := (complements eq kpos dpos).2
    exact ⟨y,hy,z,hz,k,mem_Icc.mpr ⟨kpos,kb⟩,⟨d,eq.symm⟩,q,hq,back.symm ▸ ok⟩

theorem decision_equivalence {m : ℕ} (hm : m%8=7) :
    boundedSearch m=true ↔ ∃ y z w p q k d, Witness m y z d q w p k :=
  ((fast_iff m).trans (search_iff m).symm).trans (executable_iff hm)

/-- Exercise the executable search at the smallest input in its residue class. -/
theorem sample_search : boundedSearch 7=true := by decide +kernel

/-- A tail witness with nontrivial denominator. -/
theorem sample_seventeen : Witness 131079 54 11 181170 17 211 594 1 := by
  unfold Witness
  decide
end

end OMA.R_oeis_a260625_R1_H2_R1_H4_R1

theorem OMA.solution : OMA.R_oeis_a260625_R1_H2_R1_H4_R1.H2 := OMA.R_oeis_a260625_R1_H2_R1_H4_R1.transfer
