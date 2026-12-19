import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Excluding the branch with prescribed factors through 53

For 51106575 and its admissible extensions, every integer from 51 up to a
third of the number is a sum of distinct divisors. The small possible
excesses are eliminated by a residual divisibility test on the prefix
before the final prime. All finite checks use kernel reduction.

The use of intervals of divisor sums is inspired by earlier team notes
for this branch. The digit argument and the two-remainder obstruction
below are independent of the earlier certificates.
-/

namespace OMA.Branch53
open Finset

def Rep (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

def Rich (m : ℕ) : Prop :=
  51106575 ∣ m ∧ 0 < m ∧ ∀ t, 51 ≤ t → 3*t ≤ m → Rep m t

theorem Rep.extend {m t n : ℕ} (h : Rep m t) (hd : m ∣ n) : Rep n t := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun d h => dvd_trans (hs d h) hd,he⟩

theorem Rep.scale_add {m u v p : ℕ} (hp : 0 < p) (h : Rep m u)
    (hv : ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ ¬ p ∣ d) ∧ ∑ d ∈ s, d = v) :
    Rep (m*p) (u*p + v) := by
  obtain ⟨s,hs,hu⟩ := h
  obtain ⟨t,ht,he⟩ := hv
  have hd : Disjoint (s.image (· * p)) t := by
    rw [Finset.disjoint_left]
    intro d hd hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact (ht _ hm).2 (dvd_mul_left _ _)
  refine ⟨s.image (· * p) ∪ t,?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact Nat.mul_dvd_mul_right (hs a ha) _
    · exact dvd_mul_of_dvd_left (ht d h).1 _
  · rw [sum_union hd,sum_image,← sum_mul,hu,he]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp h

def Seed (b t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 51106575 ∧ d ≤ b) ∧ ∑ d ∈ s, d = t

def grow : ℕ → ℕ → List ℕ → Bool
  | _, h, [] => decide (51106575 ≤ 3*h)
  | b, h, d::ds =>
    decide (d ∣ 51106575 ∧ b < d ∧ d + 50 ≤ h) && grow d (h+d) ds

theorem grow_ok {l : List ℕ} {b h : ℕ} (hg : grow b h l = true)
    (hs : ∀ t, 51 ≤ t → t ≤ h → Seed b t) :
    ∀ t, 51 ≤ t → 3*t ≤ 51106575 → Rep 51106575 t := by
  induction l generalizing b h with
  | nil =>
    simp [grow] at hg
    intro t ht hb
    obtain ⟨s,hd,he⟩ := hs t ht (by omega)
    exact ⟨s,fun d h => (hd d h).1,he⟩
  | cons d ds ih =>
    simp only [grow,Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨⟨hd,hb,hh⟩,hg⟩ := hg
    apply ih hg
    intro t ht he
    by_cases h' : t ≤ h
    · obtain ⟨s,h1,h2⟩ := hs t ht h'
      exact ⟨s,fun x hx => ⟨(h1 x hx).1,(h1 x hx).2.trans hb.le⟩,h2⟩
    · obtain ⟨s,h1,h2⟩ := hs (t-d) (by omega) (by omega)
      have hn : d ∉ s := fun h => hb.not_ge (h1 d h).2
      refine ⟨insert d s,?_,?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact ⟨hd,le_rfl⟩
        · exact ⟨(h1 x hx).1,(h1 x hx).2.trans hb.le⟩
      · rw [sum_insert hn,h2]
        omega

def seeds (t : ℕ) : List (List ℕ) → Bool
  | [] => true
  | l::ls => decide (l.Nodup ∧ (∀ d ∈ l, d ∣ 51106575 ∧ d ≤ 43) ∧ l.sum = t) &&
    seeds (t+1) ls

theorem seeds_ok {ls : List (List ℕ)} {t : ℕ} (h : seeds t ls = true) :
    ∀ x, t ≤ x → x < t+ls.length → Seed 43 x := by
  induction ls generalizing t with
  | nil => simp only [List.length_nil]; intros; omega
  | cons l ls ih =>
    simp only [seeds,Bool.and_eq_true,decide_eq_true_eq] at h
    intro x hx hb
    simp only [List.length_cons] at hb
    by_cases he : t=x
    · subst x
      refine ⟨l.toFinset,fun d hd => h.1.2.1 d (List.mem_toFinset.mp hd),?_⟩
      rw [List.sum_toFinset _ h.1.1]
      simpa using h.1.2.2
    · exact ih h.2 x (by omega) (by omega)

theorem base : Rich 51106575 := by
  refine ⟨dvd_refl _,by decide,?_⟩
  apply grow_ok (l := [53, 65, 69, 75, 115, 129, 159, 195, 215, 265, 299, 325, 345, 559, 575, 645, 689, 795, 897, 975, 989, 1075, 1219, 1325, 1495, 1677, 1725, 2067, 2279, 2795, 2967, 3225, 3445, 3657, 3975, 4485, 4945, 6095, 6837, 7475, 8385, 10335, 11395, 12857, 13975, 14835, 15847, 17225, 18285, 22425, 24725, 29627, 30475, 34185, 38571, 41925, 47541, 51675, 52417, 56975, 64285, 74175, 79235, 88881, 91425, 148135, 157251, 170925, 192855, 237705, 262085, 321425, 396175, 444405, 681421, 740675, 786255, 964275, 1188525, 1310425, 2044263, 2222025, 3407105, 3931275]) (b:=43) (h:=116) (by decide +kernel)
  have h := seeds_ok (ls := [[13, 15, 23], [1, 13, 15, 23], [13, 15, 25], [3, 13, 15, 23], [1, 3, 13, 15, 23], [5, 13, 15, 23], [1, 5, 13, 15, 23], [5, 13, 15, 25], [3, 5, 13, 15, 23], [1, 3, 5, 13, 15, 23], [3, 5, 13, 15, 25], [1, 3, 5, 13, 15, 25], [15, 23, 25], [3, 13, 23, 25], [1, 3, 13, 23, 25], [5, 13, 23, 25], [1, 5, 13, 23, 25], [5, 15, 23, 25], [3, 5, 13, 23, 25], [1, 3, 5, 13, 23, 25], [3, 5, 15, 23, 25], [1, 3, 5, 15, 23, 25], [1, 5, 13, 15, 39], [3, 13, 15, 43], [3, 5, 13, 15, 39], [13, 15, 23, 25], [1, 13, 15, 23, 25], [3, 13, 23, 39], [3, 13, 15, 23, 25], [1, 3, 13, 15, 23, 25], [5, 13, 15, 23, 25], [1, 5, 13, 15, 23, 25], [3, 5, 13, 23, 39], [3, 5, 13, 15, 23, 25], [1, 3, 5, 13, 15, 23, 25], [1, 3, 5, 15, 23, 39], [3, 5, 15, 25, 39], [1, 3, 5, 15, 25, 39], [3, 5, 15, 23, 43], [13, 15, 23, 39], [1, 13, 15, 23, 39], [13, 15, 25, 39], [3, 13, 15, 23, 39], [1, 3, 13, 15, 23, 39], [5, 13, 15, 23, 39], [1, 5, 13, 15, 23, 39], [5, 13, 15, 25, 39], [3, 5, 13, 15, 23, 39], [1, 3, 5, 13, 15, 23, 39], [3, 5, 13, 15, 25, 39], [1, 3, 5, 13, 15, 25, 39], [15, 23, 25, 39], [3, 13, 23, 25, 39], [1, 3, 13, 23, 25, 39], [5, 13, 23, 25, 39], [1, 5, 13, 23, 25, 39], [5, 15, 23, 25, 39], [3, 5, 13, 23, 25, 39], [1, 3, 5, 13, 23, 25, 39], [3, 5, 15, 23, 25, 39], [1, 3, 5, 15, 23, 25, 39], [3, 5, 13, 23, 25, 43], [1, 3, 5, 13, 23, 25, 43], [3, 5, 15, 23, 25, 43], [13, 15, 23, 25, 39], [1, 13, 15, 23, 25, 39]]) (t:=51) (by decide +kernel)
  exact fun x hx hb => h x hx (lt_of_le_of_lt hb (by decide))


def Digits (p : ℕ) : Prop :=
  ∀ i, i < p → ∃ l : List ℕ, l.Nodup ∧ (∀ d ∈ l, d ∣ 51106575 ∧ ¬p ∣ d) ∧
    l.sum ≤ 1000 ∧ l.sum % p = i

def checkDigits (p i : ℕ) : List (List ℕ) → Bool
  | [] => decide (p ≤ i)
  | l::ls => decide (l.Nodup ∧ (∀ d ∈ l, d ∣ 51106575 ∧ ¬p ∣ d) ∧
    l.sum ≤ 1000 ∧ l.sum % p = i) && checkDigits p (i+1) ls

theorem digits_ok {ls : List (List ℕ)} {p i : ℕ} (h : checkDigits p i ls = true) :
    ∀ j, i ≤ j → j < p → ∃ l : List ℕ, l.Nodup ∧ (∀ d ∈ l, d ∣ 51106575 ∧ ¬p ∣ d) ∧
      l.sum ≤ 1000 ∧ l.sum % p = j := by
  induction ls generalizing i with
  | nil => simp [checkDigits] at h; intros; omega
  | cons l ls ih =>
    simp only [checkDigits,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j hij hjp
    by_cases he : i=j
    · subst j
      exact ⟨l,h.1⟩
    · exact ih h.2 j (by omega) hjp

theorem small_digits {p : ℕ} (hp : p = 5 ∨ p = 13 ∨ p = 23 ∨ p = 43 ∨ p = 53) : Digits p := by
  intro j hj
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact digits_ok (p:=5) (i:=0) (ls:=[[], [1], [1, 3, 13], [3], [1, 3]]) (by decide +kernel) j (Nat.zero_le _) hj
  · exact digits_ok (p:=13) (i:=0) (ls:=[[], [1], [15], [3], [1, 3], [5], [1, 5], [5, 15], [3, 5], [1, 3, 5], [3, 5, 15], [1, 3, 5, 15], [25]]) (by decide +kernel) j (Nat.zero_le _) hj
  · exact digits_ok (p:=23) (i:=0) (ls:=[[], [1], [25], [3], [1, 3], [5], [1, 5], [5, 25], [3, 5], [1, 3, 5], [5, 13, 15], [1, 5, 13, 15], [5, 13, 15, 25], [13], [1, 13], [15], [3, 13], [1, 3, 13], [5, 13], [1, 5, 13], [5, 15], [3, 5, 13], [1, 3, 5, 13]]) (by decide +kernel) j (Nat.zero_le _) hj
  · exact digits_ok (p:=43) (i:=0) (ls:=[[], [1], [1, 3, 5, 13, 23], [3], [1, 3], [5], [1, 5], [3, 13, 15, 23, 39], [3, 5], [1, 3, 5], [13, 15, 25], [3, 13, 15, 23], [1, 3, 13, 15, 23], [13], [1, 13], [15], [3, 13], [1, 3, 13], [5, 13], [1, 5, 13], [5, 15], [3, 5, 13], [1, 3, 5, 13], [3, 5, 15], [1, 3, 5, 15], [25], [3, 23], [1, 3, 23], [13, 15], [1, 13, 15], [5, 25], [3, 13, 15], [1, 3, 13, 15], [5, 13, 15], [1, 5, 13, 15], [3, 13, 23, 39], [3, 5, 13, 15], [1, 3, 5, 13, 15], [15, 23], [3, 13, 23], [1, 3, 13, 23], [5, 13, 23], [1, 5, 13, 23]]) (by decide +kernel) j (Nat.zero_le _) hj
  · exact digits_ok (p:=53) (i:=0) (ls:=[[], [1], [1, 3, 13, 15, 23], [3], [1, 3], [5], [1, 5], [1, 3, 5, 13, 15, 23], [3, 5], [1, 3, 5], [15, 23, 25], [3, 13, 23, 25], [1, 3, 13, 23, 25], [13], [1, 13], [15], [3, 13], [1, 3, 13], [5, 13], [1, 5, 13], [5, 15], [3, 5, 13], [1, 3, 5, 13], [3, 5, 15], [1, 3, 5, 15], [25], [3, 23], [1, 3, 23], [13, 15], [1, 13, 15], [5, 25], [3, 13, 15], [1, 3, 13, 15], [5, 13, 15], [1, 5, 13, 15], [1, 3, 5, 15, 25, 39], [3, 5, 13, 15], [1, 3, 5, 13, 15], [15, 23], [3, 13, 23], [1, 3, 13, 23], [5, 13, 23], [1, 5, 13, 23], [5, 15, 23], [3, 5, 13, 23], [1, 3, 5, 13, 23], [3, 5, 15, 23], [1, 3, 5, 15, 23], [3, 5, 15, 25], [1, 3, 5, 15, 25], [3, 13, 23, 25, 39], [13, 15, 23], [1, 13, 15, 23]]) (by decide +kernel) j (Nat.zero_le _) hj

theorem iterate {m p : ℕ} (hm : Rich m)
    (hg : ∀ a, m ∣ a → Rich a → Rich (a*p)) (e : ℕ) : Rich (m*p^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    exact hg _ (dvd_mul_right _ _) ih

theorem small_power {m p : ℕ} (hm : Rich m) (hp : p = 5 ∨ p = 13 ∨ p = 23 ∨ p = 43 ∨ p = 53)
    (e : ℕ) : Rich (m*p^e) := by
  have hpp : 0 < p := by omega
  apply iterate hm _ e
  intro a _ ha
  refine ⟨dvd_mul_of_dvd_left ha.1 _, Nat.mul_pos ha.2.1 hpp, ?_⟩
  intro t ht hb
  by_cases hsmall : 3*t ≤ a
  · exact (ha.2.2 t ht hsmall).extend (dvd_mul_right _ _)
  have ha' := Nat.le_of_dvd ha.2.1 ha.1
  obtain ⟨l,hl,hdiv,hsize,hmod⟩ := small_digits hp (t%p) (Nat.mod_lt _ hpp)
  have hd : p ∣ t - l.sum := (Nat.modEq_iff_dvd' (by omega : l.sum ≤ t)).mp hmod
  obtain ⟨u,hu⟩ := hd
  have heq : t = u*p+l.sum := by rw [mul_comm]; omega
  have hu51 : 51 ≤ u := by
    by_contra! hu'
    have h := Nat.mul_le_mul (show u ≤ 50 by omega) (show p ≤ 53 by omega)
    omega
  have hu3 : 3*u ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ hpp
    rw [mul_assoc]
    omega
  rw [heq]
  refine Rep.scale_add hpp (ha.2.2 _ hu51 hu3) ⟨l.toFinset,?_,?_⟩
  · intro d hd
    obtain ⟨hd,hnd⟩ := hdiv d (List.mem_toFinset.mp hd)
    exact ⟨dvd_trans hd ha.1,hnd⟩
  · rw [List.sum_toFinset _ hl]
    simp

theorem near_small (t : ℕ) (ht : t ≤ 50) :
    ∃ u, u ≤ t ∧ t ≤ u+7 ∧ Rep 51106575 u := by
  have h : t ≤ 7 ∨ (8 ≤ t ∧ t ≤ 15) ∨ (16 ≤ t ∧ t ≤ 23) ∨ (24 ≤ t ∧ t ≤ 31) ∨
      (32 ≤ t ∧ t ≤ 39) ∨ (40 ≤ t ∧ t ≤ 47) ∨ 48 ≤ t := by omega
  rcases h with h|h|h|h|h|h|h
  · exact ⟨0,by omega,by omega,∅,by simp,by simp⟩
  · exact ⟨8,by omega,by omega,{3,5},by decide,by decide⟩
  · exact ⟨16,by omega,by omega,{3,13},by decide,by decide⟩
  · exact ⟨24,by omega,by omega,{1,23},by decide,by decide⟩
  · exact ⟨32,by omega,by omega,{1,3,5,23},by decide,by decide⟩
  · exact ⟨40,by omega,by omega,{1,39},by decide,by decide⟩
  · exact ⟨48,by omega,by omega,{5,43},by decide,by decide⟩

theorem large_power {m p : ℕ} (hm : Rich m) (hp : 1 < p) (hc : m.Coprime p)
    (hb : 24*p+153 ≤ m) (e : ℕ) : Rich (m*p^e) := by
  have hp0 : 0 < p := by omega
  apply iterate hm _ e
  intro a hma ha
  refine ⟨dvd_mul_of_dvd_left ha.1 _, Nat.mul_pos ha.2.1 hp0, ?_⟩
  intro t ht ht3
  let z := (t-51)/p
  have h₀ : z*p ≤ t-51 := Nat.div_mul_le_self _ _
  have h₁ : t-51 < (z+1)*p := (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_self z)
  have hz : 3*z ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ hp0
    rw [mul_assoc]
    omega
  have hw : ∃ u, u ≤ z ∧ z ≤ u+7 ∧ Rep a u := by
    by_cases he : 51 ≤ z
    · exact ⟨z,le_rfl,by omega,ha.2.2 _ he hz⟩
    obtain ⟨u,hu,hz',hr⟩ := near_small z (by omega)
    exact ⟨u,hu,hz',hr.extend ha.1⟩
  obtain ⟨u,hu,hz',hr⟩ := hw
  have hu' := Nat.mul_le_mul_right p hu
  have hzu := Nat.mul_le_mul_right p hz'
  rw [Nat.add_mul] at hzu h₁
  obtain ⟨s,hs,he⟩ := hm.2.2 (t-u*p) (by omega) (by omega)
  have hx := Rep.scale_add (v := t-u*p) hp0 hr ⟨s,fun d hd =>
    ⟨dvd_trans (hs d hd) hma,fun h => by
      have h' := Nat.dvd_gcd (dvd_trans h (hs d hd)) (dvd_refl p)
      rw [hc.gcd_eq_one] at h'
      have := Nat.dvd_one.mp h'
      omega⟩,he⟩
  rwa [Nat.add_sub_of_le (by omega : u*p ≤ t)] at hx

def sg (p e : ℕ) := (p^(e+1)-1)/(p-1)

def residual (m s : ℕ) : Bool :=
  let d := 2*m-s
  let r := s%d
  decide (d%r+50 < r)

theorem last_obstruction {m s p e t : ℕ} (hp : 1 < p) (he : 0 < e) (hs : s < 2*m)
    (ht : 0 < t) (ht' : t ≤ 50) (hr : residual m s = true)
    (eq : s * sg p e = 2*(m*p^e)+t) : False := by
  let D := 2*m-s
  let R := s%D
  have hd : 0 < D := Nat.sub_pos_of_lt hs
  have hl : D%R+50 < R := of_decide_eq_true hr
  have hrd : R < D := Nat.mod_lt s hd
  let y := ∑ j ∈ range e, p^j
  have hy : 1 ≤ y := by
    exact le_trans (by simp : 1 ≤ p^0) (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_range.mpr he))
  have hs' : sg p e = y+p^e := by
    rw [sg, ← Nat.geomSum_eq hp, sum_range_succ]
  have yp : y*(p-1)+1 = p^e := by
    unfold y
    rw [geom_sum_mul_of_one_le hp.le, Nat.sub_add_cancel (show 1 ≤ p^e from pow_pos (by omega : 0 < p) e)]
  have hsd : s+D = 2*m := by unfold D; omega
  rw [hs'] at eq
  have key : s*y = D*(p-1)*y + (D+t) := by
    calc
      s*y = 2*m*p^e + t - s*p^e := by rw [mul_add, ← mul_assoc] at eq; omega
      _ = D*p^e+t := by rw [← hsd,add_mul]; omega
      _ = _ := by rw [← yp]; ring
  have hpos : D*(p-1) < s := by
    by_contra! h
    have := Nat.mul_le_mul_right y h
    omega
  let w := s-D*(p-1)
  have hw : 0 < w := Nat.sub_pos_of_lt hpos
  have hwy : w*y = D+t := by unfold w; rw [Nat.sub_mul,key]; omega
  have hmod : R = w%D := by
    have hsw : s = w + D*(p-1) := (Nat.sub_add_cancel hpos.le).symm
    unfold R
    rw [hsw, Nat.add_mul_mod_self_left]
  by_cases hw' : w < D
  · rw [Nat.mod_eq_of_lt hw'] at hmod
    have hdv : R ∣ D+t := by rw [hmod, ← hwy]; exact dvd_mul_right _ _
    have hzero := Nat.mod_eq_zero_of_dvd hdv
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : t < R),
      Nat.mod_eq_of_lt (by omega : D%R+t < R)] at hzero
    omega
  · have hy1 : y = 1 := by
      by_contra! h
      have := Nat.mul_le_mul (show D ≤ w by omega) (show 2 ≤ y by omega)
      omega
    rw [hy1,mul_one] at hwy
    rw [hwy,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : t < D)] at hmod
    omega

def possible (k m s l : ℕ) : Prop :=
  m*l^k < 10^21 ∧ 2*m*(l-1)^k < s*l^k ∧ s < 2*m

instance (k m s l : ℕ) : Decidable (possible k m s l) := by unfold possible; infer_instance

theorem lower_cut {k m s p l : ℕ} (h : possible k m s p) (hl : 1 < l) (hle : l ≤ p) :
    possible k m s l := by
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)) h.1,?_,h.2.2⟩
  apply Nat.lt_of_mul_lt_mul_right (a := p^k)
  have hmul : (l-1)*p ≤ (p-1)*l := by
    rw [Nat.sub_mul,Nat.sub_mul,mul_comm l]
    omega
  calc
    _ = 2*m*((l-1)*p)^k := by rw [mul_pow]; ring
    _ ≤ 2*m*((p-1)*l)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmul _)
    _ = 2*m*(p-1)^k*l^k := by rw [mul_pow]; ring
    _ < s*p^k*l^k := Nat.mul_lt_mul_of_pos_right h.2.1 (pow_pos (by omega : 0 < l) k)
    _ = _ := by ring

theorem previous_cut {k m s p e : ℕ} (hp : 1 < p) (he : 0 < e) (hs : s < 2*m)
    (h : possible k (m*p^e) (s*sg p e) p) : possible (k+1) m s p := by
  have hpp : 0 < p := by omega
  have hsg : sg p e * (p-1) ≤ p^e*p := by
    rw [sg, ← pow_succ]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  refine ⟨?_,?_,hs⟩
  · rw [pow_succ']
    rw [← mul_assoc]
    have hpp' : p ≤ p^e := Nat.le_of_dvd (pow_pos hpp e) (dvd_pow_self p he.ne')
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpp')) h.1
  · apply Nat.lt_of_mul_lt_mul_right (a := p^e)
    calc
      _ = (2*(m*p^e)*(p-1)^k)*(p-1) := by ring
      _ < (s*sg p e*p^k)*(p-1) := Nat.mul_lt_mul_of_pos_right h.2.1 (by omega)
      _ = s*p^k*(sg p e*(p-1)) := by ring
      _ ≤ s*p^k*(p^e*p) := Nat.mul_le_mul_left _ hsg
      _ = _ := by ring

def powers (p m s k : ℕ) (f : ℕ → ℕ → Bool) (e : ℕ) : ℕ → Bool
  | 0 => decide (10^21 ≤ m*p^e*55^k)
  | l+1 =>
    if 10^21 ≤ m*p^e*55^k then true else
    ((decide (3 ∣ s*sg p e) || f (m*p^e) (s*sg p e)) && powers p m s k f (e+1) l)

def scan (k m s : ℕ) (f : ℕ → ℕ → ℕ → Bool) (p : ℕ) : ℕ → Bool
  | 0 => decide (¬ possible (k+1) m s p)
  | l+1 =>
    if possible (k+1) m s p then
      powers p m s k (f (p+2)) 1 12 && scan k m s f (p+2) l
    else true

def last (p m s : ℕ) := if possible 1 m s p then residual m s else true
def middle (p m s : ℕ) := scan 1 m s last p 260
def finalThree (m s : ℕ) := scan 2 m s middle 55 55
def fixed53 (m s : ℕ) := powers 53 m s 3 finalThree 1 20
def fixed43 (m s : ℕ) := powers 43 m s 3 fixed53 1 20
def fixed23 (m s : ℕ) := powers 23 m s 3 fixed43 1 20
def fixed13 (m s : ℕ) := powers 13 m s 3 fixed23 1 20


theorem powers_ok {p m s k a e l : ℕ} {f : ℕ → ℕ → Bool} (h : powers p m s k f a l = true)
    (hp : 0 < p) (he : a ≤ e) (hb : m*p^e*55^k < 10^21)
    (hd : ¬3 ∣ s*sg p e) : f (m*p^e) (s*sg p e) = true := by
  induction l generalizing a with
  | zero =>
    simp [powers] at h
    have hle := Nat.mul_le_mul_right (55^k)
      (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp he))
    omega
  | succ l ih =>
    have hle := Nat.mul_le_mul_right (55^k)
      (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp he))
    rw [powers, if_neg (by omega : ¬ 10^21 ≤ m*p^a*55^k)] at h
    obtain ⟨h,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases he' : a=e
    · subst a
      simpa [hd] using h
    · exact ih hr (by omega)

theorem scan_ok {p m s k a e l : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (h : scan k m s f a l = true)
    (ha : 1 < a) (hao : Odd a) (hp : a ≤ p) (hpo : Odd p) (he : 0 < e)
    (hb : m*p^e*55^k < 10^21) (hd : ¬3 ∣ s*sg p e) (hf : possible (k+1) m s p) :
    f (p+2) (m*p^e) (s*sg p e) = true := by
  induction l generalizing a with
  | zero =>
    have := lower_cut hf ha hp
    simp [scan,this] at h
  | succ l ih =>
    rw [scan, if_pos (lower_cut hf ha hp)] at h
    obtain ⟨h,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases h' : a=p
    · subst a
      exact powers_ok h (by omega) he hb hd
    rw [Nat.odd_iff] at hao hpo
    exact ih hr (by omega) (by rw [Nat.odd_iff];omega) (by omega)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem checked : powers 5 3 4 3 fixed13 2 30 = true := by decide +kernel


theorem bound_prev {m v k : ℕ} (hv : 55 ≤ v) (h : (m*v)*55^k < 10^21) :
    m*55^(k+1) < 10^21 := by
  rw [pow_succ',← mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m hv)) h

theorem nodiv_prev {s v : ℕ} (h : ¬3 ∣ s*v) : ¬3 ∣ s :=
  fun h' => h (dvd_mul_of_dvd_left h' _)

theorem last_three {m s p q r a b c t : ℕ}
    (hp : 55 ≤ p) (hpo : Odd p) (ha : 0 < a) (hq : p+2 ≤ q) (hqo : Odd q)
    (hb : 0 < b) (hr : q+2 ≤ r) (hc : 0 < c)
    (hh : finalThree m s = true)
    (h0 : s < 2*m) (h1 : s*sg p a < 2*(m*p^a))
    (h2 : s*sg p a*sg q b < 2*(m*p^a*q^b))
    (hsize : m*p^a*q^b*r^c < 10^21) (h3 : ¬3 ∣ s*sg p a*sg q b*sg r c)
    (htt : 0 < t) (htu : t ≤ 50)
    (heq : s*sg p a*sg q b*sg r c = 2*(m*p^a*q^b*r^c)+t) : False := by
  have hr' : 1 < r := by omega
  have hpr : possible 1 (m*p^a*q^b) (s*sg p a*sg q b) r := by
    have hpow : r ≤ r^c := Nat.le_of_dvd (pow_pos (by omega) c) (dvd_pow_self _ hc.ne')
    refine ⟨by rw [pow_one]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) hsize,
      ?_,h2⟩
    rw [pow_one,pow_one]
    apply Nat.lt_of_mul_lt_mul_right (a := r^c)
    have hsg : sg r c * (r-1) ≤ r*r^c := by
      rw [sg,← pow_succ']
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    calc
      _ = 2*(m*p^a*q^b*r^c)*(r-1) := by ring
      _ < (s*sg p a*sg q b*sg r c)*(r-1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = s*sg p a*sg q b*(sg r c*(r-1)) := by ring
      _ ≤ s*sg p a*sg q b*(r*r^c) := Nat.mul_le_mul_left _ hsg
      _ = _ := by ring
  have hpq := previous_cut (by omega : 1 < q) hb h1
    (lower_cut hpr (by omega : 1 < q) (by omega))
  have hpp := previous_cut (by omega : 1 < p) ha h0
    (lower_cut hpq (by omega : 1 < p) (by omega))
  have hb1 := bound_prev (k:=0) (m:=m*p^a*q^b)
    (show 55 ≤ r^c from le_trans (by omega : 55 ≤ r)
      (Nat.le_of_dvd (pow_pos (by omega) c) (dvd_pow_self _ hc.ne'))) (by simpa using hsize)
  have hb2 := bound_prev (k:=1) (m:=m*p^a)
    (show 55 ≤ q^b from le_trans (by omega : 55 ≤ q)
      (Nat.le_of_dvd (pow_pos (by omega) b) (dvd_pow_self _ hb.ne'))) hb1
  have hnq := nodiv_prev h3
  have hm : middle (p+2) (m*p^a) (s*sg p a) = true :=
    scan_ok (k:=2) (f:=middle) (l:=55) hh (by decide) (by decide) hp hpo ha hb2 (nodiv_prev hnq) hpp
  have hl : last (q+2) (m*p^a*q^b) (s*sg p a*sg q b) = true :=
    scan_ok (k:=1) (f:=last) (l:=260) hm (by omega) (by rw [Nat.odd_iff] at hpo ⊢;omega) hq hqo hb hb1 hnq hpq
  rw [last, if_pos (lower_cut hpr (by omega : 1 < q+2) hr)] at hl
  exact last_obstruction hr' hc h2 htt htu hl heq


theorem lower_fixed {m v : ℕ} (hv : 0 < v) (h : (m*v)*55^3 < 10^21) :
    m*55^3 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hv)) h

theorem fixed_ok {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e)
    (hstart : powers 5 3 4 3 fixed13 2 30 = true)
    (hsize : 3*5^a*13^b*23^c*43^d*53^e*55^3 < 10^21)
    (h3 : ¬3 ∣ 4*sg 5 a*sg 13 b*sg 23 c*sg 43 d*sg 53 e) :
    finalThree (3*5^a*13^b*23^c*43^d*53^e) (4*sg 5 a*sg 13 b*sg 23 c*sg 43 d*sg 53 e) = true := by
  have b4 := lower_fixed (by positivity) hsize
  have b3 := lower_fixed (by positivity) b4
  have b2 := lower_fixed (by positivity) b3
  have b1 := lower_fixed (by positivity) b2
  have u4 := nodiv_prev h3
  have u3 := nodiv_prev u4
  have u2 := nodiv_prev u3
  have u1 := nodiv_prev u2
  have h1 := powers_ok hstart (by decide) ha b1 u1
  unfold fixed13 at h1
  have h2 := powers_ok h1 (by decide) hb b2 u2
  unfold fixed23 at h2
  have h3' := powers_ok h2 (by decide) hc b3 u3
  unfold fixed43 at h3'
  have h4 := powers_ok h3' (by decide) hd b4 u4
  unfold fixed53 at h4
  exact powers_ok h4 (by decide) he hsize h3


theorem prefix_rich {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) : Rich (3*5^a*13^b*23^c*43^d*53^e) := by
  have h := small_power base (p:=5) (by decide) (a-2)
  have h := small_power h (p:=13) (by decide) (b-1)
  have h := small_power h (p:=23) (by decide) (c-1)
  have h := small_power h (p:=43) (by decide) (d-1)
  have h := small_power h (p:=53) (by decide) (e-1)
  obtain ⟨a',rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c',rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d',rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨e',rfl⟩ := Nat.exists_eq_add_of_le he
  simp only [Nat.add_sub_cancel_left] at h
  convert h using 1
  simp only [pow_add]
  ring

theorem tail_rich {m p q r a b c : ℕ} (hm : Rich m) (hp : 55 ≤ p) (hq : p+2 ≤ q)
    (hr : q+2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h1 : m.Coprime p) (h2 : (m*p^a).Coprime q) (h3 : (m*p^a*q^b).Coprime r)
    (hsize : m*p^a*q^b*r^c < 10^21) :
    Rich (m*p^a*q^b*r^c) ∧ m*55^3 < 10^21 := by
  have hmp := Nat.le_of_dvd hm.2.1 hm.1
  have hpa := Nat.le_of_dvd (pow_pos (by omega : 0 < p) a) (dvd_pow_self p (by omega))
  have hqb := Nat.le_of_dvd (pow_pos (by omega : 0 < q) b) (dvd_pow_self q (by omega))
  have hrc := Nat.le_of_dvd (pow_pos (by omega : 0 < r) c) (dvd_pow_self r (by omega))
  have hlim (z : ℕ) (hz : z ≤ p) : m*z^3 < 10^21 := by
    rw [show m*z^3 = m*z*z*z by ring]
    exact lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)) hsize
  have hpmax : p < 30000 := by
    by_contra! h
    have h' := hlim 30000 h
    omega
  have hmp' := Nat.mul_le_mul hmp (show 55 ≤ p^a by omega)
  have hqmax : q < 700000 := by
    by_contra! h
    have h' := Nat.mul_le_mul (Nat.mul_le_mul hmp' (show 700000 ≤ q^b by omega))
      (show 700000 ≤ r^c by omega)
    omega
  have hmp'' := Nat.mul_le_mul hmp' (show 57 ≤ q^b by omega)
  have hrmax : r < 6500000000 := by
    by_contra! h
    have h' := Nat.mul_le_mul hmp'' (show 6500000000 ≤ r^c by omega)
    omega
  have hm' := large_power hm (by omega) h1 (by omega) a
  have hm'' := large_power hm' (by omega) h2 (by omega) b
  exact ⟨large_power hm'' (by omega) h3 (by omega) c, hlim 55 hp⟩


open ArithmeticFunction

theorem sg_mul {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p) (a : ℕ) :
    sigma 1 (m*p^a) = sigma 1 m * sg p a := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right a),
    sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.one_lt,sg]

theorem prefix_lt {n m v : ℕ} (he : n = m*v) (hn : 0 < n) (hv : 1 < v)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 m < 2*m := by
  have hm : 0 < m := Nat.pos_of_mul_pos_right (he ▸ hn : 0 < m*v)
  have h := hd m (Nat.mem_properDivisors.mpr ⟨⟨v,he⟩,by rw [he];nlinarith⟩)
  unfold Nat.Deficient at h
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

theorem excess_bound {m s r c t : ℕ} (hr : 55 ≤ r) (hs : s < 2*m)
    (h : s*sg r c = 2*(m*r^c)+t) : 3*t ≤ m*r^c := by
  have hsg : sg r c * (r-1) ≤ r*r^c := by
    rw [sg,← pow_succ']
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hle : (2*(m*r^c)+t)*(r-1) ≤ 2*(m*r^c)*r := by
    rw [← h,mul_assoc]
    exact (Nat.mul_le_mul hs.le hsg).trans (by apply le_of_eq;ring)
  have hle' : t*(r-1) ≤ 2*(m*r^c) := by
    rw [add_mul] at hle
    rw [Nat.mul_sub,mul_one] at hle
    omega
  have hh := Nat.mul_le_mul_left t (show 6 ≤ r-1 by omega)
  omega

theorem small_or_three {n : ℕ} (h : Rich n) (hn : Odd n) (hw : n.Weird) (h4 : 4 ∣ sigma 1 n)
    (hb : ∀ t, sigma 1 n = 2*n+t → 3*t ≤ n) :
    ∃ t, sigma 1 n = 2*n+t ∧ 0 < t ∧ t ≤ 50 ∧ ¬3 ∣ sigma 1 n := by
  have ha := hw.1
  unfold Nat.Abundant at ha
  have hv : sigma 1 n = (∑ x ∈ n.properDivisors, x) + n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le (show 2*n ≤ sigma 1 n by omega)
  have ht : 0 < t := by omega
  have hnt := hb t he
  have hnrep : ¬Rep n t := by
    rintro ⟨s,hs,hv'⟩
    have hsub : s ⊆ n.properDivisors := by
      intro d hd
      have hdt : d ≤ t := by rw [← hv'];exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) hd
      exact Nat.mem_properDivisors.mpr ⟨hs d hd,by omega⟩
    apply hw.2
    refine ⟨h.2.1,n.properDivisors \ s,sdiff_subset,?_⟩
    have hh := sum_sdiff hsub (f := fun t => t)
    omega
  have ht50 : t ≤ 50 := by
    by_contra! h'
    exact hnrep (h.2.2 t h' hnt)
  refine ⟨t,he,ht,ht50,?_⟩
  intro hd
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 51106575) h.1
  rw [Nat.odd_iff] at hn
  have ht' : t=6 ∨ t=18 ∨ t=30 ∨ t=42 := by omega
  apply hnrep
  apply Rep.extend _ h.1
  rcases ht' with rfl | rfl | rfl | rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩


theorem close_branch {a b c d e p q r f g h : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hp : 55 ≤ p) (hpp : p.Prime) (hpo : Odd p) (hf : 0 < f)
    (hq : p+2 ≤ q) (hqp : q.Prime) (hqo : Odd q) (hg : 0 < g)
    (hr : q+2 ≤ r) (hrp : r.Prime) (hro : Odd r) (hh : 0 < h)
    (hn : 3*5^a*13^b*23^c*43^d*53^e*p^f*q^g*r^h < 10^21)
    (hw : (3*5^a*13^b*23^c*43^d*53^e*p^f*q^g*r^h).Weird)
    (hdef : ∀ v ∈ (3*5^a*13^b*23^c*43^d*53^e*p^f*q^g*r^h).properDivisors, v.Deficient) :
    False := by
  let M := 3*5^a*13^b*23^c*43^d*53^e
  let S := 4*sg 5 a*sg 13 b*sg 23 c*sg 43 d*sg 53 e
  have smallcop {l u : ℕ} (hl : l.Prime) (hu : 0 < u) (hlu : u < l) : u.Coprime l :=
    (hl.coprime_iff_not_dvd.mpr fun h => hlu.not_ge (Nat.le_of_dvd hu h)).symm
  have hM {l : ℕ} (hl : l.Prime) (h : 53 < l) : M.Coprime l := by
    unfold M
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨smallcop hl (by decide) (by omega), (smallcop hl (by decide) (by omega)).pow_left a⟩,
      (smallcop hl (by decide) (by omega)).pow_left b⟩,(smallcop hl (by decide) (by omega)).pow_left c⟩,
      (smallcop hl (by decide) (by omega)).pow_left d⟩,(smallcop hl (by decide) (by omega)).pow_left e⟩
  have hcp := hM hpp (by omega)
  have hcq := (hM hqp (by omega)).mul_left ((smallcop hqp hpp.pos (by omega)).pow_left f)
  have hcr := ((hM hrp (by omega)).mul_left ((smallcop hrp hpp.pos (by omega)).pow_left f)).mul_left
    ((smallcop hrp hqp.pos (by omega)).pow_left g)
  obtain ⟨hrich,hlim⟩ := tail_rich (prefix_rich ha hb hc hd he) hp hq hr hf hg hh hcp hcq hcr hn
  have hsig : sigma 1 M = S := by
    unfold M S
    rw [sg_mul (by decide : Nat.Prime 53) (by simp [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff hb,Nat.coprime_pow_left_iff hc,Nat.coprime_pow_left_iff hd,Nat.coprime_pow_left_iff (show 0 < a by omega)];decide),
      sg_mul (by decide : Nat.Prime 43) (by simp [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff hb,Nat.coprime_pow_left_iff hc,Nat.coprime_pow_left_iff (show 0 < a by omega)];decide),
      sg_mul (by decide : Nat.Prime 23) (by simp [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff hb,Nat.coprime_pow_left_iff (show 0 < a by omega)];decide),
      sg_mul (by decide : Nat.Prime 13) (by simp [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (show 0 < a by omega)];decide),
      sg_mul (by decide : Nat.Prime 5) (by decide), sigma_one_apply]
    have huv : (∑ v ∈ Nat.divisors 3, v) = 4 := by decide
    rw [huv]
  have hsig1 : sigma 1 (M*p^f) = S*sg p f := by rw [sg_mul hpp hcp, hsig]
  have hsig2 : sigma 1 (M*p^f*q^g) = S*sg p f*sg q g := by rw [sg_mul hqp hcq,hsig1]
  have hsig3 : sigma 1 (M*p^f*q^g*r^h) = S*sg p f*sg q g*sg r h := by rw [sg_mul hrp hcr,hsig2]
  have hf' : 1 < p^f := lt_of_lt_of_le hpp.one_lt (Nat.le_of_dvd (pow_pos hpp.pos _) (dvd_pow_self p hf.ne'))
  have hg' : 1 < q^g := lt_of_lt_of_le hqp.one_lt (Nat.le_of_dvd (pow_pos hqp.pos _) (dvd_pow_self q hg.ne'))
  have hh' : 1 < r^h := lt_of_lt_of_le hrp.one_lt (Nat.le_of_dvd (pow_pos hrp.pos _) (dvd_pow_self r hh.ne'))
  have h0 : S < 2*M := by
    rw [← hsig]
    exact prefix_lt (m:=M) (v:=p^f*q^g*r^h) (by dsimp [M];ring) hw.1.pos
      (by nlinarith [Nat.mul_le_mul hf'.le hg',Nat.mul_le_mul (Nat.mul_le_mul hf'.le hg') hh'.le]) hdef
  have h1 : S*sg p f < 2*(M*p^f) := by
    rw [← hsig1]
    exact prefix_lt (m:=M*p^f) (v:=q^g*r^h) (by dsimp [M];ring) hw.1.pos (by nlinarith) hdef
  have h2 : S*sg p f*sg q g < 2*(M*p^f*q^g) := by
    rw [← hsig2]
    exact prefix_lt rfl hw.1.pos hh' hdef
  have hodd : Odd (M*p^f*q^g*r^h) := by
    have hm : Odd M := by
      unfold M
      simp only [Nat.odd_mul, Nat.odd_pow_iff (show a ≠ 0 by omega), Nat.odd_pow_iff (show b ≠ 0 by omega),
        Nat.odd_pow_iff (show c ≠ 0 by omega), Nat.odd_pow_iff (show d ≠ 0 by omega),
        Nat.odd_pow_iff (show e ≠ 0 by omega)]
      decide
    exact ((hm.mul hpo.pow).mul hqo.pow).mul hro.pow
  have h4 : 4 ∣ sigma 1 (M*p^f*q^g*r^h) := by
    rw [hsig3]
    unfold S
    repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_left
  obtain ⟨t,ht,htp,htl,h3⟩ := small_or_three hrich hodd hw h4 (by
    intro t heq
    rw [hsig3] at heq
    exact excess_bound (by omega : 55 ≤ r) h2 heq)
  rw [hsig3] at ht h3
  have hh0 := fixed_ok ha hb hc hd he checked hlim (nodiv_prev (nodiv_prev (nodiv_prev h3)))
  exact last_three hp hpo hf hq hqo hg hr hh hh0 h0 h1 h2 hn h3 htp htl ht

end OMA.Branch53

open OMA.Branch53

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro xs ys h _ n hn hw hd
  obtain ⟨hx,hy,hly⟩ := h
  obtain ⟨⟨u,o⟩,_,⟨_,hu,_,ho⟩,hx1,rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v,a⟩,_,⟨_,hv,ha,_⟩,hx2,rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨⟨w,b⟩,_,⟨_,hw',hb,_⟩,hx3,rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  obtain ⟨⟨x,c⟩,_,⟨_,hx',hc,_⟩,hx4,rfl⟩ := List.forall₂_cons_left_iff.mp hx3
  obtain ⟨⟨y,d⟩,_,⟨_,hy',hd',_⟩,hx5,rfl⟩ := List.forall₂_cons_left_iff.mp hx4
  obtain ⟨⟨z,e⟩,_,⟨_,hz,he,_⟩,hx6,rfl⟩ := List.forall₂_cons_left_iff.mp hx5
  obtain rfl := List.forall₂_nil_left_iff.mp hx6
  have ho' := ho rfl
  dsimp only at hu hv hw' hx' hy' hz ho' ha hb hc hd' he
  subst u v w x y z o
  rcases ys with _|⟨⟨p,f⟩,ys⟩
  · simp at hly
  rcases ys with _|⟨⟨q,g⟩,ys⟩
  · simp at hly
  rcases ys with _|⟨⟨r,h⟩,ys⟩
  · simp at hly
  rcases ys with _|⟨_,_⟩
  case cons => simp at hly
  simp only [List.foldr_cons,List.foldr_nil,and_true] at hy
  obtain ⟨hp,_,hpp,hpo,hf,hq,_,hqp,hqo,hg,hr,_,hrp,hro,hh⟩ := hy
  have heq : n = 3*5^a*13^b*23^c*43^d*53^e*p^f*q^g*r^h := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one, ← mul_assoc]
  rw [heq] at hn hw hd
  exact close_branch ha hb hc hd' he hp hpp hpo hf hq hqp hqo hg hr hrp hro hh hn hw hd

