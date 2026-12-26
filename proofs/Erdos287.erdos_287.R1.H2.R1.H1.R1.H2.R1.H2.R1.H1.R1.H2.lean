import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! # Support restrictions for the denominators divisible by p
The clearing argument and LCM avoidance adapt the pinned parent reduction. -/
open Finset
namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
private theorem prime_not_dvd_lcm {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : ∀ d ∈ S, ¬ p ∣ d) : ¬ p ∣ S.lcm id := by
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert d S hd ih =>
    rw [Finset.lcm_insert, id_eq]
    change ¬ p ∣ Nat.lcm d (S.lcm id)
    rw [hp.dvd_lcm]
    exact not_or.mpr ⟨h d (mem_insert_self _ _), ih (fun x hx => h x (mem_insert_of_mem hx))⟩

private theorem cleared_sum (R : Finset ℕ) (hpos : ∀ d ∈ R, 0 < d) :
    (∑ d ∈ R, ((R.lcm id / d : ℕ):ℝ)) = ((R.lcm id : ℕ) : ℝ) * ∑ d ∈ R, 1/(d:ℝ) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdiv : d ∣ R.lcm id := dvd_lcm hd
  rw [Nat.cast_div hdiv (by exact_mod_cast (hpos d hd).ne')]
  ring

private theorem unit_sum (R : Finset ℕ) (hpos : ∀ d ∈ R, 0 < d)
    (h : (∑ d ∈ R, R.lcm id / d) = R.lcm id) : ∑ d ∈ R, 1/(d:ℝ) = 1 := by
  have hc := congrArg (fun n : ℕ => (n:ℝ)) h
  rw [Nat.cast_sum, cleared_sum R hpos] at hc
  have hn : R.lcm id ≠ 0 := lcm_ne_zero_iff.mpr (fun d hd => (hpos d hd).ne')
  apply mul_left_cancel₀ (by exact_mod_cast hn : ((R.lcm id : ℕ) : ℝ) ≠ 0)
  simpa only [mul_one] using hc


def allowed (B x : ℕ) : Prop := ∀ p k : ℕ, p.Prime → p ∣ x → B < (k+1)*p →
    ∃ T ⊆ Icc 1 k, x/p ∈ T ∧ p ∣ ∑ j ∈ T, (Icc 1 k).lcm id / j

theorem modular (S : Finset ℕ) {B p k : ℕ} (hp : p.Prime) (small : B < (k+1)*p)
    (bounds : ∀ t∈S, 0 < t ∧ t ≤ B) (hs : ∑ t ∈ S, 1/(t:ℝ)=1) :
    let C := S.filter (fun t => p ∣ t)
    let T := C.image (fun t => t/p)
    T ⊆ Icc 1 k ∧ p ∣ ∑ j ∈ T, (Icc 1 k).lcm id / j := by
  dsimp only
  let C := S.filter (fun t => p ∣ t)
  let A := S.filter (fun t => ¬p ∣ t)
  let T := C.image (fun t => t/p)
  let D := (Icc 1 k).lcm id
  let L := A.lcm id
  let Q := D*p
  let K := ∑ t ∈ C, Q/t
  have quotient {t : ℕ} (ht : t∈C) : t/p ∈ Icc 1 k ∧ (t/p)*p=t := by
    obtain ⟨hS,hpdiv⟩ := mem_filter.mp ht
    have pos := (bounds t hS).1
    have ub := (bounds t hS).2.trans_lt small
    have iden := Nat.div_mul_cancel hpdiv
    have low := Nat.div_pos (Nat.le_of_dvd pos hpdiv) hp.pos
    have high := (Nat.div_lt_iff_lt_mul hp.pos).mpr ub
    exact ⟨mem_Icc.mpr ⟨low,by omega⟩,iden⟩
  have hT : T⊆Icc 1 k := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact (quotient ht).1
  have hdiv (t : ℕ) (ht : t∈C) : t ∣ Q := by
    have h : t/p ∣ D := dvd_lcm (quotient ht).1
    exact (quotient ht).2 ▸ Nat.mul_dvd_mul h (dvd_refl p)
  have hL : ¬ p ∣ L := prime_not_dvd_lcm hp A (fun t ht => (mem_filter.mp ht).2)
  have heq : K*L + Q * (∑ t ∈ A, L/t) = Q*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have hsum : (∑ t ∈ C, 1/(t:ℝ)) + (∑ t ∈ A, 1/(t:ℝ)) = 1 :=
      (sum_filter_add_sum_filter_not S (fun t => p ∣ t) _).trans hs
    have scaled := congrArg (fun r : ℝ => (Q:ℝ)*(L:ℝ)*r) hsum
    rw [mul_add, mul_one] at scaled
    have hfirst : (K:ℝ)*(L:ℝ) = (Q:ℝ)*(L:ℝ)*(∑ t ∈ C, 1/(t:ℝ)) := by
      dsimp only [K]
      rw [Nat.cast_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [Nat.cast_div (hdiv t ht) (by exact_mod_cast (bounds t (mem_filter.mp ht).1).1.ne')]
      ring
    have hsecond : (Q:ℝ)*(∑ t ∈ A, ((L/t:ℕ):ℝ)) = (Q:ℝ)*(L:ℝ)*(∑ t ∈ A, 1/(t:ℝ)) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro t ht
      have hl : t ∣ L := dvd_lcm ht
      rw [Nat.cast_div hl (by exact_mod_cast (bounds t (mem_filter.mp ht).1).1.ne')]
      ring
    rw [hfirst,hsecond]
    exact scaled
  have hQ : p ∣ Q := dvd_mul_left _ _
  have hK := (Nat.dvd_add_left (dvd_mul_of_dvd_left hQ (∑ t ∈ A, L/t))).mp
    (heq ▸ dvd_mul_of_dvd_left hQ L)
  have hk := (hp.dvd_mul.mp hK).resolve_right hL

  have bij : Set.InjOn (fun t : ℕ => t/p) (C:Set ℕ) := by
    intro a ha b hb eq
    change a/p=b/p at eq
    calc
      a = (a/p)*p := (quotient ha).2.symm
      _ = (b/p)*p := by rw [eq]
      _ = b := (quotient hb).2
  have val : (∑ j∈T, D/j)=K := by
    rw [show T=C.image (fun t => t/p) from rfl,sum_image bij]
    apply sum_congr rfl
    intro t ht
    change D/(t/p)=(D*p)/t
    conv_rhs => rw [←(quotient ht).2]
    rw [Nat.mul_div_mul_right _ _ hp.pos]
  exact ⟨hT,val.symm ▸ hk⟩

theorem checked_local : H2 := by
  dsimp only [H2]
  intro R B bounds eq d hd
  change allowed B d
  intro p k hp pd small
  have cert := modular R hp small bounds (unit_sum R (fun t ht => (bounds t ht).1) eq)
  exact ⟨_,cert.1,mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,pd⟩,rfl⟩,cert.2⟩

theorem harmonic_exclusion {B d p k : ℕ} (hd : allowed B d) (hp : p.Prime)
    (ub : B < (k+1)*p) (small : (∑ j∈Icc 1 k,(Icc 1 k).lcm id / j) < p) : ¬p∣d := by
  intro pd
  obtain ⟨T,sub,mem,div⟩ := hd p k hp pd ub
  have pos : 0 < (Icc 1 k).lcm id := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    (fun j hj => (show 0 < j from (mem_Icc.mp hj).1).ne'))
  have good := sub mem
  have weight : 0 < (Icc 1 k).lcm id / (d/p) := Nat.div_pos
    (Nat.le_of_dvd pos (dvd_lcm good)) (mem_Icc.mp good).1
  have lower := Nat.le_of_dvd (sum_pos' (fun j (_ : j∈T) => Nat.zero_le ((Icc 1 k).lcm id/j))
    ⟨d/p,mem,weight⟩) div
  have upper := sum_le_sum_of_subset_of_nonneg (f := fun j => (Icc 1 k).lcm id/j) sub
    (fun _ _ _ => Nat.zero_le _)
  omega

theorem coarse {B d p k : ℕ} (hd : allowed B d) (hp : p.Prime) (ub : B < (k+1)*p)
    (small : k*(Icc 1 k).lcm id < p) : ¬p∣d := by
  apply harmonic_exclusion hd hp ub
  apply lt_of_le_of_lt _ small
  calc
    _ ≤ ∑ _j ∈ Icc 1 k, (Icc 1 k).lcm id := sum_le_sum fun j _ => Nat.div_le_self _ _
    _ = _ := by simp

theorem adjacent {B a x p r k l : ℕ} (coverage : ∀ j, a≤j → j<B → allowed B j ∨ allowed B (j+1))
    (low : a≤x) (high : x<B) (pp : p.Prime) (pr : r.Prime)
    (pk : B < (k+1)*p) (rl : B < (l+1)*r)
    (hk : (∑ j∈Icc 1 k,(Icc 1 k).lcm id/j) < p)
    (hl : (∑ j∈Icc 1 l,(Icc 1 l).lcm id/j) < r)
    (left : p∣x) (right : r∣x+1) : False := by
  rcases coverage x low high with h|h
  · exact harmonic_exclusion h pp pk hk left
  · exact harmonic_exclusion h pr rl hl right

/-- At four possible multiples the local congruence can force the entire pattern,
including when the total harmonic numerator 25 exceeds the prime. -/
theorem four_thirteen (S : Finset ℕ) (bounds : ∀ t∈S, 0 < t ∧ t < 65)
    (hs : ∑ t∈S, 1/(t:ℝ)=1) :
    (S.filter fun d => 13∣d)=∅ ∨ (S.filter fun d => 13∣d)={26,39,52} := by
  let C := S.filter (fun d => 13∣d)
  let T := C.image (fun d => d/13)
  have cert := modular S (B := 64) (k := 4) (p := 13) (by decide) (by decide)
    (fun t ht => ⟨(bounds t ht).1,by have := (bounds t ht).2;omega⟩) hs
  change T⊆Icc 1 4 ∧ 13 ∣ ∑ j∈T,(Icc 1 4).lcm id/j at cert
  have table : ∀ U∈(Icc 1 4).powerset, 13 ∣ ∑ j∈U,(Icc 1 4).lcm id/j →
      U=∅ ∨ U={2,3,4} := by decide +kernel
  have mult : C=T.image (fun j => j*13) := by
    ext x
    simp only [T,mem_image]
    constructor
    · intro h
      exact ⟨x/13,⟨x,h,rfl⟩,Nat.div_mul_cancel (mem_filter.mp h).2⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,eq⟩
      rwa [←eq,Nat.div_mul_cancel (mem_filter.mp ha).2]
  change C=∅ ∨ C={26,39,52}
  rw [mult]
  rcases table T (mem_powerset.mpr cert.1) cert.2 with e|e
  · left;rw [e];simp
  · right;rw [e];decide

theorem equivalent : H1 ↔ OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨fun h => main h checked_local,?_⟩
  intro old
  dsimp only [H1]
  intro e B he hp window lo hi minus plus pairs triples R bounds left right top gap layer _ _
  exact old e B he hp window lo hi minus plus pairs triples R bounds left right top gap layer

end OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.checked_local
