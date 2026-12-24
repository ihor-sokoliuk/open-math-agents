import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2_H2_R2

/-!
# Complementary factorials and a finite prime exclusion product

Wilson's theorem at p−1 and one factorial recurrence per reflected pair give
n! (−1)^m m! = −1 in ZMod p when n+m+1=p. Thus m! must avoid −1 and
(−1)^m in the lower half. The midpoint square and the index-zero exception
are handled explicitly. The same condition is equivalent to avoiding the prime
divisors of one universal finite product. Its prefix factors permanently
exclude any of their prime divisors large enough to have that prefix.

A modular scan maintains the factorial residue and alternating sign without
forming the large factorials or product. The final declarations verify an
exhaustive small table and a successor for all p<1997. Uniform strict
extension remains open.
-/
namespace OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R2

open Nat

theorem reflection {p : ℕ} (hp : p.Prime) {n m : ℕ} (eqp : n+m+1=p) :
    (n.factorial : ZMod p)*((-1)^m*(m.factorial : ZMod p)) = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction m generalizing n with
  | zero =>
    have en : n=p-1 := by omega
    simp [en]
  | succ m ih =>
    have prev := ih (n := n+1) (by omega)
    have sum : (n:ZMod p)+1+((m:ZMod p)+1)=0 := by
      have h := congrArg (fun z : ℕ => (z:ZMod p)) eqp
      push_cast at h
      simpa [add_assoc,add_comm,add_left_comm] using h
    have neg : (n:ZMod p)+1 = -((m:ZMod p)+1) := eq_neg_of_add_eq_zero_left sum
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,neg] at prev
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    linear_combination prev

theorem reflected_hit {p n m : ℕ} (hp : p.Prime) (e : n+m+1=p) :
    (n.factorial : ZMod p) = -1 ↔ (m.factorial : ZMod p)=(-1)^m := by
  have h := reflection hp e
  have sq : (-1:ZMod p)^m * (-1)^m=1 := by rw [←mul_pow];simp
  constructor
  · intro hit
    rw [hit] at h
    calc
      (m.factorial : ZMod p) = ((-1)^m*(-1)^m)*m.factorial := by rw [sq,one_mul]
      _ = (-1)^m := by linear_combination -((-1:ZMod p)^m)*h
  · intro hit
    rw [hit,sq,mul_one] at h
    exact h

theorem hit_iff (p n : ℕ) : (n.factorial+1 ≡ 0 [MOD p]) ↔ (n.factorial : ZMod p) = -1 := by
  rw [←ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ⟨eq_neg_of_add_eq_zero_left, fun h => by rw [h];simp⟩

theorem full_iff {p : ℕ} (hp : p.Prime) : Erdos1072.f p = p-1 ↔
    ∀ n < p-1, (n.factorial : ZMod p) ≠ -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let S := {n : ℕ | n.factorial+1 ≡ 0 [MOD p]}
  have last : p-1 ∈ S := (hit_iff p _).mpr (ZMod.wilsons_lemma p)
  change sInf S=p-1 ↔ _
  constructor
  · intro eqn n hn hit
    have mem : n∈S := (hit_iff p n).mpr hit
    have h := Nat.sInf_le mem
    omega
  · intro avoids
    apply le_antisymm (Nat.sInf_le last)
    by_contra! short
    exact avoids _ short ((hit_iff p _).mp (Nat.sInf_mem (show S.Nonempty from ⟨_,last⟩)))

theorem zero_factorial {p : ℕ} (hp : 2 < p) : ((0:ℕ).factorial : ZMod p) ≠ -1 := by
  intro hit
  have h := (hit_iff p 0).mpr hit
  have h' : 2%p=0 := by simpa [Nat.ModEq] using h
  rw [Nat.mod_eq_of_lt hp] at h'
  omega

theorem half_iff {p : ℕ} (hp : p.Prime) :
    Erdos1072.f p = p-1 ↔ 2 < p ∧ ∀ m : ℕ, 1 ≤ m → 2*m≤p-1 →
      (m.factorial : ZMod p) ≠ -1 ∧ (m.factorial : ZMod p) ≠ (-1)^m := by
  rw [full_iff hp]
  have p2 := hp.two_le
  constructor
  · intro noHit
    have large : 2<p := by
      by_contra! small
      have ep : p=2 := by omega
      subst p
      exact noHit 0 (by decide) (by decide +kernel)
    refine ⟨large,fun m hm bound => ⟨noHit m (by omega),?_⟩⟩
    have eqn : (p-1-m)+m+1=p := by omega
    exact fun hit => noHit (p-1-m) (by omega) ((reflected_hit hp eqn).mpr hit)
  · rintro ⟨large,test⟩ n hn
    by_cases zero : n=0
    · subst n;exact zero_factorial large
    by_cases small : 2*n≤p-1
    · exact (test n (by omega) small).1
    · let m := p-1-n
      have eqn : n+m+1=p := by dsimp [m];omega
      exact fun hit => (test m (by dsimp [m];omega) (by dsimp [m];omega)).2 ((reflected_hit hp eqn).mp hit)

open Finset

def factor (m : ℕ) := (m.factorial+1)*(if Even m then m.factorial-1 else 1)
def obstruction (k : ℕ) := ∏ m ∈ Icc 1 k, factor m

theorem factor_test {p : ℕ} (hp : p.Prime) (m : ℕ) : ¬p ∣ factor m ↔
    (m.factorial : ZMod p) ≠ -1 ∧ (m.factorial : ZMod p) ≠ (-1)^m := by
  have plus : p ∣ m.factorial+1 ↔ (m.factorial : ZMod p) = -1 :=
    Nat.modEq_zero_iff_dvd.symm.trans (hit_iff p m)
  have minus : p ∣ m.factorial-1 ↔ (m.factorial : ZMod p)=1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.factorial_pos _),Nat.cast_one,sub_eq_zero]
  by_cases he : Even m
  · simp only [factor,if_pos he,hp.dvd_mul,not_or,plus,minus,he.neg_one_pow]
  · have ho : Odd m := Nat.not_even_iff_odd.mp he
    simp [factor,he,plus,ho.neg_one_pow]

theorem product_iff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬p ∣ obstruction k ↔ ∀ m : ℕ, 1 ≤ m → m ≤ k →
      (m.factorial : ZMod p) ≠ -1 ∧ (m.factorial : ZMod p) ≠ (-1)^m := by
  rw [obstruction,hp.prime.dvd_finsetProd_iff]
  constructor
  · intro no m hm hl
    exact (factor_test hp m).mp (fun d => no ⟨m,mem_Icc.mpr ⟨hm,hl⟩,d⟩)
  · rintro all ⟨m,hm,d⟩
    exact (factor_test hp m).mpr (all m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2) d

theorem extremal_iff_product {p : ℕ} (hp : p.Prime) :
    Erdos1072.f p=p-1 ↔ 2 < p ∧ ¬p ∣ obstruction ((p-1)/2) := by
  rw [half_iff hp,product_iff hp]
  constructor <;> rintro ⟨bound,test⟩ <;> exact ⟨bound,fun m a b => test m a (by omega)⟩

theorem permanent_exclusion {p k : ℕ} (hp : p.Prime) (bound : 2*k+1 ≤ p)
    (divides : p ∣ obstruction k) : Erdos1072.f p ≠ p-1 := by
  intro hit
  have test := (half_iff hp).mp hit
  apply (product_iff hp k).mpr _ divides
  intro m lo hi
  exact test.2 m lo (by omega)

/-- Residue, sign, and running pass flag after the first j factors. -/
def state (p : ℕ) : ℕ → ZMod p × ZMod p × Bool
  | 0 => (1,1,true)
  | j+1 =>
    let (u,s,ok) := state p j
    let v := u*(j+1)
    (v,-s, ok && decide (v ≠ -1 ∧ v ≠ -s))

theorem state_correct (p j : ℕ) :
    (state p j).1=(j.factorial : ZMod p) ∧ (state p j).2.1=(-1)^j ∧
    ((state p j).2.2=true ↔ ∀ m : ℕ, 1 ≤ m → m ≤ j →
      (m.factorial : ZMod p) ≠ -1 ∧ (m.factorial : ZMod p) ≠ (-1)^m) := by
  induction j with
  | zero => simp [state]; omega
  | succ j ih =>
    have step : (j.factorial:ZMod p)*(j+1) = (j+1).factorial := by
      rw [Nat.factorial_succ];push_cast;ring
    simp only [state,ih.1,ih.2.1,step,Bool.and_eq_true,decide_eq_true_eq,pow_succ, mul_neg_one]
    refine ⟨trivial,trivial,?_⟩
    rw [ih.2.2]
    constructor
    · rintro ⟨old,new⟩ m pos le
      rcases lt_or_eq_of_le le with lt | eq
      · exact old m pos (by omega)
      · subst m; simpa [pow_succ] using new
    · intro all
      exact ⟨fun m pos le => all m pos (by omega),by simpa [pow_succ] using all (j+1) (by omega) le_rfl⟩

theorem executable_iff {p : ℕ} (hp : p.Prime) : Erdos1072.f p=p-1 ↔
    2<p ∧ (state p ((p-1)/2)).2.2=true := by
  rw [half_iff hp,(state_correct _ _).2.2]
  constructor <;> rintro ⟨large,test⟩ <;> exact ⟨large,fun m pos h => test m pos (by omega)⟩

theorem midpoint {p m : ℕ} (hp : p.Prime) (e : m+m+1=p) :
    (m.factorial : ZMod p)^2 = -((-1)^m) := by
  have h := reflection hp e
  have sq : (-1:ZMod p)^m*(-1)^m=1 := by rw [←mul_pow]; simp
  calc
    _ = ((-1)^m*(-1)^m)*(m.factorial:ZMod p)^2 := by rw [sq,one_mul]
    _ = _ := by linear_combination ((-1:ZMod p)^m)*h

theorem midpoint_conditions {p m : ℕ} (hp : p.Prime) (gt : 2<p) (e : m+m+1=p) :
    (Even m → (m.factorial : ZMod p) ≠ 1 ∧ (m.factorial : ZMod p) ≠ -1) ∧
    (Odd m → ((m.factorial : ZMod p) ≠ -1 ↔ (m.factorial : ZMod p)=1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have sep : (1:ZMod p)≠ -1 := by simpa only [Nat.factorial_zero,Nat.cast_one] using zero_factorial gt
  have id := midpoint hp e
  constructor
  · intro even
    rw [even.neg_one_pow] at id
    constructor <;> intro bad <;> rw [bad] at id <;> simp at id <;> exact sep id
  · intro odd
    rw [odd.neg_one_pow,neg_neg] at id
    have alts := sq_eq_one_iff.mp id
    exact ⟨fun no => alts.resolve_right no,fun yes => yes ▸ sep⟩

theorem f_two : Erdos1072.f 2=0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le (s := {n : ℕ | n.factorial+1 ≡ 0 [MOD 2]}) (m := 0) (by decide)

def accepts (p : ℕ) : Bool :=
  decide p.Prime && decide (2<p) && (state p ((p-1)/2)).2.2

theorem accepts_iff (p : ℕ) : accepts p=true ↔ p.Prime ∧ Erdos1072.f p=p-1 := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,g⟩,pass⟩
    exact ⟨hp,(executable_iff hp).mpr ⟨g,pass⟩⟩
  · rintro ⟨hp,ext⟩
    obtain ⟨g,pass⟩ := (executable_iff hp).mp ext
    exact ⟨⟨hp,g⟩,pass⟩

theorem qualifying_through_two_hundred :
    (List.range 201).filter accepts =
    [3,5,13,17,31,37,41,53,73,89,97,101,107,113,151,157,167,173,181,197] := by
  decide +kernel

theorem successor_below_1997 {p : ℕ} (bound : p<1997) :
    ∃ q : ℕ, q.Prime ∧ Erdos1072.f q=q-1 ∧ p<q := by
  have h : accepts 1997=true := by decide +kernel
  obtain ⟨prime,ext⟩ := (accepts_iff 1997).mp h
  exact ⟨1997,prime,ext,bound⟩

end OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R2.H2 := fun _ hp => OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R2.extremal_iff_product hp
