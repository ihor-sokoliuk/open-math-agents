import OMAReductions.R_oeis_a202274_R1

/-!
# Binary lifts for the even exponent in A202274

Level j represents the odd root modulo 2^(j+1). A solution would keep the
same representative from the leading bit of p through the leading bit of p^e.
The modulo-four screening is also used in the merged sibling R1.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a202274_R1_H2_R2
open Finset

/-- Once the canonical root first fits an odd prime p of the specified bit
length, it must differ from p at some later level up to the leading bit of p^e. -/
def H1 : Prop := ∀ p e h t : ℕ, p.Prime → p%4=1 → 4≤e → e%4=2 →
  2^h≤p → p<2^(h+1) → 2^t≤p^e → p^e<2^(t+1) →
  let F (x : ℕ) := 1+(∑ i ∈ range (e+1), x^i)
  let r : ℕ → ℕ := Nat.rec 1 (fun k z => if 2^(k+2) ∣ F z then z else z+2^(k+1))
  r h=p → ∃ j, h<j ∧ j≤t ∧ r j≠p

/-- The bit recursion gives the unique odd root at every level. -/
def H2 : Prop := ∀ e : ℕ, e%4=2 →
  let F (x : ℕ) := 1+(∑ i ∈ range (e+1), x^i)
  let r : ℕ → ℕ := Nat.rec 1 (fun k z => if 2^(k+2) ∣ F z then z else z+2^(k+1))
  ∀ k, Odd (r k) ∧ r k < 2^(k+1) ∧ 2^(k+1) ∣ F (r k) ∧
    ∀ x, Odd x → (2^(k+1) ∣ F x ↔ x ≡ r k [MOD 2^(k+1)])

/-- After the first degree, the whole polynomial lies strictly between
the highest monomial and twice that monomial. -/
theorem archimedean {p e : ℕ} (hp : 3≤p) (he : 1≤e) :
    p^e < 1+(∑ i ∈ range (e+1), p^i) ∧
    1+(∑ i ∈ range (e+1), p^i) < 2*p^e := by
  constructor
  · rw [sum_range_succ]; omega
  · obtain ⟨d,rfl⟩ : ∃ d, e=d+1 := ⟨e-1,by omega⟩
    induction d with
    | zero => simp [sum_range_succ]; omega
    | succ d ih =>
      rw [sum_range_succ,←add_assoc]
      have small : 2*p^(d+1)≤p^(d+1+1) := by
        rw [pow_succ p (d+1),mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      have prev : 1+(∑ i ∈ range (d+1+1),p^i)<2*p^(d+1) := ih (by omega)
      change 1+(∑ i ∈ range (d+1+1),p^i)+p^(d+1+1)<2*p^(d+1+1)
      omega

/-- Odd p has p²=1 mod 4. Pairing terms gives σ(p^(2j))=1+j(p+1) mod 4. -/
theorem paired_mod_four {p : ℕ} (odd : Odd p) (j : ℕ) :
    (∑ i ∈ range (2*j+1), p^i) ≡ 1+j*(p+1) [MOD 4] := by
  have po := Nat.odd_iff.mp odd
  have pp : p%4=1 ∨ p%4=3 := by omega
  have square : p^2 ≡ 1 [MOD 4] := by
    change (p^2)%4=1
    rcases pp with h|h <;> rw [pow_two,Nat.mul_mod,h]
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    have pair : p^(2*j) ≡ 1 [MOD 4] := by simpa [pow_mul] using square.pow j
    have oddpow : p^(2*j+1) ≡ p [MOD 4] := by simpa [pow_succ] using pair.mul_right p
    have evenpow : p^(2*j+2) ≡ 1 [MOD 4] := by simpa [pow_add] using pair.mul square
    rw [show 2*(j+1)+1=(2*j+1)+1+1 by omega,sum_range_succ,sum_range_succ]
    convert (ih.add oddpow).add evenpow using 1; ring

theorem screen {p e m : ℕ} (hp : 3≤p) (odd : Odd p) (even : Even e)
    (he : 4≤e) (eq : 1+(∑ i ∈ range (e+1), p^i)=2^m) : p%4=1 ∧ e%4=2 := by
  obtain ⟨j,hj⟩ := even
  have exp : e=2*j := by omega
  have size := (archimedean hp (show 1≤e by omega)).1
  have low : p≤p^e := by simpa using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤e by omega)
  have powbig : 3<2^m := by omega
  have m2 : 2 ≤ m := by by_contra! sm; interval_cases m <;> norm_num at powbig
  have four : 4 ∣ 2^m := (pow_dvd_pow 2 m2)
  have z := Nat.modEq_zero_iff_dvd.mpr four
  rw [←eq,exp] at z
  have pair := (paired_mod_four odd j).add_left 1
  have residue := pair.symm.trans z
  change (1+(1+j*(p+1)))%4=0 at residue
  have po := Nat.odd_iff.mp odd
  have cases : p%4=1 ∨ p%4=3 := by omega
  have norm : (2+(j%4)*((p+1)%4))%4=0 := by
    have red : (j%4)*((p+1)%4) ≡ j*(p+1) [MOD 4] :=
      (Nat.mod_modEq j 4).mul (Nat.mod_modEq (p+1) 4)
    change 2+(j%4)*((p+1)%4) ≡ 0 [MOD 4]
    apply (red.add_left 2).trans
    change (2+j*(p+1))%4=0
    rwa [show 2+j*(p+1)=1+(1+j*(p+1)) by omega]
  rcases cases with c|c
  · have rem : (p+1)%4=2 := by omega
    rw [rem] at norm
    exact ⟨c,by omega⟩
  · have rem : (p+1)%4=0 := by omega
    simp [rem] at norm

/-- This stretch contains at least (e−1)h unchanged bits in any solution:
the leading-bit index t of p^e is at least e times that of p. -/
theorem length_bound {p e h t : ℕ} (lo : 2^h≤p) (hi : p^e<2^(t+1)) : e*h≤t := by
  have low := Nat.pow_le_pow_left lo e
  have bound : 2^(h*e)<2^(t+1) := by simpa [pow_mul] using low.trans_lt hi
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound
  simpa [Nat.mul_comm] using (show h*e≤t by omega)

/-- Equality with the unique power of two on the relevant scale is
equivalent to constancy of every root representative in this whole range. -/
theorem run_iff_power (roots : H2) {p e h t : ℕ} (hp : 3≤p) (odd : Odd p) (he : e%4=2)
    (lo : 2^h≤p) (hi : p<2^(h+1)) (top : p^e<2^(t+1)) (_bot : 2^t≤p^e) :
    let F (x : ℕ) := 1+(∑ i ∈ range (e+1), x^i)
    let r : ℕ → ℕ := Nat.rec 1 (fun k z => if 2^(k+2) ∣ F z then z else z+2^(k+1))
    (∀ j, h≤j → j≤t → r j=p) ↔ F p=2^(t+1) := by
  intro F r
  have eh := length_bound lo top
  have ht : h≤t := by
    have hh := Nat.mul_le_mul_right h (show 1≤e by omega)
    simpa only [one_mul] using hh.trans eh
  have size := archimedean hp (show 1≤e by omega)
  change p^e<F p ∧ F p<2*p^e at size
  constructor
  · intro run
    have dt := (roots e he t).2.2.1
    change 2^(t+1) ∣ F (r t) at dt
    rw [run t ht (by omega)] at dt
    obtain ⟨k,hk⟩ := dt
    have pos : 0<2^(t+1) := by positivity
    have bound : F p<2*2^(t+1) := by omega
    have k2 : k<2 := by by_contra! hh; nlinarith [Nat.mul_le_mul_left (2^(t+1)) hh]
    interval_cases k <;> simp at hk <;> omega
  · intro eq j hj jt
    obtain ⟨_,bound,_,unique⟩ := roots e he j
    have modF : 2^(j+1) ∣ F p := eq ▸ pow_dvd_pow 2 (by omega)
    have cls := (unique p odd).mp modF
    have sizep : p<2^(j+1) := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    change p % 2^(j+1) = r j % 2^(j+1) at cls
    rw [Nat.mod_eq_of_lt sizep,Nat.mod_eq_of_lt bound] at cls
    exact cls.symm

theorem main : H1 → H2 → OMA.R_oeis_a202274_R1.H2 := by
  intro stops roots p e m prime odd even he hs
  have hp := prime.two_le
  have p3 : 3≤p := by have := Nat.odd_iff.mp odd; omega
  rw [ArithmeticFunction.sigma_one_apply_prime_pow prime] at hs
  have eq : 1+(∑ i ∈ range (e+1), p^i)=2^m := by have := Nat.one_le_two_pow (n:=m); omega
  obtain ⟨p4,e4⟩ := screen p3 odd even he eq
  let h := Nat.log 2 p
  have lo : 2^h≤p := Nat.pow_log_le_self _ prime.ne_zero
  have hi : p<2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨t,rfl⟩ : ∃ t, m=t+1 := by
    have sm := (archimedean p3 (show 1≤e by omega)).1
    have pp : 0<p^e := pow_pos prime.pos _
    have nz : m≠0 := by
      rintro rfl
      norm_num at eq
      omega
    exact ⟨m-1,by omega⟩
  have size := archimedean p3 (show 1≤e by omega)
  rw [eq,pow_succ] at size
  have top : p^e<2^(t+1) := by rw [pow_succ]; omega
  have bot : 2^t≤p^e := by omega
  have run := (run_iff_power roots p3 odd e4 lo hi top bot).mpr eq
  have eh := length_bound lo top
  have ht : h≤t := by
    have hh := Nat.mul_le_mul_right h (show 1≤e by omega)
    simpa only [one_mul] using hh.trans eh
  obtain ⟨j,jh,jt,jump⟩ := stops p e h t prime p4 he e4 lo hi bot top (run h (by omega) ht)
  exact jump (run j jh.le jt)

end OMA.R_oeis_a202274_R1_H2_R2
