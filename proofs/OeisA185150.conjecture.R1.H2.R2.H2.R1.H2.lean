import OMAReductions.R_OeisA185150_conjecture_R1_H2_R2_H2_R1

/-!
# Finite van der Corput and the explicit diagonal budget

A shift preserves sums on a finite additive group. Expanding translated
window squares gives their triangularly weighted lag correlations. Padding
on a cycle of length N+H−1 transfers the inequality to an ordinary interval.
The sifted Jacobi sequence has diagonal at most 2n. A signed off-diagonal
estimate 10C ≤ 7nH is sufficient for H1. That arithmetic estimate is open.
-/
namespace OMA.R_OeisA185150_conjecture_R1_H2_R2_H2_R1

open Finset

def correlation {G : Type} [Fintype G] [AddCommGroup G] (z : G → ℤ) (g : G) (d : ℕ) : ℤ :=
  ∑ x, z x * z (x+d • g)

def window {G : Type} [AddCommGroup G] (z : G → ℤ) (g : G) (h : ℕ) (x : G) : ℤ :=
  ∑ i ∈ range h, z (x+i • g)

theorem shifted_pair {G : Type} [Fintype G] [AddCommGroup G] (z : G→ℤ) (g : G)
    {i h : ℕ} (le : i≤h) :
    (∑ x, z (x+i • g)*z (x+h • g)) = correlation z g (h-i) := by
  have shift (x : G) : x+h • g = (x+i • g)+(h-i) • g := by
    rw [add_assoc,←add_nsmul,Nat.add_sub_of_le le]
  simp_rw [shift]
  exact Equiv.sum_comp (Equiv.addRight (i • g)) (fun x => z x*z (x+(h-i) • g))

theorem window_energy {G : Type} [Fintype G] [AddCommGroup G] (z : G→ℤ) (g : G) (h : ℕ) :
    (∑ x, (window z g h x)^2) =
      (h:ℤ)*correlation z g 0 +
      2*∑ i ∈ range h, ((h:ℤ)-(i+1))*correlation z g (i+1) := by
  induction h with
  | zero => simp [window]
  | succ h ih =>
    have expand (x : G) : (window z g (h+1) x)^2 =
        (window z g h x)^2 + z (x+h • g)^2 + 2*(window z g h x*z (x+h • g)) := by
      simp only [window,sum_range_succ];ring
    have cross : (∑ x, window z g h x*z (x+h • g)) =
        ∑ i ∈ range h, correlation z g (i+1) := by
      simp only [window,sum_mul]
      rw [sum_comm]
      calc
        _ = ∑ i ∈ range h, correlation z g (h-i) := by
          apply sum_congr rfl;intro i hi;exact shifted_pair z g (mem_range.mp hi).le
        _ = ∑ i ∈ range h, correlation z g (i+1) := by
          rw [←sum_range_reflect (fun i => correlation z g (i+1)) h]
          apply sum_congr rfl;intro i hi;congr 1; have := mem_range.mp hi;omega
    have diag : (∑ x, z (x+h • g)^2) = correlation z g 0 := by
      simpa [correlation,pow_two] using Equiv.sum_comp (Equiv.addRight (h • g)) (fun x => z x*z x)
    have addWeights :
        (∑ i ∈ range (h+1), (((h+1:ℕ):ℤ)-(i+1))*correlation z g (i+1)) =
        (∑ i ∈ range h, ((h:ℤ)-(i+1))*correlation z g (i+1)) +
        ∑ i ∈ range h, correlation z g (i+1) := by
      rw [sum_range_succ,←sum_add_distrib]
      simp only [Nat.cast_add,Nat.cast_one,sub_self,zero_mul,add_zero]
      apply sum_congr rfl;intro i _;ring
    simp_rw [expand]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,ih,diag,cross,addWeights]
    push_cast;ring

theorem finite_vdc {G : Type} [Fintype G] [AddCommGroup G] (z : G→ℤ) (g : G) (h : ℕ) :
    ((h:ℤ)*∑ x, z x)^2 ≤ Fintype.card G *
      ((h:ℤ)*correlation z g 0+2*∑ i ∈ range h, ((h:ℤ)-(i+1))*correlation z g (i+1)) := by
  have total : (∑ x, window z g h x) = (h:ℤ)*∑ x,z x := by
    simp only [window];rw [sum_comm]
    calc
      _ = ∑ _i ∈ range h, ∑ x,z x := by
        apply sum_congr rfl;intro i _;exact Equiv.sum_comp (Equiv.addRight (i • g)) z
      _ = _ := by simp
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset G)) (f := window z g h)
  simpa only [total,card_univ,window_energy] using cs

open Finset

def pad (L N : ℕ) (a : ℕ→ℤ) (x : Fin L) : ℤ := if x.val<N then a x.val else 0

def lag (a : ℕ→ℤ) (N d : ℕ) : ℤ :=
  ∑ j ∈ range (N-d), a j*a (j+d)

theorem trim {A B : ℕ} (h : A≤B) (v : ℕ→ℤ) :
    (∑ i ∈ range B, if i<A then v i else 0) = ∑ i ∈ range A,v i := by
  rw [←sum_filter]
  congr 1;ext i;simp;omega

theorem sum_pad {L N : ℕ} (hn : N≤L) (a : ℕ→ℤ) :
    (∑ x : Fin L, pad L N a x) = ∑ i∈range N,a i := by
  exact (Fin.sum_univ_eq_sum_range (fun i => if i<N then a i else 0) L).trans (trim hn a)

theorem pad_corr {L N d : ℕ} [NeZero L] (hn : N≤L) (dd : d<L)
    (room : N+d≤L) (a : ℕ→ℤ) :
    correlation (pad L N a) 1 d = lag a N d := by
  have term (x : Fin L) : pad L N a x * pad L N a (x+d • 1) =
      if x.val < N-d then a x.val*a (x.val+d) else 0 := by
    by_cases inside : x.val<N
    · have shift : (x+d • (1 : Fin L)).val=x.val+d := by
        have value (j : ℕ) (hj : j<L) : (j • (1 : Fin L)).val = j := by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [succ_nsmul,Fin.val_add,ih (by omega)]
            have hL : 1 < L := by omega
            have one : (1:Fin L).val=1 := Nat.mod_eq_of_lt hL
            rw [one,Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add,value d dd,Nat.mod_eq_of_lt (by omega)]
      by_cases both : x.val<N-d
      · simp [pad,inside,both,shift,show x.val+d<N by omega]
      · simp [pad,inside,both,shift,show ¬x.val+d<N by omega]
    · simp [pad,inside,show ¬x.val<N-d by omega]
  simp only [correlation,term,lag]
  exact (Fin.sum_univ_eq_sum_range (fun i => if i<N-d then a i*a (i+d) else 0) L).trans
    (trim (by omega) _)

theorem interval_vdc {N H : ℕ} (n0 : 0<N) (h0 : 0<H) (a : ℕ→ℤ) :
    ((H:ℤ)*∑ i∈range N,a i)^2 ≤ ((N+H-1:ℕ):ℤ) *
      ((H:ℤ)*lag a N 0 + 2*∑ i∈range (H-1), ((H:ℤ)-(i+1))*lag a N (i+1)) := by
  let L := N+H-1
  have large : N≤L := by dsimp [L];omega
  have lpos : 0<L := by omega
  let _ : NeZero L := ⟨lpos.ne'⟩
  have strong := finite_vdc (pad L N a) 1 H
  rw [sum_pad large,Fintype.card_fin,pad_corr large lpos (by omega)] at strong
  have last : H=H-1+1 := by omega
  have sums : (∑ i∈range H, ((H:ℤ)-(i+1))*correlation (pad L N a) 1 (i+1)) =
      ∑ i∈range (H-1), ((H:ℤ)-(i+1))*lag a N (i+1) := by
    conv_lhs => enter [1]; rw [last]
    rw [sum_range_succ]
    have endw : (H:ℤ)-((H-1:ℕ)+1)=0 := by omega
    rw [endw,zero_mul,add_zero]
    apply sum_congr rfl;intro i hi
    have il := mem_range.mp hi
    rw [pad_corr large (by dsimp [L];omega) (by dsimp [L];omega)]
  rw [sums] at strong;exact strong

theorem log_window_le {n : ℕ} (big : 10^9+100<n) :
    1024*(n.log2+1)^2 ≤ n ∧ n ≤ (n.log2+1)*(n/n.log2) := by
  have nz : n≠0 := by omega
  have twenty : 20 ≤ n.log2 := (Nat.le_log2 nz).mpr (by norm_num at big ⊢;omega)
  have growth (k : ℕ) (hk : 20≤k) : 1024*(k+1)^2 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      nlinarith [Nat.mul_self_le_mul_self hk]
  have win := (growth _ twenty).trans ((Nat.le_log2 nz).mp (le_refl n.log2))
  have sq : n.log2*n.log2≤n := by nlinarith only [win]
  have kp : 0<n.log2 := by omega
  have quo : n.log2≤n/n.log2 := (Nat.le_div_iff_mul_le kp).mpr sq
  have rem := Nat.mod_lt n kp
  have e := Nat.mod_add_div n n.log2
  exact ⟨win,by rw [Nat.add_mul,one_mul];omega⟩

theorem diagonal_budget {n : ℕ} (big : 10^9+100<n) {C D : ℤ} (diag : D≤2*(n:ℤ))
    (poscorr : 10*C ≤ 7*(n:ℤ)*(1024*((n.log2:ℤ)+1)^2)) :
    let H : ℤ := 1024*((n.log2:ℤ)+1)^2
    let L : ℤ := 2*n+H-1
    let T : ℤ := (n/n.log2:ℕ)
    200*L*C ≤ H^2*T^2-100*L*H*D := by
  dsimp only
  let H : ℤ := 1024*((n.log2:ℤ)+1)^2
  let L : ℤ := 2*n+H-1
  let T : ℤ := (n/n.log2:ℕ)
  change 200*L*C ≤ H^2*T^2-100*L*H*D
  change 10*C≤7*(n:ℤ)*H at poscorr
  obtain ⟨win,quo⟩ := log_window_le big
  have hw : H≤n := by dsimp [H]; exact_mod_cast win
  have hq : (n:ℤ)≤((n.log2:ℤ)+1)*T := by dsimp [T];exact_mod_cast quo
  have hH : 0 ≤ H := by dsimp [H];positivity
  have hL : 0 ≤ L := by
    dsimp [L]
    have nh : 0<(n:ℤ) := by exact_mod_cast (show 0<n by omega)
    omega
  have hl : L≤3*n := by dsimp [L];omega
  have sq : (n:ℤ)^2 ≤ (((n.log2:ℤ)+1)*T)^2 := pow_le_pow_left₀ (by positivity) hq _
  have scale : 1024*(n:ℤ)^2 ≤ H*T^2 := by dsimp [H]; nlinarith only [sq]
  have b1 := mul_le_mul_of_nonneg_left poscorr (mul_nonneg (by norm_num : (0:ℤ)≤20) hL)
  have b2 := mul_le_mul_of_nonneg_left diag (mul_nonneg (mul_nonneg (by norm_num : (0:ℤ)≤100) hL) hH)
  have b3 := mul_le_mul_of_nonneg_right hl (mul_nonneg (Int.natCast_nonneg n) hH)
  have b4 := mul_le_mul_of_nonneg_left scale hH
  nlinarith only [b1,b2,b3,b4,mul_nonneg (sq_nonneg (n:ℤ)) hH]

open Finset

def sifted (n j : ℕ) : ℤ :=
  let m := n^2+1+j
  if (n+1)^2 ≤ m.minFac^3 then jacobiSym (n:ℤ) m else 0

theorem sifted_diagonal (n : ℕ) : (∑ j∈range (2*n), sifted n j^2) ≤ 2*(n:ℤ) := by
  have point (j) : sifted n j^2 ≤ 1 := by
    simp only [sifted]; split
    next _ =>
      rcases jacobiSym.trichotomy (n:ℤ) (n^2+1+j) with h|h|h <;> rw [h] <;> norm_num
    next _ => norm_num
  calc
    _ ≤ ∑ j ∈ range (2*n), (1:ℤ) := sum_le_sum (fun j _ => point j)
    _ = _ := by simp

/-- An alternative sufficient estimate with no diagonal contribution in its statement. -/
theorem allowance_suffices
    (alt : ∀ n : ℕ, 10^9+100 < n → ¬IsSquare n →
      (∑ j∈range (2*n),sifted n j)<0 →
      let H := 1024*(n.log2+1)^2
      10*(∑ i∈range (H-1), ((H:ℤ)-(i+1))*lag (sifted n) (2*n) (i+1)) ≤ 7*(n:ℤ)*H) :
    H1 := by
  intro n big ns
  dsimp only
  intro neg
  let H := 1024*(n.log2+1)^2
  let C := ∑ i∈range (H-1), ((H:ℤ)-(i+1))*lag (sifted n) (2*n) (i+1)
  let D := ∑ i∈range (2*n), sifted n i^2
  have e := alt n big ns neg
  have poscorr : 10*C ≤ 7*(n:ℤ)*(1024*((n.log2:ℤ)+1)^2) := by
    change 10*C≤7*(n:ℤ)*(H:ℤ) at e
    simpa only [H,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using e
  have b := diagonal_budget big (C := C) (D := D) (sifted_diagonal n) poscorr
  change 200*((2*n+H-1:ℕ):ℤ)*C ≤ (H:ℤ)^2*((n/n.log2:ℕ):ℤ)^2-100*((2*n+H-1:ℕ):ℤ)*H*D
  have nz : 1≤2*n+H := by omega
  simpa only [Nat.cast_sub nz,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    H,Nat.cast_pow] using b

theorem vdc_is_proved : H2 := by
  intro N H hn hh a
  simpa only [lag,Nat.sub_zero,Nat.add_zero,pow_two] using interval_vdc hn hh a

end OMA.R_OeisA185150_conjecture_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_OeisA185150_conjecture_R1_H2_R2_H2_R1.H2 := OMA.R_OeisA185150_conjecture_R1_H2_R2_H2_R1.vdc_is_proved
