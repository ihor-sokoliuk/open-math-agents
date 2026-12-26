import OMAReductions.R_oeis_a030701_R1_H3_R1_H3_R1

/-! # Digit pairs and period-sized exponent blocks

Extend the parent modular suffix framework, retaining the precise
residue hypotheses in the reduction. All suffix estimates below hold at every
depth and use ordinary natural divisibility and counting.

Parent source
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a030701.R1.H3.R1.lean
-/
open Finset
namespace ZeroFreePowers

private def good (x d : ℕ) : Prop := ∀ i : Fin d, x / 10^i.val % 10 ≠ 0
private instance (x d : ℕ) : Decidable (good x d) := by unfold good; infer_instance
private def blocks (r : ℕ) := (range 100).filter fun b =>
  b%10≠0 ∧ b/10≠0 ∧ (r+b)%4=0
private lemma blockCount (r : ℕ) (hr : r<4) : (blocks r).card ≤ 23 := by
  have bound : ∀ z : Fin 4, (blocks z.val).card ≤ 23 := by decide +kernel
  exact bound ⟨r,hr⟩

private def tree : ℕ → Finset ℕ
  | 0 => {0}
  | h+1 => (tree h).biUnion fun x => (blocks (x/4^h%4)).image fun b => x+100^h*b

private lemma treeSize (h : ℕ) : (tree h).card ≤ 23^h := by
  induction h with
  | zero => simp [tree]
  | succ h ih =>
    unfold tree
    calc _ ≤ ∑ x ∈ tree h, ((blocks (x / 4^h % 4)).image fun b => x+100^h*b).card := card_biUnion_le
         _ ≤ ∑ _x ∈ tree h, 23 := sum_le_sum fun x _ => card_image_le.trans
            (blockCount _ (Nat.mod_lt _ (by decide)))
         _ ≤ 23^(h+1) := by simp [pow_succ]; nlinarith

private lemma mulPow (h : ℕ) : 100^h = 4^h * 25^h := by rw [←mul_pow]; rfl
private lemma tenPow (h : ℕ) : 10^(2*h) = 100^h := by rw [pow_mul]; rfl

private lemma inTree (x h : ℕ) (hd : 4^h ∣ x) (digits : good x (2*h)) : x%100^h∈tree h := by
  induction h with
  | zero => simp [tree,Nat.mod_one]
  | succ h ih =>
    let M := 100^h
    let a := x%M
    let b := x/M%100
    have hh : 4^h ∣ x := dvd_trans (pow_dvd_pow 4 (by omega : h≤h+1)) hd
    have low : good x (2*h) := fun i => digits ⟨i.val,by have := i.isLt; omega⟩
    have am : a ∈ tree h := ih hh low
    have ad : 4^h ∣ a := (Nat.dvd_mod_iff (show 4^h∣M from ⟨25^h,mulPow _⟩)).mpr hh
    have xa : x%100^(h+1)=a+M*b := by rw [pow_succ,Nat.mod_mul]
    have dv : 4^(h+1) ∣ a+M*b := by
      rw [←xa]
      exact (Nat.dvd_mod_iff ⟨25^(h+1),mulPow _⟩).mpr hd
    have dc : 4 ∣ a/4^h+25^h*b := by
      apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<4^h)
      rw [Nat.mul_add,Nat.mul_div_cancel' ad,←Nat.mul_assoc,←mulPow,←pow_succ]
      exact dv
    have congr := (Nat.modEq_zero_iff_dvd.mpr dc)
    have co : 25^h ≡ 1 [MOD 4] := by
      simpa using (show 25≡1 [MOD 4] by decide).pow h
    have eq : (a/4^h+b)%4=0 := by
      have eq' := (Nat.ModEq.refl (a/4^h)).add (co.mul_right b)
      have eq'' := eq'.symm.trans congr
      simpa [Nat.ModEq] using eq''
    have first := digits ⟨2*h,by omega⟩
    have second := digits ⟨2*h+1,by omega⟩
    change x/10^(2*h)%10≠0 at first
    rw [tenPow] at first
    change x/10^(2*h+1)%10≠0 at second
    rw [pow_succ,tenPow,←Nat.div_div_eq_div_mul,←Nat.mod_mul_right_div_self] at second
    have bm : b∈blocks (a/4^h%4) := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_,?_,?_⟩
      · simpa [b,M,Nat.mod_mod_of_dvd _ (by decide : 10∣100)] using first
      · exact second
      · simpa [Nat.add_mod_mod] using eq
    rw [xa]
    exact mem_biUnion.mpr ⟨a,am,mem_image.mpr ⟨b,bm,rfl⟩⟩

private lemma rawBound (h : ℕ) :
    ((range (100^h)).filter fun x => 4^h ∣ x ∧ good x (2*h)).card ≤ 23^h := by
  apply (card_le_card _).trans (treeSize h)
  intro x hx
  obtain ⟨lt,hd,hg⟩ := mem_filter.mp hx
  simpa [Nat.mod_eq_of_lt (mem_range.mp lt)] using inTree x h hd hg

private lemma sixteenth (k t : ℕ) : 16^t ≡ 1 [MOD 5^(k+1)] ↔ 5^k ∣ t := by
  by_cases tz : t=0
  · simp [tz,Nat.ModEq]
  have pp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have big : 1 < 16^t := Nat.one_lt_pow tz (by decide)
  have vv := padicValNat.pow_sub_pow (p:=5) (by decide : Odd 5)
    (by decide : 1<16) (by decide : 5∣16-1) (by decide : ¬5∣16) tz
  simp only [one_pow] at vv
  have v : padicValNat 5 (16-1)=1 := by
    have lower := (padicValNat_dvd_iff_le (by decide : 16-1≠0)).mp (by decide : 5^1∣16-1)
    have upper : ¬2≤padicValNat 5 (16-1) := by
      intro h
      exact (by decide : ¬5^2∣16-1) ((padicValNat_dvd_iff_le (by decide : 16-1≠0)).mpr h)
    omega
  rw [v] at vv
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' big.le,padicValNat_dvd_iff_le (by omega),
    padicValNat_dvd_iff_le tz,vv]
  omega

private lemma period (k t : ℕ) : 4^t ≡ 1 [MOD 5^(k+1)] ↔ 2*5^k ∣ t := by
  have parity (h : 4^t ≡ 1 [MOD 5^(k+1)]) : 2∣t := by
    have small := h.of_dvd (show 5∣5^(k+1) by simp [pow_succ])
    by_contra ne
    have eq : t=2*(t/2)+1 := by omega
    rw [eq,pow_succ,pow_mul] at small
    have z : 16^(t/2) ≡ 1 [MOD 5] := by simpa using (show 16≡1 [MOD 5] by decide).pow (t/2)
    have bad : 4 ≡ 1 [MOD 5] := (z.mul_right 4).symm.trans small
    exact (by decide : ¬4≡1 [MOD 5]) bad
  by_cases ev : 2∣t
  · obtain ⟨u,rfl⟩ := ev
    rw [pow_mul]
    change (16^u ≡ 1 [MOD 5^(k+1)]) ↔ 2*5^k ∣ 2*u
    rw [sixteenth,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
  · exact iff_of_false (fun h => ev (parity h)) (fun h => ev (dvd_trans (dvd_mul_right ..) h))


private lemma separated (h a b : ℕ) (ab : a<b) (bb : b<25^(h+1))
    (eq : 4^a%100^(h+2)=4^b%100^(h+2)) : False := by
  let k := 2*(h+1)
  have pp : 5^k=25^(h+1) := by dsimp [k]; rw [pow_mul]; rfl
  have divisor : 5^(k+1) ∣ 100^(h+2) := by
    apply dvd_trans (Nat.pow_dvd_pow 5 (by dsimp [k]; omega : k+1≤2*(h+2)))
    rw [pow_mul]
    exact ⟨4^(h+2),by rw [mulPow]; ring⟩
  have zz : 4^a ≡ 4^b [MOD 5^(k+1)] := Nat.ModEq.of_dvd divisor eq
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ab.le
  rw [ht,pow_add 4 a t] at zz
  have same : 4^a*1 ≡ 4^a*4^t [MOD 5^(k+1)] := by simpa only [Nat.mul_one] using zz
  have cc : Nat.Coprime (5^(k+1)) (4^a) := ((by decide : Nat.Coprime 5 4).pow_left _).pow_right _
  have div := (period k t).mp (Nat.ModEq.cancel_left_of_coprime cc same).symm
  have le := Nat.le_of_dvd (by omega : 0<t) div
  rw [pp] at le
  omega

private def S (h : ℕ) := (Ico (25^h) (25^(h+1))).filter fun n => h+2≤n ∧ good (4^n) (2*(h+2))

private lemma scaleCard (h : ℕ) : (S h).card ≤ 23^(h+2) := by
  classical
  apply (card_le_card_of_injOn (fun n => 4^n%100^(h+2)) _ _).trans (treeSize (h+2))
  · intro n hn
    obtain ⟨_,e,g⟩ := mem_filter.mp hn
    exact inTree _ _ (Nat.pow_dvd_pow 4 e) g
  · intro a ha b hb eq
    obtain ⟨ra,_⟩ := mem_filter.mp ha
    obtain ⟨rb,_⟩ := mem_filter.mp hb
    rcases lt_trichotomy a b with lt|e|gt
    · exact (separated h a b lt (mem_Ico.mp rb).2 eq).elim
    · exact e
    · exact (separated h b a gt (mem_Ico.mp ra).2 eq.symm).elim

private lemma scaled (n : ℕ) (hn : 43<n) (no : 0 ∉ Nat.digits 10 (4^n)) : n ∈ S (Nat.log 25 n) := by
  let h := Nat.log 25 n
  have low : 25^h ≤ n := Nat.pow_log_le_self _ (by omega)
  have high : n<25^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  have len (k : ℕ) : 4*(k+3)≤25^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; nlinarith
  have enough : 4*(h+2) ≤ n := by
    cases e : h with
    | zero => simp [e] at high; omega
    | succ k => have := len k; rw [e] at low; omega
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨low,high⟩,by omega,?_⟩
  intro i bad
  apply no
  refine OMA.R_oeis_a030701_R1.digit_mem i.val _ ?_ bad
  have depth : 10^(i.val+1) ≤ 10^(2*(h+2)) := Nat.pow_le_pow_right (by decide) i.isLt
  apply depth.trans
  rw [tenPow]
  calc 100^(h+2) ≤ (4^4)^(h+2) := Nat.pow_le_pow_left (by decide : 100 ≤ 4^4) _
       _ = 4^(4*(h+2)) := (pow_mul ..).symm
       _ ≤ 4^n := Nat.pow_le_pow_right (by decide) enough

private lemma trim (d x : ℕ) (g : good x d) :
    0 ∈ Nat.digits 10 x ↔ 0 ∈ Nat.digits 10 (x/10^d) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have last := g ⟨0,by omega⟩
    change x/10^0%10≠0 at last
    simp only [pow_zero,Nat.div_one] at last
    have xp : x≠0 := by intro e; simp [e] at last
    have rem : good (x/10) d := by
      intro i
      have h := g ⟨i.val+1,by have := i.isLt; omega⟩
      change x/10^(i.val+1)%10≠0 at h
      simpa only [Nat.div_div_eq_div_mul,←pow_succ'] using h
    rw [Nat.digits_eq_cons_digits_div (by decide) xp,List.mem_cons,ih _ rem]
    simp [last,eq_comm (a:=0),Nat.div_div_eq_div_mul,pow_succ']

end ZeroFreePowers

theorem OMA.solution : OMA.R_oeis_a030701_R1_H3_R1_H3_R1.H2 := by
  exact ⟨ZeroFreePowers.rawBound,ZeroFreePowers.period,ZeroFreePowers.scaleCard,
    ZeroFreePowers.scaled,fun h n hn => by
      rw [←ZeroFreePowers.tenPow]
      exact ZeroFreePowers.trim _ _ (Finset.mem_filter.mp hn).2.2⟩
