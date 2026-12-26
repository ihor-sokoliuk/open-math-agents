import OMAReductions.R_oeis_a245853_R1_H1_R1_H2_R1

/-! # Two decimal digits per lift
At a fixed suffix the next block belongs to one residue class modulo four. -/
namespace OMA.R_oeis_a245853_R1_H1_R1_H2_R1
open Finset

def blocks (c : ℕ) := (range 100).filter (fun b => b%10≠0 ∧ b/10≠0 ∧ (c+b)%4=0)
def level : ℕ → Finset ℕ := Nat.rec {0} (fun i S =>
  S.biUnion (fun a => (blocks (a/4^i)).image (fun b => a+100^i*b)))

theorem block_size (c : ℕ) : (blocks c).card ≤ 23 := by
  have table : ∀ r : Fin 4, (blocks r.val).card ≤ 23 := by decide +kernel
  have eq : blocks c=blocks (c%4) := by
    ext b
    simp [blocks,Nat.mod_add_mod]
  rw [eq]
  exact table ⟨c%4,Nat.mod_lt _ (by decide)⟩

theorem size (i : ℕ) : (level i).card ≤ 23^i := by
  induction i with
  | zero => simp [level]
  | succ i ih =>
    change ((level i).biUnion _).card ≤ _
    calc
      _ ≤ ∑ a∈level i, ((blocks (a/4^i)).image (fun b => a+100^i*b)).card := card_biUnion_le
      _ ≤ ∑ _a∈level i, 23 := sum_le_sum fun _ _ => card_image_le.trans (block_size _)
      _ ≤ _ := by simpa [pow_succ] using Nat.mul_le_mul_right 23 ih

theorem bounded {i a : ℕ} (h : a∈level i) : a < 100^i := by
  induction i generalizing a with
  | zero => simpa [level] using h
  | succ i ih =>
    obtain ⟨x,hx,mem⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp mem
    have sm := ih hx
    have lt : b < 100 := mem_range.mp (mem_filter.mp hb).1
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (100^i) (by omega : b+1 ≤ 100)]

theorem scale (i : ℕ) : 100^i = 4^i*25^i := by rw [←mul_pow];norm_num
theorem twentyfive (i : ℕ) : 25^i ≡ 1 [MOD 4] := by
  simpa using (show 25 ≡ 1 [MOD 4] by decide).pow i

theorem carry {n i : ℕ} (h : 4^(i+1) ∣ n) :
    (n%100^i/4^i + n/100^i%100)%4=0 := by
  let a := n%100^i
  let b := n/100^i%100
  have divbase (j : ℕ) : 4^j ∣ 100^j := ⟨25^j,scale j⟩
  have da : 4^i ∣ a := (Nat.dvd_mod_iff (divbase i)).2 ((pow_dvd_pow _ (Nat.le_succ i)).trans h)
  have next := (Nat.dvd_mod_iff (divbase (i+1))).2 h
  have eq : n%100^(i+1)=a+100^i*b := by rw [pow_succ,Nat.mod_mul]
  rw [eq,pow_succ,scale i,←Nat.div_mul_cancel da] at next
  have reduced : 4∣a/4^i+25^i*b := by
    apply (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 4^i)).mp
    convert next using 1 <;> ring
  have rel : a/4^i+25^i*b ≡ a/4^i+b [MOD 4] := by
    simpa using (Nat.ModEq.refl (a/4^i)).add ((twentyfive i).mul (Nat.ModEq.refl b))
  exact Eq.trans (Eq.symm rel) (Nat.mod_eq_zero_of_dvd reduced)

theorem append_iff (n i : ℕ) :
    n%100^(i+1)∈level (i+1) ↔ n%100^i∈level i ∧ n/100^i%100∈blocks (n%100^i/4^i) := by
  have m := Nat.mod_lt n (by positivity : 0 < 100^i)
  rw [pow_succ,Nat.mod_mul]
  constructor
  · intro h
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,eq⟩ := mem_image.mp h
    have sm := bounded ha
    change a+100^i*b=n%100^i+100^i*(n/100^i%100) at eq
    have e := congrArg (· % (100^i)) eq
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt m] at e
    subst a
    have eb : b=n/100^i%100 := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 100^i)
      exact Nat.add_left_cancel eq
    subst b
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact mem_biUnion.mpr ⟨_,ha,mem_image.mpr ⟨_,hb,rfl⟩⟩

theorem peel {q : ℕ} (large : 100 ≤ q) :
    0∉Nat.digits 10 q ↔ (q%100)%10≠0 ∧ (q%100)/10≠0 ∧ 0∉Nat.digits 10 (q/100) := by
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : q≠0),
    Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : q/10≠0)]
  simp only [List.mem_cons,not_or]
  rw [Nat.div_div_eq_div_mul]
  have a : q%100%10=q%10 := Nat.mod_mod_of_dvd _ (by decide)
  have b : q%100/10=q/10%10 := Nat.mod_mul_right_div_self q 10 10
  rw [a,b]
  tauto

theorem path (n i : ℕ) (large : 100^i ≤ n) (div : 4^i∣n) :
    0∉Nat.digits 10 n ↔ n%100^i∈level i ∧ 0∉Nat.digits 10 (n/100^i) := by
  induction i with
  | zero => simp [level,Nat.mod_one]
  | succ i ih =>
    have h := ih ((Nat.pow_le_pow_right (by decide : 0<100) (Nat.le_succ i)).trans large)
      ((pow_dvd_pow _ (Nat.le_succ i)).trans div)
    have qlarge : 100 ≤ n/100^i := (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by simpa [pow_succ,mul_comm] using large)
    rw [h,peel qlarge,append_iff]
    simp only [blocks,mem_filter,mem_range,Nat.mod_lt _ (by decide : 0 < 100),true_and,carry div,and_true]
    rw [Nat.div_div_eq_div_mul,pow_succ]
    tauto

theorem paired : H2 := ⟨size,path⟩

theorem equivalent : H1 ↔ OMA.R_oeis_a245853_R1_H1_R1.H2 := by
  refine ⟨fun h => main h paired,?_⟩
  intro old k hk list lo digits
  change 12^k%100^(k/2)∈level (k/2) → 0∈Nat.digits 10 (12^k/100^(k/2))
  intro low
  by_contra clean
  have big : 100^(k/2) ≤ 12^k := calc
    _ = 10^(2*(k/2)) := by rw [pow_mul];norm_num
    _ ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  have div : 4^(k/2) ∣ 12^k := (pow_dvd_pow _ (by omega : k/2 ≤ k)).trans
    (pow_dvd_pow_of_dvd (by decide : 4∣12) k)
  exact (path _ _ big div).mpr ⟨low,clean⟩ (old k hk list lo digits)

end OMA.R_oeis_a245853_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a245853_R1_H1_R1_H2_R1.H2 :=
  OMA.R_oeis_a245853_R1_H1_R1_H2_R1.paired
