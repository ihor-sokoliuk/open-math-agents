import OMAReductions.R_oeis_a056826_R1

/-!
# Fixed-modulus exclusions for the Ordowski recurrence

Fourteen recurring prime divisors through 300 impose periodic index exclusions.
Extrapolating these conditions back to index ten omits exactly six surviving
indices and admits ten further indices with small prime divisors. H1 covers
the six exceptions. H2 covers the periodic survivors after deleting those ten.
A repeated pair of consecutive residues certifies each infinite tail.
-/

-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a056826_R1_H3_R1
open OMA.S_oeis_a056826

def H1 : Prop := ∀ n ∈ ([27, 28, 89, 91, 120, 129] : List ℕ), (b n).Prime →
    let p := b n
    ∀ q : ℕ, q.Prime → 4 * p ∣ q - 1 → q ^ 2 ≤ (p ^ p + 1) / (p + 1) →
      (-(p : ZMod q)) ^ p ≠ 1

def H2 : Prop := ∀ n : ℕ, 10 ≤ n → n ∉ ([12, 16, 17, 25, 32, 35, 56, 57, 95, 136] : List ℕ) →
    (∀ e ∈ ([(4,[2]),(10,[3]),(9,[6]),(16,[2, 13]),(25,[3]),(172,[129]),(135,[22, 91]),(131,[4]),(31,[27]),(74,[13, 22, 29]),(169,[44, 66]),(54,[49]),(268,[172, 237, 263]),(150,[37, 88, 149])] : List (ℕ × List ℕ)), n % e.1 ∉ e.2) → (b n).Prime →
    let p := b n
    ∀ q : ℕ, q.Prime → 4 * p ∣ q - 1 → q ^ 2 ≤ (p ^ p + 1) / (p + 1) →
      (-(p : ZMod q)) ^ p ≠ 1

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a056826_R1.H3 := by
  intro h₁ h₂
  have odd_square_mod_eight {a : ℕ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
    have he : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases he with h | h | h | h <;> rw [h] <;> decide
  have b_pair_odd (n : ℕ) : b n % 2 = 1 ∧ b (n + 1) % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hx := odd_square_mod_eight ih.1
      have hy := odd_square_mod_eight ih.2
      change b (n + 1) % 2 = 1 ∧ ((b (n + 1) ^ 2 + b n ^ 2) / 2) % 2 = 1
      exact ⟨ih.2, by omega⟩
  have b_steps_up (n : ℕ) : 3 ≤ b (n + 1) ∧ b (n + 1) < b (n + 2) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hx : 3 ≤ b (n + 2) := by omega
      refine ⟨hx, ?_⟩
      change b (n + 2) < (b (n + 2) ^ 2 + b (n + 1) ^ 2) / 2
      have hs : 3 * b (n + 2) ≤ b (n + 2) ^ 2 := by
        simpa only [Nat.mul_comm 3, pow_two] using Nat.mul_le_mul_left (b (n + 2)) hx
      omega
  have b_mono : Monotone b := by
    apply monotone_nat_of_le_succ
    intro n
    cases n with
    | zero => decide
    | succ k => exact (b_steps_up k).2.le
  have twice (n : ℕ) : 2 * b (n+2) = b (n+1)^2 + b n^2 := by
    have hx := odd_square_mod_eight (b_pair_odd n).1
    have hy := odd_square_mod_eight (b_pair_odd n).2
    change 2 * ((b (n+1)^2 + b n^2)/2) = _
    omega
  let State := ℕ × ℕ
  let step (m : ℕ) (s : State) : State :=
    (s.2, (((m+1)/2) * (s.2^2+s.1^2)) % m)
  let drive (m : ℕ) (s : State) (k : ℕ) := (step m)^[k] s
  have drive_add (m : ℕ) (s : State) (a b : ℕ) :
      drive m s (a+b) = drive m (drive m s a) b := by
    simpa only [drive,Nat.add_comm a b] using Function.iterate_add_apply (step m) b a s
  let start (m : ℕ) : State := (1 % m,3 % m)
  let pos (m k : ℕ) := drive m (start m) k
  have pos_true {m : ℕ} (hm : m % 2 = 1) (n : ℕ) :
      pos m n = (b n % m,b (n+1) % m) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change drive m (start m) (n+1) = _
      rw [drive_add]
      change step m (pos m n) = _
      rw [ih]
      apply Prod.ext
      · rfl
      dsimp [step]
      have odd : (m+1)/2*2 = m+1 := by omega
      calc
        _ = (((m+1)/2)*(b (n+1)^2+b n^2)) % m := by simp only [Nat.mul_mod,Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
        _ = b (n+2) % m := by
          rw [← twice, ← mul_assoc,odd, Nat.add_mul]
          simp
  let Row := ℕ × ℕ × ℕ × List ℕ × List ℕ
  let scan (m : ℕ) (f : ℕ → Bool) (i : ℕ) (s : State) (k : ℕ) :=
    (List.range k).all fun j => (((drive m s j).1 == 0) == f (i+j))
  have scan_ok {m : ℕ} {f : ℕ → Bool} {i s k} (h : scan m f i s k = true)
      (j : ℕ) (hj : j < k) : ((drive m s j).1 = 0) ↔ f (i+j) = true := by
    have hit := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    have eq : ((drive m s j).1 == 0) = f (i+j) := beq_iff_eq.mp hit
    simpa using (congrArg (fun v : Bool => v = true) eq).to_iff
  let valid (r : Row) : Bool :=
    decide (r.1 % 2 = 1) && decide (0 < r.2.2.1) &&
      decide (pos r.1 r.2.1 = pos r.1 (r.2.1+r.2.2.1)) &&
      scan r.1 r.2.2.2.1.contains 0 (start r.1) r.2.1 &&
      scan r.1 (fun i => r.2.2.2.2.contains (i%r.2.2.1)) r.2.1 (pos r.1 r.2.1) r.2.2.1
  let predicts (r : Row) (n : ℕ) : Bool :=
    if n < r.2.1 then r.2.2.2.1.contains n else r.2.2.2.2.contains (n%r.2.2.1)
  have periodic {m z h : ℕ} (cycle : pos m z = pos m (z+h)) (k i : ℕ) :
      pos m (z+h*k+i) = pos m (z+i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have shift (u : ℕ) : pos m (z+h+u) = pos m (z+u) := by
        simpa only [pos,drive_add m (start m) (z+h) u,drive_add m (start m) z u] using congrArg (fun s => drive m s u) cycle.symm
      rw [Nat.mul_succ]
      rw [show z + (h*k+h)+i=z+h+(h*k+i) by omega,shift,← Nat.add_assoc,ih]
  have exact_row {r : Row} (hv : valid r = true) (n : ℕ) : r.1 ∣ b n ↔ predicts r n = true := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hm,hp⟩,cycle⟩,early⟩,tail⟩ := hv
    rw [Nat.dvd_iff_mod_eq_zero, ← show (pos r.1 n).1 = b n % r.1 from congrArg Prod.fst (pos_true hm n)]
    by_cases h : n < r.2.1
    · simpa [predicts,h,pos] using scan_ok early n h
    · let j := (n-r.2.1)%r.2.2.1
      let k := (n-r.2.1)/r.2.2.1
      have hj : j < r.2.2.1 := Nat.mod_lt _ hp
      have he : n = r.2.1+r.2.2.1*k+j := by dsimp [k,j]; have := Nat.mod_add_div (n-r.2.1) r.2.2.1; omega
      have hmod : n % r.2.2.1 = (r.2.1+j)%r.2.2.1 := by
        rw [he]; simp [Nat.add_mod]
      have hs := scan_ok (m:=r.1) (f:=fun i => r.2.2.2.2.contains (i%r.2.2.1)) (i:=r.2.1) (s:=pos r.1 r.2.1) tail j hj
      rw [show pos r.1 n = pos r.1 (r.2.1+j) by rw [he]; exact periodic cycle k j]
      simpa only [predicts,if_neg h,hmod,pos,drive_add r.1 (start r.1) r.2.1 j] using hs
  let rows : List Row := [
    (5,4,4,[2],[2]),
    (13,10,10,[],[3]),
    (17,7,9,[3],[]),
    (29,1,9,[],[6]),
    (37,19,16,[5],[]),
    (41,29,21,[7],[]),
    (61,42,16,[12, 35],[2, 13]),
    (73,67,11,[18, 34, 56],[]),
    (89,78,36,[42],[]),
    (97,86,25,[],[3]),
    (101,67,42,[6, 16, 54],[]),
    (113,45,3,[32],[]),
    (157,142,172,[4, 25, 136],[129]),
    (173,116,135,[95],[22, 91]),
    (181,33,131,[],[4]),
    (193,123,31,[],[27]),
    (197,20,74,[],[13, 22, 29]),
    (229,0,169,[],[44, 66]),
    (233,258,35,[32, 73],[]),
    (241,48,54,[],[49]),
    (269,94,132,[50, 57],[]),
    (281,111,268,[17],[172, 237, 263]),
    (293,4,150,[],[37, 88, 149])]
  have cert : ∀ r ∈ rows, valid r = true ∧ r.1.Prime ∧ r.1 ≤ 300 ∧ r.2.1 ≤ 258 := by
    dsimp only [rows,valid,pos,drive,start,scan,step,State,Row]
    decide +kernel
  let flagged (k : ℕ) := rows.any (fun r => predicts r k)
  intro n hn _ hp
  have clearSieve : flagged n = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨r,hr,h⟩ := List.any_eq_true.mp hit
    obtain ⟨hv,prime,hsmall,_⟩ := cert r hr
    have hd := (exact_row hv n).mpr h
    have eq := (Nat.prime_dvd_prime_iff_eq prime hp).mp hd
    have bound := b_mono (show 5 ≤ n by omega)
    have big : 300 < b 5 := by decide
    omega
  by_cases ht : n < 258
  · have finiteCheck : ∀ k ∈ Finset.range 258, 10 ≤ k → flagged k = false → k ∈ ([27, 28, 89, 91, 120, 129] : List ℕ) ∨ (k ∉ ([12, 16, 17, 25, 32, 35, 56, 57, 95, 136] : List ℕ) ∧ ∀ e ∈ ([(4,[2]),(10,[3]),(9,[6]),(16,[2, 13]),(25,[3]),(172,[129]),(135,[22, 91]),(131,[4]),(31,[27]),(74,[13, 22, 29]),(169,[44, 66]),(54,[49]),(268,[172, 237, 263]),(150,[37, 88, 149])] : List (ℕ × List ℕ)), k % e.1 ∉ e.2) := by
      dsimp only [flagged,rows,predicts,Row]
      decide +kernel
    rcases finiteCheck _ (Finset.mem_range.mpr ht) hn clearSieve with he | ⟨hh,hr⟩
    · exact h₁ n he hp
    · exact h₂ n hn hh hr hp
  · have clean : n ∉ ([12, 16, 17, 25, 32, 35, 56, 57, 95, 136] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
    apply h₂ n hn clean _ hp
    intro e he hm
    have table : ∀ f ∈ ([(4,[2]),(10,[3]),(9,[6]),(16,[2, 13]),(25,[3]),(172,[129]),(135,[22, 91]),(131,[4]),(31,[27]),(74,[13, 22, 29]),(169,[44, 66]),(54,[49]),(268,[172, 237, 263]),(150,[37, 88, 149])] : List (ℕ × List ℕ)), ∃ r ∈ rows, f = (r.2.2.1,r.2.2.2.2) := by
      dsimp only [rows,Row]
      decide +kernel
    obtain ⟨r,hr,rfl⟩ := table e he
    have hpre := (cert r hr).2.2.2
    have hit : predicts r n = true := by simpa [predicts,if_neg (by omega : ¬ n < r.2.1)] using hm
    have fails : flagged n = true := List.any_eq_true.mpr ⟨r,hr,hit⟩
    simp [clearSieve] at fails

end OMA.R_oeis_a056826_R1_H3_R1
