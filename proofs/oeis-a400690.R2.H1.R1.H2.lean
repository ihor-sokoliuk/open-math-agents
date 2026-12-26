import OMAReductions.R_oeis_a400690_R2_H1_R1

/-! # Exact local classification and reconstruction for twenty prime cells

We use the twenty-cell coordinates of @ordinarybob's parent. The missing-residue
cardinality argument generalizes the parent's check of one explicit constellation.
-/
namespace TwentyCellWheel

private abbrev Q : ℕ := 1616615
private abbrev P : List ℕ := [5,7,11,13,17,19]
private abbrev D (s : Fin 20 → Bool) (i : Fin 20) : ℕ :=
  6*i.val + (if s i then 7 else 5)

private theorem qfacts (q : ℕ) (hq : q ∈ P) : q.Prime ∧ q ∣ Q ∧ q ≤ 19 := by
  simp only [P,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem localCRT (s : Fin 20 → Bool) :
    (∀ q ∈ P, ∃ j : ℕ, ∀ i, ¬ q ∣ 6*j+D s i) ↔
      ∃ a : Fin Q, ∀ q ∈ P, ∀ i, ¬ q ∣ 6*a.val+D s i := by
  constructor
  · intro h
    classical
    let res (q : ℕ) := if mem : q ∈ P then Classical.choose (h q mem) else 0
    have good (q : ℕ) (hq : q ∈ P) : ∀ i, ¬ q ∣ 6*res q+D s i := by
      simpa only [res,dif_pos hq] using Classical.choose_spec (h q hq)
    have pairs : P.Pairwise (fun a b => Nat.Coprime a b) := by decide
    let x := Nat.chineseRemainderOfList res id P pairs
    have lt : x.val < Q := Nat.chineseRemainderOfList_lt_prod res id P pairs
      (fun q hq => (qfacts q hq).1.ne_zero)
    refine ⟨⟨x.val,lt⟩,?_⟩
    intro q hq i dv
    have eq : x.val ≡ res q [MOD q] := x.prop q hq
    exact good q hq i (((eq.mul_left 6).add_right (D s i)).dvd_iff (dvd_refl q) |>.mp dv)
  · rintro ⟨a,h⟩ q hq
    exact ⟨a.val,h q hq⟩

private theorem large_local (s : Fin 20 → Bool) (p : ℕ) (hp : p.Prime) (big : 20 < p) :
    ∃ j : ℕ, ∀ i, ¬ p ∣ 6*j+D s i := by
  let used := Finset.univ.image (fun i : Fin 20 => D s i % p)
  have size : used.card ≤ 20 := calc
    _ ≤ (Finset.univ : Finset (Fin 20)).card := Finset.card_image_le
    _ = 20 := by simp
  have missing : ¬ Finset.range p ⊆ used := by
    intro sub
    have le := Finset.card_le_card sub
    rw [Finset.card_range] at le
    omega
  obtain ⟨x,hx,absent⟩ := Finset.not_subset.mp missing
  have xp := Finset.mem_range.mp hx
  have cop : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr fun z =>
    (not_le_of_gt (by omega : 6 < p)) (Nat.le_of_dvd (by decide) z)
  let c := Nat.chineseRemainder cop (p-x) 0
  have dc : 6 ∣ c.val := Nat.modEq_zero_iff_dvd.mp c.prop.2
  obtain ⟨j,hj⟩ := dc
  refine ⟨j,?_⟩
  intro i dv
  have eq : 6*j ≡ p-x [MOD p] := hj ▸ c.prop.1
  have div : p ∣ p-x+D s i := (((eq.add_right _).dvd_iff (dvd_refl p)).mp dv)
  have zero := Nat.mod_eq_zero_of_dvd div
  have pol : p-x+D s i+x=D s i+p := by omega
  have residue : D s i%p=x := calc
    _ = (D s i+p)%p := by simp
    _ = (p-x+D s i+x)%p := by rw [pol]
    _ = x := by rw [Nat.add_mod,zero,zero_add]; simp [Nat.mod_eq_of_lt xp]
  exact absent (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,residue⟩)

private theorem smallprime (q : ℕ) (hp : q.Prime) (hq : q ≤ 20) :
    q=2 ∨ q=3 ∨ q ∈ P := by
  have finite : ∀ v : Fin 21, v.val.Prime → v.val=2 ∨ v.val=3 ∨ v.val ∈ P := by decide
  exact finite ⟨q,by omega⟩ hp

private theorem auto23 (s : Fin 20 → Bool) (j : ℕ) (i : Fin 20) :
    ¬ 2 ∣ 6*j+D s i ∧ ¬ 3 ∣ 6*j+D s i := by
  unfold D
  cases s i <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

private theorem local_class (s : Fin 20 → Bool) :
    (∀ q : ℕ, q.Prime → ∃ j : ℕ, ∀ i, ¬ q ∣ 6*j+D s i) ↔
      ∃ a : Fin Q, ∀ q ∈ P, ∀ i, ¬ q ∣ 6*a.val+D s i := by
  rw [← localCRT]
  constructor
  · exact fun h q hq => h q (qfacts q hq).1
  · intro h q hp
    by_cases le : q ≤ 20
    · rcases smallprime q hp le with rfl|rfl|mem
      · exact ⟨0,fun i => (auto23 s 0 i).1⟩
      · exact ⟨0,fun i => (auto23 s 0 i).2⟩
      · exact h q mem
    · exact large_local s q hp (by omega)

private theorem sieve (s : Fin 20 → Bool) (a : Fin Q) (t : ℕ)
    (large : 1000000 < Q*t+a.val+1)
    (wheel : ∀ q ∈ P, ∀ i, ¬ q ∣ 6*a.val+D s i) :
    let j := Q*t+a.val
    (∀ i, (6*j+D s i).Prime) ↔
      ∀ q : ℕ, q.Prime → 19 < q → q^2 ≤ 6*j+121 → ∀ i, ¬ q ∣ 6*j+D s i := by
  dsimp only
  let j := Q*t+a.val
  have bounds (i : Fin 20) : 5 ≤ D s i ∧ D s i ≤ 121 := by
    have lt := i.isLt
    unfold D
    cases s i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  change (∀ i, (6*j+D s i).Prime) ↔ _
  constructor
  · intro primes q hq _ sq i dvd
    have eq := (Nat.dvd_prime (primes i)).mp dvd
    have lo := (bounds i).1
    change q^2 ≤ 6*j+121 at sq
    change 1000000 < j+1 at large
    rcases eq with one|same
    · exact hq.ne_one one
    · have bound := Nat.mul_le_mul_right q (show 20 ≤ q by omega)
      rw [pow_two] at sq
      omega
  · intro high i
    by_contra h
    let x := 6*j+D s i
    have lo := (bounds i).1
    have hi := (bounds i).2
    have px : x.minFac.Prime := Nat.minFac_prime (by dsimp [x];omega)
    have div := Nat.minFac_dvd x
    have sq : x.minFac^2 ≤ x := Nat.minFac_sq_le_self (by dsimp [x];omega) h
    by_cases small : x.minFac ≤ 19
    · rcases smallprime _ px (by omega) with two|three|mem
      · rw [two] at div
        exact (auto23 s j i).1 div
      · rw [three] at div
        exact (auto23 s j i).2 div
      · have mode : j ≡ a.val [MOD Q] := by dsimp [j,Nat.ModEq]; simp
        have eq := ((mode.of_dvd (qfacts _ mem).2.1).mul_left 6).add_right (D s i)
        exact wheel _ mem i ((eq.dvd_iff (dvd_refl _)).mp div)
    · exact high _ px (by omega) (le_trans sq (by dsimp [x,j];omega)) i div

theorem classification : OMA.R_oeis_a400690_R2_H1_R1.H2 := by
  refine ⟨local_class,?_,sieve⟩
  decide +kernel

/-- A genuine parent witness gives the sifted parameter, with exactly the same start.
In particular the remaining arithmetic hypothesis is equivalent to the parent. -/
theorem recover (parent : OMA.R_oeis_a400690_R2.H1) :
    OMA.R_oeis_a400690_R2_H1_R1.H1 := by
  obtain ⟨b,hb,lo,hi,hits⟩ := parent
  let j := b-1
  let a : Fin Q := ⟨j%Q,Nat.mod_lt _ (by decide)⟩
  let t := j/Q
  have split : Q*t+a.val=j := Nat.div_add_mod _ _
  have back : j+1=b := by dsimp [j];omega
  let s (i : Fin 20) := decide ((6*(b+i.val)+1).Prime)
  have primes (i : Fin 20) : (6*j+D s i).Prime := by
    have lt := i.isLt
    obtain h|h := hits (b+i.val) (by omega) (by omega)
    · by_cases plus : (6*(b+i.val)+1).Prime
      · have e : s i = true := by simp [s,plus]
        unfold D; rw [e]; simp only [if_true]
        convert plus using 1 <;> omega
      · have e : s i = false := by simp [s,plus]
        unfold D; rw [e]; simp only [Bool.false_eq_true,if_false]
        convert h using 1 <;> omega
    · have e : s i = true := by simp [s,h]
      unfold D; rw [e]; simp only [if_true]
      convert h using 1 <;> omega
  have wheel : ∀ q ∈ P, ∀ i, ¬ q ∣ 6*a.val+D s i := by
    intro q mem i dv
    have eq : j ≡ a.val [MOD Q] := by simp [Nat.ModEq,a]
    have eq' := ((eq.of_dvd (qfacts _ mem).2.1).mul_left 6).add_right (D s i)
    have pair := (Nat.dvd_prime (primes i)).mp ((eq'.dvd_iff (dvd_refl _)).mpr dv)
    rcases pair with one|same
    · exact (qfacts _ mem).1.ne_one one
    · have cap := (qfacts _ mem).2.2
      omega
  refine ⟨s,a,t,?_,?_,?_,wheel,?_⟩
  · change 1000000 < Q*t+a.val+1; rwa [split,back]
  · change 2 ≤ (Q*t+a.val+1)%35; rwa [split,back]
  · change (Q*t+a.val+1)%35 ≤ 14; rwa [split,back]
  · apply (sieve s a t (by rwa [split,back]) wheel).mp
    rwa [split]


end TwentyCellWheel

theorem OMA.solution : OMA.R_oeis_a400690_R2_H1_R1.H2 := TwentyCellWheel.classification

