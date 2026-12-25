import OMAReductions.R_oeis_a306698_R1_H2_R1_H2_R1

/-! Finite early-successor barriers and quantitative three-step excursions. -/
namespace OMA.R_oeis_a306698_R1_H2_R1_H2_R1

section
open OMA.S_oeis_a306698

theorem step_eq (n : ℕ) : sequence (n+1) = if 2*(n+1)<sequence n ∧
    sequence n-2*(n+1) ∉ (state n).2 then sequence n-2*(n+1) else sequence n+(n+1) := rfl

/-- The history membership and residue arguments follow the prior
RecamanCoverage notes and the merged R1.H1 residue invariant. -/
theorem history (v n : ℕ) : v ∈ (state n).2 ↔ ∃ i ≤ n, sequence i = v := by
  induction n with
  | zero =>
    have hz : sequence 0=0 := rfl
    simp [state,hz,eq_comm]
  | succ n ih =>
    change v ∈ insert (sequence (n+1)) (state n).2 ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨i, hi, e⟩)
      · exact ⟨n+1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, e⟩
    · rintro ⟨i, hi, e⟩
      by_cases h : i = n+1
      · subst i; exact Or.inl e.symm
      · exact Or.inr ⟨i, by omega, e⟩

theorem residue (n : ℕ) : sequence n % 3 = if n % 3 = 1 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step_eq]
    split_ifs at * <;> omega

/-- At a sufficiently low value the first two additions are compulsory. -/
theorem first_two {n : ℕ} (h : sequence n ≤ n+3) (hn : 1 ≤ n) :
    sequence (n+1) = sequence n+(n+1) ∧
    sequence (n+2) = sequence n+2*n+3 := by
  have h1 : sequence (n+1)=sequence n+(n+1) := by
    rw [step_eq,if_neg (by omega)]
  refine ⟨h1,?_⟩
  rw [show n+2=(n+1)+1 by omega,step_eq,h1,if_neg (by omega)]
  omega

/-- Whether or not the predecessor is fresh, the next same-phase
sample is exactly one of a descent by three and a jump by 3n+6. -/
theorem three_step {n : ℕ} (h : sequence n ≤ n+3) (hn : 1 ≤ n) :
    sequence (n+3) = if 3<sequence n ∧ sequence n-3 ∉ (state n).2
      then sequence n-3 else sequence n+3*n+6 := by
  obtain ⟨h1,h2⟩ := first_two h hn
  have hs : sequence (n+2)-2*((n+2)+1)=sequence n-3 := by omega
  have h3 : 2*((n+2)+1)<sequence (n+2) ↔ 3<sequence n := by omega
  have hmem : sequence n-3 ∉ (state (n+2)).2 ↔ sequence n-3 ∉ (state n).2 := by
    change _ ∉ insert (sequence (n+2)) (insert (sequence (n+1)) (state n).2) ↔ _
    have ne1 : sequence n-3 ≠ sequence (n+1) := by omega
    have ne2 : sequence n-3 ≠ sequence (n+2) := by omega
    simp only [Finset.mem_insert,ne1,ne2,false_or]
  rw [show n+3=(n+2)+1 by omega,step_eq,hs]
  simp only [h3,hmem]
  split_ifs <;> omega

/-- At any starting time n≥B, along its same-phase samples, a value >B
must occur in at most B/3+1 moves. No global escape theorem is used. -/
theorem bounded_wait {n B : ℕ} (hn : 1 ≤ n) (hB : B ≤ n) :
    ∃ j ≤ B/3+1, B < sequence (n+3*j) := by
  have aux (r : ℕ) : ∀ t : ℕ, 1 ≤ t → B ≤ t → sequence t ≤ 3*r+2 →
      ∃ j ≤ r+1, B < sequence (t+3*j) := by
    induction r with
    | zero =>
      intro t ht hBt hv
      by_cases hbig : B < sequence t
      · exact ⟨0,by omega,by simpa using hbig⟩
      · have hnext := three_step (n:=t) (by omega) ht
        rw [if_neg (by omega)] at hnext
        exact ⟨1,by omega,by simpa using (show B < sequence (t+3) by omega)⟩
    | succ r ih =>
      intro t ht hBt hv
      by_cases hbig : B < sequence t
      · exact ⟨0,by omega,by simpa using hbig⟩
      · have hnext := three_step (n:=t) (by omega) ht
        split_ifs at hnext with hd
        · obtain ⟨j,hj,hjbig⟩ := ih (t+3) (by omega) (by omega) (by omega)
          exact ⟨j+1,by omega,by simpa only [show t+3*(j+1)=t+3+3*j by omega] using hjbig⟩
        · exact ⟨1,by omega,by simpa using (show B < sequence (t+3) by omega)⟩
  by_cases hbig : B < sequence n
  · exact ⟨0,by omega,by simpa using hbig⟩
  · exact aux (B/3) n hn hB (by omega)

theorem cofinal (B : ℕ) : ∃ k : ℕ, B<k ∧ 3*k+1 ∈ Set.range sequence := by
  obtain ⟨j,_,hj⟩ := bounded_wait (n:=3*B+1) (B:=3*B+1) (by omega) le_rfl
  let t := 3*B+1+3*j
  change 3*B+1 < sequence t at hj
  have ht : t%3=1 := by dsimp [t]; omega
  have hr := residue t
  rw [if_pos ht] at hr
  refine ⟨sequence t/3,by omega,t,by omega⟩
end

section
open OMA.S_oeis_a306698

/-- A missing class-one predecessor forces every occurrence of its
successor at least three steps before the predecessor's own index. -/
theorem all_early {k i : ℕ} (missing : 3*k+1 ∉ Set.range sequence)
    (hit : sequence i=(3*k+1)+3) : i+3 ≤ 3*k+1 := by
  let x := 3*k+1
  change x ∉ Set.range sequence at missing
  change sequence i=x+3 at hit
  have hn : 1 ≤ i := by
    cases i with
    | zero => have : sequence 0=0 := rfl; omega
    | succ i => omega
  have hr := residue i
  have hx : x%3=1 := by dsimp [x]; omega
  have hi : i%3=1 := by split_ifs at hr <;> omega
  by_contra! hbad
  have hlow : sequence i ≤ i+3 := by omega
  have hnext := three_step hlow hn
  have fresh : x ∉ (state i).2 := by
    intro hh
    obtain ⟨j,_,he⟩ := (history _ _).mp hh
    exact missing ⟨j,he⟩
  rw [hit,show x+3-3=x by omega,if_pos ⟨by dsimp [x];omega,fresh⟩] at hnext
  exact missing ⟨i+3,hnext⟩

theorem early {k : ℕ} (missing : 3*k+1 ∉ Set.range sequence)
    (succHit : 3*k+1+3 ∈ Set.range sequence) :
    (∃ i : ℕ, i+3 ≤ 3*k+1 ∧ sequence i=3*k+1+3) ∧
     3*k+1 ∉ (state (3*k+1)).2 ∧ sequence (3*k+1)≠3*k+1+3 := by
  obtain ⟨i,hi⟩ := succHit
  refine ⟨⟨i,all_early missing hi,hi⟩,?_,?_⟩
  · intro hh
    obtain ⟨j,_,hj⟩ := (history _ _).mp hh
    exact missing ⟨j,hj⟩
  · intro he
    have := all_early missing he
    omega

/-- A new late hit can only be a subtraction. For a class-one target its
launch index must be divisible by three, including the endpoint n=x. -/
theorem late_iff (k : ℕ) (guard : 3*k+1 ∉ (state (3*k+1)).2) :
    3*k+1 ∈ Set.range sequence ↔
      ∃ n : ℕ, 3*k+1 ≤ n ∧ n%3=0 ∧ sequence n=2*(n+1)+(3*k+1) := by
  let x := 3*k+1
  change x ∉ (state x).2 at guard
  change x ∈ Set.range sequence ↔ ∃ n : ℕ, x ≤ n ∧ n%3=0 ∧ sequence n=2*(n+1)+x
  constructor
  · rintro ⟨i,hi⟩
    have greater : x < i := by
      by_contra! hs
      exact guard ((history _ _).mpr ⟨i,hs,hi⟩)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    rw [step_eq] at hi
    split_ifs at hi with h
    · have hh : sequence n=2*(n+1)+x := by omega
      have hr := residue n
      have hx : x%3=1 := by dsimp [x]; omega
      refine ⟨n,by omega,?_,hh⟩
      split_ifs at hr <;> omega
    · omega
  · rintro ⟨n,_,_,he⟩
    by_cases h : x ∈ (state n).2
    · obtain ⟨i,_,hi⟩ := (history _ _).mp h
      exact ⟨i,hi⟩
    · refine ⟨n+1,?_⟩
      rw [step_eq,show sequence n-2*(n+1)=x by omega,
        if_pos ⟨by dsimp [x] at he;omega,h⟩]

theorem bridge : H2 := ⟨cofinal,fun _ hm hs => ⟨(early hm hs).1,(early hm hs).2.1⟩,late_iff⟩

/-- The residual asks for eventual repairs only for finite-prefix
candidates; full coverage implies every such repair at its required phase. -/
theorem residual_iff : H1 ↔ OMA.R_oeis_a306698_R1_H2_R1.H2 := by
  refine ⟨fun h => main h bridge,?_⟩
  intro full k
  dsimp only
  intro _ absent
  exact (late_iff k absent).mp (full k)
end

section
open OMA.S_oeis_a306698

theorem positive_after_zero (i : ℕ) : 0<sequence (i+1) := by
  rw [step_eq]
  split_ifs <;> omega

/-- An already seen positive value larger than one cannot reappear at
or after its own index. The equality endpoint uses positivity of the
previous term and the strict freshness of a subtraction. -/
theorem all_repeats_before {b i j : ℕ} (hb : 1<b) (hij : i<j)
    (hi : sequence i=b) (hj : sequence j=b) : j<b := by
  cases j with
  | zero => omega
  | succ n =>
    rw [step_eq] at hj
    split_ifs at hj with h
    · apply False.elim
      apply h.2
      rw [hj]
      exact (history _ _).mpr ⟨i,by omega,hi⟩
    · cases n with
      | zero => omega
      | succ n => have hp := positive_after_zero n; omega

/-- Once x+3 is seen before x, the sole possible return at or after x
is exactly x itself. Thus one lookup replaces the infinite tail guard. -/
theorem no_late_return_iff (k : ℕ) {i : ℕ} (hi : i<3*k+1) (hv : sequence i=3*k+1+3) :
    (∀ j ≥ 3*k+1, sequence j≠3*k+1+3) ↔ sequence (3*k+1)≠3*k+1+3 := by
  refine ⟨fun h => h _ le_rfl,?_⟩
  intro now j hj he
  have bound := all_repeats_before (by omega : 1<3*k+1+3) (by omega : i<j) hv he
  have hr := residue j
  have hj' : j%3=1 := by split_ifs at hr <;> omega
  have eq : j=3*k+1 := by omega
  exact now (eq ▸ he)

theorem unique_three {j : ℕ} (h : sequence j=3) : j=2 := by
  have first : sequence 2=3 := rfl
  by_cases hj : j ≤ 2
  · interval_cases j <;> first | rfl | contradiction
  · have := all_repeats_before (by decide : 1<3) (by omega : 2<j) first h
    omega

/-- For a class-one x an early x+3 cannot occur at x itself: a repeated
value has to come from an addition, hence from 3, whose unique index is 2. -/
theorem no_return_at_target (k : ℕ) {i : ℕ} (hi : i<3*k+1) (hv : sequence i=3*k+1+3) :
    sequence (3*k+1) ≠ 3*k+1+3 := by
  intro he
  rw [step_eq] at he
  split_ifs at he with h
  · apply h.2
    rw [he]
    exact (history _ _).mpr ⟨i,by omega,hv⟩
  · have := unique_three (j:=3*k) (by omega)
    omega

/-- The finite witness alone certifies an infinite absence of successor
returns. The outstanding guard on x therefore needs only finite history. -/
theorem no_late_return (k : ℕ) {i : ℕ} (hi : i<3*k+1) (hv : sequence i=3*k+1+3) :
    ∀ j ≥ 3*k+1, sequence j ≠ 3*k+1+3 :=
  (no_late_return_iff k hi hv).mpr (no_return_at_target k hi hv)
end

end OMA.R_oeis_a306698_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a306698_R1_H2_R1_H2_R1.H2 := OMA.R_oeis_a306698_R1_H2_R1_H2_R1.bridge
