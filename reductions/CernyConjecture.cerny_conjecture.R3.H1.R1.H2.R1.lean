import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H1_R1

-- Credit: @ihor-sokoliuk
/-!
# Pair profiles and finite antichain certificates for small Černý bounds

The pair game and distance cutoff build on the project discussion for this step.
The canonical automaton and Pin compression are from the earlier reductions
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CernyConjecture.cerny_conjecture.R3.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CernyConjecture.cerny_conjecture.R3.H1.R1.lean
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1_H2_R1

open OMA.R_CernyConjecture_cerny_conjecture_R3

/-- Antichain certificates for a finite-horizon game. At each nonterminal set
we request an index, and the opponent chooses any allowed reply for that index.
Each layer needs only the inclusion-maximal winning sets. -/
def H1 : Prop :=
  ∀ (Q I : Type) [DecidableEq Q] [Fintype Q] (move : I → (Q → Q) → Prop) (k : ℕ),
    let step := fun (W : Finset Q → Prop) (S : Finset Q) =>
      S.card ≤ 1 ∨ ∃ i, ∀ f, move i f → W (S.image f)
    step^[k] (fun S => S.card ≤ 1) Finset.univ ↔
      ∃ A : ℕ → Finset (Finset Q), Finset.univ ∈ A k ∧
        (∀ j ≤ k, ∀ S ∈ A j, ∀ T ∈ A j, S ⊆ T → S = T) ∧
        (∀ S ∈ A 0, S.card ≤ 1) ∧
        ∀ j < k, ∀ S ∈ A (j+1), S.card ≤ 1 ∨
          ∃ i, ∀ f, move i f → ∃ T ∈ A j, S.image f ⊆ T

/-- Finite pair game on five or six states. A request may name any pair.
Replies have rank at least four, lower its label and respect all pair labels.
Only profiles containing a triangle of sufficiently high labels need testing. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 5 ∨ n = 6) →
    ∀ label : Finset (Fin n) → Fin (n.choose 2 + 1),
      let d := fun T => (label T).val
      let move := fun (P : {X : Finset (Fin n) // X.card = 2}) (f : Fin n → Fin n) =>
        4 ≤ (Finset.univ.image f).card ∧
        (∀ T : Finset (Fin n), T.card = 2 → d T ≤ d (T.image f) + 1) ∧
        d (P.val.image f) < d P.val
      (∀ T : Finset (Fin n), 0 < d T ↔ T.card = 2) →
      (∀ P, ∃ f, move P f) →
      (∀ T, ∀ k, 0 < k → k ≤ d T → ∃ U, d U = k) →
      (∃ S : Finset (Fin n), S.card = 3 ∧
        ∀ T : Finset (Fin n), T ⊆ S → T.card = 2 →
          ∃ U : Finset (Fin n), U.card = 2 ∧ 2*n+2 < d T + d U) →
      let step := fun (W : Finset (Fin n) → Prop) (S : Finset (Fin n)) =>
        S.card ≤ 1 ∨ ∃ P, ∀ f, move P f → W (S.image f)
      step^[(n-1)^2] (fun S => S.card ≤ 1) Finset.univ

/-- Follow a chosen pair inside a triple until the triple loses a point.
As long as all three survive, the map stays injective on that pair. -/
theorem triple_bound {n : ℕ} (h : Finset (Fin n) → ℕ)
    (down : ∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S)
    (D : ℕ) (bound : ∀ S, S.card ≤ 2 → h S ≤ D)
    (S T : Finset (Fin n)) (hs : S.card = 3) (ht : T.card = 2) (sub : T ⊆ S) :
    h S ≤ h T + D := by
  induction hd : h T using Nat.strong_induction_on generalizing S T with
  | h d ih =>
    obtain ⟨f, hf, lt⟩ := down T (by omega)
    have step := hf S
    by_cases small : (S.image f).card ≤ 2
    · have := bound _ small
      omega
    have h3 : (S.image f).card = 3 := by
      have hi : (S.image f).card ≤ S.card := Finset.card_image_le
      omega
    have inj := Finset.card_image_iff.mp (h3.trans hs.symm)
    have h2 : (T.image f).card = 2 := (Finset.card_image_iff.mpr (inj.mono sub)).trans ht
    have := ih _ (lt.trans_eq hd) _ _ h3 h2 (Finset.image_mono f sub) rfl
    omega

/-- Pin compression at ranks 5,4 or at ranks 6,5,4. A rank skip only
improves the estimate. Enlarge the final image to a triple by monotonicity. -/
theorem reach_triple {n : ℕ} (hn : n = 5 ∨ n = 6)
    (h : Finset (Fin n) → ℕ) (mono : Monotone h)
    (down : ∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) :
    ∃ S : Finset (Fin n), S.card = 3 ∧ h Finset.univ ≤ h S + (if n = 5 then 4 else 11) := by
  classical
  let A := {g : Fin n → Fin n // ∀ T, h T ≤ h (T.image g) + 1}
  let q0 : Fin n := ⟨0, by omega⟩
  let C : DFA A (Fin n) := ⟨fun q a => a.val q, q0, ∅⟩
  have step (q : Fin n) (a : A) : C.step q a = a.val q := rfl
  have cs : C.IsSynchronizing := by
    obtain ⟨v, hv⟩ := canonical_word h C step down Finset.univ
    exact ⟨v, sync_of_one C hv⟩
  let R := fun w : List A => Finset.univ.image (fun q => C.evalFrom q w)
  have compress (u : List A) (hu : 2 ≤ (R u).card) :
      ∃ w : List A, (R w).card < (R u).card ∧
        w.length ≤ 2 * u.length + (n - (R u).card) + 1 := by
    simpa only [R, Fintype.card_fin] using pin_image_compression C cs u hu
  have hnil : (R []).card = n := by simp [R]
  obtain ⟨u, hu, lu⟩ := compress [] (by omega)
  simp only [List.length_nil] at lu
  have h4 : ∃ w, (R w).card ≤ 4 ∧ w.length ≤ (if n = 5 then 1 else 4) := by
    by_cases hs : (R u).card ≤ 4
    · exact ⟨u, hs, by split <;> omega⟩
    obtain ⟨v, hv, lv⟩ := compress u (by omega)
    exact ⟨v, by omega, by split <;> omega⟩
  obtain ⟨v, hv, lv⟩ := h4
  have h3 : ∃ w, (R w).card ≤ 3 ∧ w.length ≤ (if n = 5 then 4 else 11) := by
    by_cases hs : (R v).card ≤ 3
    · exact ⟨v, hs, by split at lv <;> split <;> omega⟩
    obtain ⟨w, hw, lw⟩ := compress v (by omega)
    exact ⟨w, by omega, by split at lv <;> split <;> omega⟩
  obtain ⟨w, hw, lw⟩ := h3
  obtain ⟨S, sub, _, card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (R w)) hw (by simp; omega)
  exact ⟨S, card, (canonical_bound h C step Finset.univ w).trans
    (Nat.add_le_add (mono sub) lw)⟩

/-- In a consistent profile there are no gaps in the positive levels.
A reply at a pair of level r must land at level r-1. -/
theorem all_levels {n : ℕ} (d : Finset (Fin n) → ℕ)
    (positive : ∀ T, 0 < d T ↔ T.card = 2)
    (lower : ∀ T, T.card = 2 → ∃ f : Fin n → Fin n, d T = d (T.image f) + 1)
    (T : Finset (Fin n)) (k : ℕ) (hk : 0 < k) (hle : k ≤ d T) :
    ∃ U, d U = k := by
  induction hd : d T using Nat.strong_induction_on generalizing T with
  | h m ih =>
    by_cases eq : d T = k
    · exact ⟨T, eq⟩
    obtain ⟨f, hf⟩ := lower T ((positive T).mp (by omega))
    exact ih (d (T.image f)) (by omega) (T.image f) (by omega) rfl

/-- Soundness for arbitrary certificates: every certified set at level j
has height at most j. A genuine reply is only needed for the requested index. -/
theorem certificate_bound {Q I : Type} [DecidableEq Q]
    (h : Finset Q → ℕ) (zero : ∀ S, h S = 0 ↔ S.card ≤ 1) (mono : Monotone h)
    (move : I → (Q → Q) → Prop)
    (realize : ∀ i, ∃ f, move i f ∧ ∀ T, h T ≤ h (T.image f) + 1)
    (A : ℕ → Finset (Finset Q)) (k : ℕ)
    (base : ∀ S ∈ A 0, S.card ≤ 1)
    (next : ∀ j < k, ∀ S ∈ A (j+1), S.card ≤ 1 ∨
      ∃ i, ∀ f, move i f → ∃ T ∈ A j, S.image f ⊆ T)
    (j : ℕ) (hj : j ≤ k) (S : Finset Q) (hs : S ∈ A j) : h S ≤ j := by
  induction j generalizing S with
  | zero => exact ((zero S).mpr (base S hs)).le
  | succ j ih =>
    rcases next j hj S hs with small | ⟨i, hi⟩
    · exact ((zero S).mpr small).le.trans (Nat.zero_le _)
    obtain ⟨f, hf, admissible⟩ := realize i
    obtain ⟨T, ht, sub⟩ := hi f hf
    exact (admissible S).trans
      (Nat.add_le_add_right ((mono sub).trans (ih (by omega) T ht)) 1)

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1.H2 := by
  intro compress game n hn h zero mono _ down pairBound rank _
  by_contra! bad
  let d := fun P : Finset (Fin n) => if P.card = 2 then h P else 0
  have deq (P : Finset (Fin n)) (hp : P.card ≤ 2) : d P = h P := by
    by_cases eq : P.card = 2
    · simp [d, eq]
    simp [d, eq, (zero P).mpr (by omega)]
  have positive (P : Finset (Fin n)) : 0 < d P ↔ P.card = 2 := by
    by_cases eq : P.card = 2
    · rw [deq P eq.le]
      have := zero P
      omega
    simp [d, eq]
  have bounded (P : Finset (Fin n)) : d P ≤ n.choose 2 := by
    by_cases eq : P.card = 2
    · exact (deq P eq.le).le.trans (pairBound P eq.le)
    simp [d, eq]
  let label := fun P => (⟨d P, Nat.lt_succ_of_le (bounded P)⟩ : Fin (n.choose 2 + 1))
  let I := {X : Finset (Fin n) // X.card = 2}
  let move := fun (P : I) (f : Fin n → Fin n) =>
    4 ≤ (Finset.univ.image f).card ∧
    (∀ T : Finset (Fin n), T.card = 2 → d T ≤ d (T.image f) + 1) ∧
    d (P.val.image f) < d P.val
  have realize (P : I) : ∃ f, move P f ∧ ∀ T, h T ≤ h (T.image f) + 1 := by
    obtain ⟨f, hf, lt⟩ := down P.val (by rw [P.property]; omega)
    refine ⟨f, ⟨rank f hf, ?_, ?_⟩, hf⟩
    · intro T ht
      rw [deq T ht.le, deq _ (Finset.card_image_le.trans ht.le)]
      exact hf T
    · rw [deq _ (Finset.card_image_le.trans P.property.le), deq _ P.property.le]
      exact lt
  have lower (T : Finset (Fin n)) (ht : T.card = 2) :
      ∃ f : Fin n → Fin n, d T = d (T.image f) + 1 := by
    obtain ⟨f, ⟨_, hf, lt⟩, _⟩ := realize ⟨T, ht⟩
    change d (T.image f) < d T at lt
    exact ⟨f, le_antisymm (hf T ht) lt⟩
  obtain ⟨S, hs, pin⟩ := reach_triple hn h mono down
  have high (T : Finset (Fin n)) (sub : T ⊆ S) (ht : T.card = 2) :
      ∃ U : Finset (Fin n), U.card = 2 ∧ 2*n+2 < d T + d U := by
    by_contra! hu
    rw [deq T ht.le] at hu
    have self := hu T ht
    rw [deq T ht.le] at self
    have bnd (U : Finset (Fin n)) (hu2 : U.card ≤ 2) : h U ≤ 2*n+2 - h T := by
      by_cases eq : U.card = 2
      · have := hu U eq
        rw [deq U hu2] at this
        omega
      rw [(zero U).mpr (by omega)]
      exact Nat.zero_le _
    have ht3 := triple_bound h down _ bnd S T hs ht sub
    rcases hn with rfl | rfl <;> norm_num at pin bad ht3 self <;> omega
  have win := game n hn label positive (fun P => (realize P).imp fun _ hx => hx.1)
    (all_levels d positive lower) ⟨S, hs, high⟩
  obtain ⟨A, top, _, base, next⟩ := (compress (Fin n) I move ((n-1)^2)).mp win
  exact bad.not_ge (certificate_bound h zero mono move realize A _ base next _ le_rfl _ top)

end OMA.R_CernyConjecture_cerny_conjecture_R3_H1_R1_H2_R1
