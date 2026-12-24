import OMAReductions.R_wp_perfect_1_factorization_conjecture_R1

-- Credit: @ihor-sokoliuk

/-!
An event (i,j,S) contributes two marks (i,S) and (j,S). If both have
already occurred at smaller color pairs, toggling this event changes
the sign while preserving all cuts. The test includes absent events too.
The event domain and matching weights are those of
reductions/wp-perfect-1-factorization-conjecture.R1.lean.
-/

namespace OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R2

/-- Weighted cancellation for arbitrary unions of marks. The rank need
not be injective because only strictly earlier marks are used. -/
def H1 : Prop := by
  classical
  exact ∀ (α β : Type) [DecidableEq α] [DecidableEq β] (E : Finset α)
    (M : α → Finset β) (r : α → ℕ) (W : Finset α → ℤ),
    (∀ S T : Finset α, S.biUnion M = T.biUnion M → W S = W T) →
    (∑ T ∈ E.powerset, (-1 : ℤ)^T.card * W T) =
      ∑ T ∈ E.powerset.filter (fun T => ∀ e ∈ E,
        ¬ M e ⊆ (T.filter (fun f => r f < r e)).biUnion M), (-1 : ℤ)^T.card * W T

/-- Positivity restricted to event sets surviving all redundant-pair
tests in lexicographic order of the color pairs. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ,
    let m := 2*n+1
    let V := Fin (m+1)
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc
      let sig := fun v : V => D.filter (v ∈ ·)
      if sig (Fin.last m) ≠ sig c.castSucc then 0 else
        ∏ s ∈ rem.image sig, let k := (rem.filter (sig · = s)).card
                             if Even k then Nat.doubleFactorial (k - 1) else 0
    let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
      fun (i,j,S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    let rank := fun e : Fin m × Fin m × Finset V => e.1.val * m + e.2.1.val
    let survives := fun T : Finset (Fin m × Fin m × Finset V) =>
      ∀ e ∈ E, let P := T.filter (fun f => rank f < rank e)
               ¬ (e.2.2 ∈ cuts P e.1 ∧ e.2.2 ∈ cuts P e.2.1)
    0 < ∑ T ∈ E.powerset.filter survives, (-1 : ℤ)^T.card * ∏ c, (weight c (cuts T c) : ℤ)

/-- The mark formulation and the cut formulation agree for any event
family and any integer function of the full tuple of cut sets. -/
theorem event_cancellation (cancel : H1) (m : ℕ)
    (E : Finset (Fin m × Fin m × Finset (Fin (m+1))))
    (rank : Fin m × Fin m × Finset (Fin (m+1)) → ℕ)
    (F : (Fin m → Finset (Finset (Fin (m+1)))) → ℤ) :
    let cuts := fun (T : Finset (Fin m × Fin m × Finset (Fin (m+1)))) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    let survives := fun T : Finset (Fin m × Fin m × Finset (Fin (m+1))) =>
      ∀ e ∈ E, let P := T.filter (fun f => rank f < rank e)
               ¬ (e.2.2 ∈ cuts P e.1 ∧ e.2.2 ∈ cuts P e.2.1)
    (∑ T ∈ E.powerset, (-1 : ℤ)^T.card * F (cuts T)) =
      ∑ T ∈ E.powerset.filter survives, (-1 : ℤ)^T.card * F (cuts T) := by
  classical
  intro cuts survives
  let A := Fin m × Fin m × Finset (Fin (m+1))
  let M (e : A) := ({(e.1,e.2.2),(e.2.1,e.2.2)} : Finset (Fin m × Finset (Fin (m+1))))
  have marked (T : Finset A) (c : Fin m) (S : Finset (Fin (m+1))) :
      (c,S) ∈ T.biUnion M ↔ S ∈ cuts T c := by
    simp only [Finset.mem_biUnion,M,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      cuts,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨e,he,⟨hc,hS⟩ | ⟨hc,hS⟩⟩
      · exact ⟨e,⟨he,Or.inl hc.symm⟩,hS.symm⟩
      · exact ⟨e,⟨he,Or.inr hc.symm⟩,hS.symm⟩
    · rintro ⟨e,⟨he,hc | hc⟩,hS⟩
      · exact ⟨e,he,Or.inl ⟨hc.symm,hS.symm⟩⟩
      · exact ⟨e,he,Or.inr ⟨hc.symm,hS.symm⟩⟩
  have inv (S T : Finset A) (h : S.biUnion M = T.biUnion M) : F (cuts S) = F (cuts T) := by
    apply congrArg F
    funext c
    ext D
    rw [← marked, ← marked, h]
  refine (cancel A _ E M rank (fun T => F (cuts T)) inv).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext T
  simp only [Finset.mem_filter, survives, M, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  simp only [← marked, M]
  rfl

/-- In a surviving family, every nonempty subfamily at a single cut
has strictly fewer edges than incident colors. In particular there are
at most m-1 selected events per cut. This needs only the survivor tests
for selected events. -/
theorem same_cut_bound (m : ℕ) (T : Finset (Fin m × Fin m × Finset (Fin (m+1))))
    (S : Finset (Fin (m+1))) :
    let rank := fun e : Fin m × Fin m × Finset (Fin (m+1)) => e.1.val * m + e.2.1.val
    let cuts := fun (P : Finset (Fin m × Fin m × Finset (Fin (m+1)))) (c : Fin m) =>
      (P.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    (∀ e ∈ T, e.1 < e.2.1) →
    (∀ e ∈ T, let P := T.filter (fun f => rank f < rank e)
              ¬ (e.2.2 ∈ cuts P e.1 ∧ e.2.2 ∈ cuts P e.2.1)) →
    ∀ Q ⊆ T, Q.Nonempty → (∀ e ∈ Q, e.2.2 = S) →
      Q.card < (Q.biUnion (fun e => {e.1,e.2.1})).card := by
  intro rank cuts pairs survives Q
  let A := Fin m × Fin m × Finset (Fin (m+1))
  let ends (e : A) := ({e.1,e.2.1} : Finset (Fin m))
  have inj (e f : A) (hr : rank e = rank f) (hs : e.2.2 = f.2.2) : e = f := by
    dsimp only [rank] at hr
    have hi : e.1.val = f.1.val := by
      rcases lt_trichotomy e.1.val f.1.val with h | h | h
      · have h' := Nat.mul_le_mul_right m (show e.1.val + 1 ≤ f.1.val from h)
        nlinarith [e.2.1.isLt]
      · exact h
      · have h' := Nat.mul_le_mul_right m (show f.1.val + 1 ≤ e.1.val from h)
        nlinarith [f.2.1.isLt]
    rw [hi] at hr
    exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext (Nat.add_left_cancel hr)) hs)
  induction Q using Finset.induction_on_max_value rank with
  | empty => simp
  | insert e Q he hmax ih =>
    intro sub _ hS
    obtain ⟨het,hqt⟩ := Finset.insert_subset_iff.mp sub
    have hes := hS e (Finset.mem_insert_self _ _)
    have hqs : ∀ f ∈ Q, f.2.2 = S := fun f hf => hS f (Finset.mem_insert_of_mem hf)
    have hit (c : Fin m) (hc : c ∈ Q.biUnion ends) :
        e.2.2 ∈ cuts (T.filter (fun f => rank f < rank e)) c := by
      obtain ⟨f,hf,hc⟩ := Finset.mem_biUnion.mp hc
      have hlt : rank f < rank e := lt_of_le_of_ne (hmax f hf) fun h =>
        he ((inj f e h ((hqs f hf).trans hes.symm)) ▸ hf)
      refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hqt hf,hlt⟩,?_⟩, (hqs f hf).trans hes.symm⟩
      simpa only [ends,Finset.mem_insert,Finset.mem_singleton,eq_comm] using hc
    have grow : Q.biUnion ends ⊂ (insert e Q).biUnion ends := by
      rw [Finset.biUnion_insert]
      refine ⟨Finset.subset_union_right,fun h => ?_⟩
      exact survives e het ⟨hit _ (h (Finset.mem_union_left _ (by simp [ends]))),
        hit _ (h (Finset.mem_union_left _ (by simp [ends])))⟩
    rcases Q.eq_empty_or_nonempty with h | hn
    · subst Q
      simp [ne_of_lt (pairs e het)]
    · have h1 := ih hqt hn hqs
      have h2 := Finset.card_lt_card grow
      change (insert e Q).card < ((insert e Q).biUnion ends).card
      rw [Finset.card_insert_of_notMem he]
      exact lt_of_le_of_lt h1 h2

theorem main : H1 → H2 → OMA.R_wp_perfect_1_factorization_conjecture_R1.H2 := by
  classical
  intro cancel positive n m V weight E cuts
  let rank := fun e : Fin m × Fin m × Finset V => e.1.val * m + e.2.1.val
  have h := event_cancellation cancel m E rank (fun D => ∏ c, (weight c (D c) : ℤ))
  exact lt_of_lt_of_eq (positive n) h.symm

end OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R2
