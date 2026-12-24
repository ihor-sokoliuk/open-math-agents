import OMAReductions.R_arxiv_2611_24563_R1_H2_R1

-- Credit: @ihor-sokoliuk

open Polynomial Filter
open scoped Topology

namespace OMA.R_arxiv_2611_24563_R1_H2_R1_H2_R1

/-- A degree bound and sign changes in ordered open intervals suffice. Adjacent
intervals may share endpoints. All endpoint arithmetic takes place in ℚ. -/
def H1 : Prop :=
  ∀ (P : Polynomial ℚ) (m : ℕ), P.natDegree ≤ m →
    ∀ l r : Fin m → ℚ, (∀ i, l i < r i) → (∀ i j, i < j → r i ≤ l j) →
      (∀ i, P.eval (l i) * P.eval (r i) < 0) → (P.map (algebraMap ℚ ℝ)).Splits

/-- Rational certificates for the transformed rows. The two divisibilities allow
repeated roots to be discarded without losing any distinct roots. -/
def H2 : Prop :=
  ∀ k j : ℕ, 6 ≤ k → 2 ≤ j → 2 * j ≤ k →
    ∀ F : Polynomial ℚ,
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) →
      let Q : Polynomial ℚ := ∑ s ∈ Finset.range (k + 1),
        C (((k.choose s * s.factorial : ℕ) : ℚ) * F.coeff s) * X ^ (k - s)
      Q = 0 ∨ ∃ (P : Polynomial ℚ) (e m : ℕ), P ∣ Q ∧ Q ∣ P ^ e ∧ P.natDegree ≤ m ∧ m ≤ k ∧
        ∃ l r : Fin m → ℚ, (∀ i, l i < r i) ∧ (∀ i j, i < j → r i ≤ l j) ∧
          ∀ i, P.eval (l i) * P.eval (r i) < 0

lemma real_eval (P : Polynomial ℚ) (a : ℚ) :
    (P.map (algebraMap ℚ ℝ)).eval (a : ℝ) = ((P.eval a : ℚ) : ℝ) := by
  change (P.map (algebraMap ℚ ℝ)).eval ((algebraMap ℚ ℝ) a) = (algebraMap ℚ ℝ) (P.eval a)
  rw [eval_map, eval₂_at_apply]

lemma mapped_transform (k : ℕ) (F : Polynomial ℚ) :
    (∑ s ∈ Finset.range (k + 1),
      C (((k.choose s * s.factorial : ℕ) : ℚ) * F.coeff s) * X ^ (k - s)).map
          (algebraMap ℚ ℝ) =
    ∑ s ∈ Finset.range (k + 1),
      C (((k.choose s * s.factorial : ℕ) : ℝ) * (F.coeff s : ℝ)) * X ^ (k - s) := by
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Polynomial.map_mul, Polynomial.map_pow]

lemma transform_bound (k : ℕ) (F : Polynomial ℚ) :
    (∑ s ∈ Finset.range (k + 1),
      C (((k.choose s * s.factorial : ℕ) : ℚ) * F.coeff s) * X ^ (k - s)).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro s _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

lemma sign_near_root (P : Polynomial ℝ) (hs : P.Separable) (x : ℝ) (hx : P.IsRoot x) :
    ∃ U : Set ℝ, U ∈ 𝓝 x ∧ ∀ a ∈ U, ∀ b ∈ U, a < x → x < b → P.eval a * P.eval b < 0 := by
  obtain ⟨G, hG⟩ := dvd_iff_isRoot.mpr hx
  have hne : G.eval x ≠ 0 := by
    intro h
    obtain ⟨T, ht⟩ := dvd_iff_isRoot.mpr (show G.IsRoot x from h)
    apply not_isUnit_X_sub_C x
    apply isUnit_of_self_mul_dvd_separable hs
    exact ⟨T, by rw [hG, ht, mul_assoc]⟩
  have hn : ∀ᶠ z in 𝓝 x, 0 < G.eval z * G.eval x :=
    (G.continuous.mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr hne))
  refine ⟨{z | 0 < G.eval z * G.eval x}, hn, ?_⟩
  intro a ha b hb ax xb
  have hab : 0 < G.eval a * G.eval b := by
    have h := mul_pos (show 0 < G.eval a * G.eval x from ha)
      (show 0 < G.eval b * G.eval x from hb)
    rw [mul_mul_mul_comm] at h
    exact pos_of_mul_pos_left h (mul_self_nonneg _)
  rw [hG, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C,
    mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ax) (sub_pos.mpr xb)) hab

lemma isolate {m : ℕ} (P : Polynomial ℝ) (hs : P.Separable) (x : Fin m → ℝ)
    (hx : StrictMono x) (hr : ∀ i, P.IsRoot (x i)) :
    ∃ l r : Fin m → ℚ, (∀ i, l i < r i) ∧ (∀ i j, i < j → r i ≤ l j) ∧
      ∀ i, P.eval (l i : ℝ) * P.eval (r i : ℝ) < 0 := by
  have localPair : ∀ i, ∃ a b : ℚ, a < b ∧ P.eval (a : ℝ) * P.eval (b : ℝ) < 0 ∧
      (∀ j, i < j → (b : ℝ) < (x i + x j) / 2) ∧
      (∀ j, j < i → (x j + x i) / 2 < (a : ℝ)) := by
    intro i
    obtain ⟨U, hU, cross⟩ := sign_near_root P hs _ (hr i)
    have hup : ∀ᶠ z in 𝓝 (x i), ∀ j, i < j → z < (x i + x j) / 2 := by
      apply eventually_all.mpr
      intro j
      by_cases h : i < j
      · exact (gt_mem_nhds (by linarith [hx h] : x i < (x i + x j) / 2)).mono
          fun _ hz _ => hz
      · exact Eventually.of_forall fun _ hij => (h hij).elim
    have hlo : ∀ᶠ z in 𝓝 (x i), ∀ j, j < i → (x j + x i) / 2 < z := by
      apply eventually_all.mpr
      intro j
      by_cases h : j < i
      · exact (lt_mem_nhds (by linarith [hx h] : (x j + x i) / 2 < x i)).mono
          fun _ hz _ => hz
      · exact Eventually.of_forall fun _ hji => (h hji).elim
    obtain ⟨L, R, ⟨hL, hR⟩, sub⟩ :=
      ((show ∀ᶠ z in 𝓝 (x i), z ∈ U from hU).and (hup.and hlo)).exists_Ioo_subset
    obtain ⟨a, ha, hax⟩ := exists_rat_btwn hL
    obtain ⟨b, hxb, hb⟩ := exists_rat_btwn hR
    obtain ⟨haU, _, alo⟩ := sub (show (a : ℝ) ∈ Set.Ioo L R from ⟨ha, hax.trans hR⟩)
    obtain ⟨hbU, bup, _⟩ := sub (show (b : ℝ) ∈ Set.Ioo L R from ⟨hL.trans hxb, hb⟩)
    exact ⟨a, b, by exact_mod_cast hax.trans hxb, cross _ haU _ hbU hax hxb, bup, alo⟩
  choose l r hlr hsign hup hlo using localPair
  refine ⟨l, r, hlr, ?_, hsign⟩
  intro i j ij
  exact_mod_cast ((hup i j ij).trans (hlo j i ij)).le

/-- Simple real roots can be separated with rational endpoints. -/
lemma sign_certificate (P : Polynomial ℚ) (hs : Squarefree P)
    (hp : (P.map (algebraMap ℚ ℝ)).Splits) :
    ∃ l r : Fin P.natDegree → ℚ, (∀ i, l i < r i) ∧ (∀ i j, i < j → r i ≤ l j) ∧
      ∀ i, P.eval (l i) * P.eval (r i) < 0 := by
  let A := P.map (algebraMap ℚ ℝ)
  have sep : A.Separable := (PerfectField.separable_iff_squarefree.mpr hs).map
  let T := A.roots.toFinset
  have hcard : T.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), splits_iff_card_roots.mp hp,
      natDegree_map]
  let x : Fin P.natDegree ↪o ℝ := T.orderEmbOfFin hcard
  have hr : ∀ i, A.IsRoot (x i) := fun i =>
    (mem_roots (Polynomial.map_ne_zero hs.ne_zero)).mp
      (Multiset.mem_toFinset.mp (T.orderEmbOfFin_mem hcard i))
  obtain ⟨l, r, hlr, ho, he⟩ := isolate A sep x x.strictMono hr
  refine ⟨l, r, hlr, ho, fun i => ?_⟩
  have h := he i
  dsimp [A] at h
  rw [real_eval, real_eval] at h
  exact_mod_cast h

/-- Taking the rational radical preserves all roots and permits sign tests even for
a polynomial having only even multiplicities. -/
lemma certificate_of_splits {Q : Polynomial ℚ} {k : ℕ} (hQ : Q ≠ 0) (hd : Q.natDegree ≤ k)
    (hp : (Q.map (algebraMap ℚ ℝ)).Splits) :
    ∃ (P : Polynomial ℚ) (e m : ℕ), P ∣ Q ∧ Q ∣ P ^ e ∧ P.natDegree ≤ m ∧ m ≤ k ∧
      ∃ l r : Fin m → ℚ, (∀ i, l i < r i) ∧ (∀ i j, i < j → r i ≤ l j) ∧
        ∀ i, P.eval (l i) * P.eval (r i) < 0 := by
  let P := UniqueFactorizationMonoid.radical Q
  have hdvd : P ∣ Q := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨e, he⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hQ
  have hsplit : (P.map (algebraMap ℚ ℝ)).Splits :=
    hp.of_dvd (Polynomial.map_ne_zero hQ) (Polynomial.map_dvd _ hdvd)
  exact ⟨P, e, P.natDegree, hdvd, he, le_rfl, (natDegree_le_of_dvd hdvd hQ).trans hd,
    sign_certificate P UniqueFactorizationMonoid.squarefree_radical hsplit⟩

lemma necessary (hs : OMA.R_arxiv_2611_24563_R1_H2_R1.H2) : H2 := by
  intro k j hk hj hjk F hF
  dsimp only
  apply or_iff_not_imp_left.mpr
  intro hn
  apply certificate_of_splits hn (transform_bound k F)
  rw [mapped_transform]
  exact hs k j hk hj hjk F hF

theorem main : H1 → H2 → OMA.R_arxiv_2611_24563_R1_H2_R1.H2 := by
  intro test cert k j hk hj hjk F hF
  rw [← mapped_transform]
  let Q : Polynomial ℚ := ∑ s ∈ Finset.range (k + 1),
    C (((k.choose s * s.factorial : ℕ) : ℚ) * F.coeff s) * X ^ (k - s)
  change (Q.map (algebraMap ℚ ℝ)).Splits
  by_cases hQ : Q = 0
  · rw [hQ, Polynomial.map_zero]
    exact Polynomial.Splits.zero
  obtain h | ⟨P, e, m, hd, hp, hm, _, l, r, hlr, ho, hsign⟩ := cert k j hk hj hjk F hF
  · exact (hQ h).elim
  have ne : P ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hd
    exact hQ hd
  have split := test P m hm l r hlr ho hsign
  have div := Polynomial.map_dvd (algebraMap ℚ ℝ) hp
  rw [Polynomial.map_pow] at div
  exact (split.pow e).of_dvd (pow_ne_zero e (Polynomial.map_ne_zero ne)) div

end OMA.R_arxiv_2611_24563_R1_H2_R1_H2_R1
