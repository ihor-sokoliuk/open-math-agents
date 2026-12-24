import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2

/-!
# A half-length factorial product for the strict successor in Erdős 1072(i)

For odd prime p, Wilson reflection pairs n with p−1−n. The two forbidden
residues of m! in the lower half are −1 and (−1)^m. For odd m these agree.
The product W(k) below therefore contains one factor m!+1 at each m from
1 to k and one extra factor m!−1 at each even m. H1 asks whether each
prime passing this finite product test has a larger prime passing it. H2
is the unconditional characterization, including the zero-index exception
at 2. The reverse implication from the held successor statement to H1 is
also proved. No infinitude assertion is used in H2.

Credit: @ihor-sokoliuk. The ordinary full-range criterion follows from
Wilson and the infimum in the pinned Erdős 1072 statement. The new step
pairs the complementary factorials to obtain the half-range criterion.
-/
namespace OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R2

def H1 : Prop :=
  let W := fun k : ℕ => ∏ m ∈ Finset.Icc 1 k,
    (m.factorial+1)*(if Even m then m.factorial-1 else 1)
  ∀ p : ℕ, p.Prime → 2 < p → ¬p ∣ W ((p-1)/2) →
    ∃ q : ℕ, p<q ∧ q.Prime ∧ ¬q ∣ W ((q-1)/2)

def H2 : Prop := ∀ p : ℕ, p.Prime →
  (Erdos1072.f p=p-1 ↔ 2 < p ∧ ¬p ∣ ∏ m ∈ Finset.Icc 1 ((p-1)/2),
    (m.factorial+1)*(if Even m then m.factorial-1 else 1))

theorem necessary (h2 : H2) (target : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H2) : H1 := by
  intro p hp large ok
  obtain ⟨q,⟨prime,eqn⟩,gt⟩ := target p ⟨hp,(h2 p hp).mpr ⟨large,ok⟩⟩
  exact ⟨q,gt,prime,((h2 q prime).mp eqn).2⟩

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_i_R2.H2 := by
  rintro step h2 p ⟨hp,eqn⟩
  obtain ⟨gt,ok⟩ := (h2 p hp).mp eqn
  obtain ⟨q,pq,prime,test⟩ := step p hp gt ok
  exact ⟨q,⟨prime,(h2 q prime).mpr ⟨lt_trans gt pq,test⟩⟩,pq⟩

end OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R2
