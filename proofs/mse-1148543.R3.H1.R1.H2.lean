import OMAReductions.R_mse_1148543_R3_H1_R1

/-! Finite exceptional-pair bounds and exact counting tests for a second twin-sum partition. -/
namespace OMA.R_mse_1148543_R3_H1_R1

section
open Finset

def properPowers (N : ℕ) :=
  (range (N+1)).filter fun a => IsPrimePow a ∧ ¬ a.Prime

def powerBox (N B j : ℕ) :=
  ((Icc 1 B) ×ˢ (Icc j (Nat.log 2 N))).image (fun u : ℕ × ℕ => u.1^u.2)

def squares (N : ℕ) := (Icc 1 (Nat.sqrt N)).image fun a => a^2

theorem proper_witness {N a : ℕ} (h : a∈properPowers N) :
    ∃ b e : ℕ, b.Prime ∧ 2 ≤ e ∧ e ≤ Nat.log 2 N ∧ b^e=a ∧ a ≤ N := by
  obtain ⟨ha,pp,notprime⟩ := mem_filter.mp h
  have bound : a ≤ N := by simpa using mem_range.mp ha
  obtain ⟨b,e,hb,he,eq⟩ := (isPrimePow_nat_iff a).mp pp
  have he1 : e≠1 := by
    rintro rfl
    exact notprime (by rw [←eq,pow_one];exact hb)
  have logbound : e ≤ Nat.log 2 N := Nat.le_log_of_pow_le Nat.one_lt_two
    ((Nat.pow_le_pow_left hb.two_le e).trans (by rwa [eq]))
  exact ⟨b,e,hb,by omega,logbound,eq,bound⟩

theorem box_card (N B j : ℕ) :
    (powerBox N B j).card ≤ B*(Nat.log 2 N+1-j) := by
  unfold powerBox
  exact card_image_le.trans (by simp [card_product])

theorem squares_card (N : ℕ) : (squares N).card ≤ Nat.sqrt N := by
  unfold squares
  exact card_image_le.trans (by simp)

theorem broad_card (N : ℕ) : (properPowers N).card ≤ Nat.sqrt N*Nat.log 2 N := by
  have sub : properPowers N ⊆ powerBox N (Nat.sqrt N) 1 := by
    intro a ha
    obtain ⟨b,e,hb,he,el,eq,hn⟩ := proper_witness ha
    have bs : b ≤ Nat.sqrt N := Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hb.one_lt.le he).trans (by rwa [eq]))
    exact mem_image.mpr ⟨(b,e),mem_product.mpr ⟨mem_Icc.mpr ⟨hb.one_lt.le,bs⟩,
      mem_Icc.mpr ⟨by omega,el⟩⟩,eq⟩
  simpa using (card_le_card sub).trans (box_card N (Nat.sqrt N) 1)

/-- The two-dimensional box is only needed from exponent three onward.
Exponent two contributes at most one value for each square root. -/
theorem sharp_card (N : ℕ) :
    (properPowers N).card ≤ Nat.sqrt N+Nat.nthRoot 3 N*(Nat.log 2 N-2) := by
  have sub : properPowers N ⊆ squares N ∪ powerBox N (Nat.nthRoot 3 N) 3 := by
    intro a ha
    obtain ⟨b,e,hb,he,el,eq,hn⟩ := proper_witness ha
    by_cases two : e=2
    · subst e
      exact mem_union_left _ (mem_image.mpr ⟨b,mem_Icc.mpr ⟨hb.one_lt.le,
        Nat.le_sqrt'.mpr (by rwa [eq])⟩,eq⟩)
    · have high : 3 ≤ e := by omega
      have cube : b ≤ Nat.nthRoot 3 N := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr
        ((Nat.pow_le_pow_right hb.one_lt.le high).trans (by rwa [eq]))
      exact mem_union_right _ (mem_image.mpr ⟨(b,e),mem_product.mpr
        ⟨mem_Icc.mpr ⟨hb.one_lt.le,cube⟩,mem_Icc.mpr ⟨high,el⟩⟩,eq⟩)
  have box := box_card N (Nat.nthRoot 3 N) 3
  have eq : Nat.log 2 N+1-3=Nat.log 2 N-2 := by omega
  rw [eq] at box
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (squares_card N) box))
end

section
open Finset

def powerPairs (N : ℕ) := (range (N+1)).filter fun a => IsPrimePow a ∧ IsPrimePow (N-a)
def primePairs (N : ℕ) := (range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime
def errors (N : ℕ) := powerPairs N \ primePairs N

theorem prime_subset (N : ℕ) : primePairs N ⊆ powerPairs N := by
  intro a h
  obtain ⟨ha,hp,hq⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨ha,hp.isPrimePow,hq.isPrimePow⟩

/-- The excess in the prime-power count is exactly the exceptional count. -/
theorem exact_count (N : ℕ) : (errors N).card+(primePairs N).card=(powerPairs N).card :=
  card_sdiff_add_card_eq_card (prime_subset N)

theorem errors_cover (N : ℕ) :
    errors N ⊆ properPowers N ∪ (properPowers N).image (fun a => N-a) := by
  intro a h
  obtain ⟨hpow,hnot⟩ := mem_sdiff.mp h
  obtain ⟨ha,hp,hq⟩ := mem_filter.mp hpow
  have le : a ≤ N := by simpa using mem_range.mp ha
  by_cases prime : a.Prime
  · have notq : ¬(N-a).Prime := fun hpr => hnot (mem_filter.mpr ⟨ha,prime,hpr⟩)
    refine mem_union_right _ (mem_image.mpr ⟨N-a,?_,by omega⟩)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hq,notq⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨ha,hp,prime⟩)

theorem error_le_twice (N : ℕ) : (errors N).card ≤ 2*(properPowers N).card := by
  have h := (card_le_card (errors_cover N)).trans (card_union_le _ _)
  have hi : ((properPowers N).image (fun a => N-a)).card ≤ (properPowers N).card := card_image_le
  omega

theorem generic_error (N : ℕ) : (errors N).card ≤ 2*Nat.sqrt N*Nat.log 2 N := by
  rw [mul_assoc]
  exact (error_le_twice N).trans (Nat.mul_le_mul_left 2 (broad_card N))

theorem refined_error (N : ℕ) :
    (errors N).card ≤ 2*(Nat.sqrt N+Nat.nthRoot 3 N*(Nat.log 2 N-2)) :=
  (error_le_twice N).trans (Nat.mul_le_mul_left 2 (sharp_card N))
end

section
open Finset

/-- The earlier finite-range note for this step observes that 6 divides
the centre. Both factors rule out even a prime-power diagonal entry. -/
theorem no_diagonal {p : ℕ} (hp : p.Prime) (ht : (p+2).Prime) (hb : 120000 ≤ p) :
    ¬ IsPrimePow (p+1) := by
  have n2 : ¬2∣p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have n3 : p%3≠0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have n3' : ¬3∣p+2 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h
    omega
  have f2 : 2∣p+1 := by omega
  have n31 : p%3≠1 := fun h => n3' ⟨p/3+1,by omega⟩
  have f3 : 3∣p+1 := ⟨p/3+1,by omega⟩
  intro h
  obtain ⟨b,_,uniq⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  have contradiction := (uniq 2 ⟨Nat.prime_two,f2⟩).trans (uniq 3 ⟨Nat.prime_three,f3⟩).symm
  omega

theorem pair_mem {N a b : ℕ} (ha : a.Prime) (hb : b.Prime) (eq : a+b=N) :
    a∈primePairs N := by
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (by omega),ha,by rwa [show N-a=b by omega]⟩

theorem only_original {p : ℕ} (hp : p.Prime) (ht : (p+2).Prime) (hb : 120000 ≤ p)
    (none : ¬∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r=p+(p+2) ∧ q≠p) :
    primePairs (p+(p+2))={p,p+2} := by
  apply Subset.antisymm
  · intro a ha
    obtain ⟨hlo,h1,h2⟩ := mem_filter.mp ha
    let b := p+(p+2)-a
    have eq : a+b=p+(p+2) := by
      have := mem_range.mp hlo
      dsimp [b];omega
    have neq : a≠b := by
      intro e
      have cen : a=p+1 := by omega
      exact no_diagonal hp ht hb (cen ▸ h1.isPrimePow)
    simp only [mem_insert,mem_singleton]
    by_cases hlt : a < b
    · left
      by_contra n
      exact none ⟨a,b,h1,h2,hlt,eq,n⟩
    · have eb : b=p := by
        by_contra n
        exact none ⟨b,a,h2,h1,by omega,by omega,n⟩
      right;omega
  · intro a ha
    rcases mem_insert.mp ha with h|h
    · subst a
      exact pair_mem hp ht rfl
    · obtain rfl := mem_singleton.mp h
      exact pair_mem ht hp (by omega)

theorem transfer : H2 := by
  intro p hp ht _ hcut
  dsimp only
  intro none
  change (powerPairs (p+(p+2))).card ≤ _
  have orig := only_original hp ht hcut none
  have count := exact_count (p+(p+2))
  rw [orig] at count
  simp at count
  have err := refined_error (p+(p+2))
  omega

/-- A second unordered pair contributes two further, distinct orders. -/
theorem four_orders {p : ℕ} (hp : p.Prime) (ht : (p+2).Prime)
    (other : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r=p+(p+2) ∧ q≠p) :
    4 ≤ (primePairs (p+(p+2))).card := by
  obtain ⟨q,r,hq,hr,hlt,eq,ne⟩ := other
  have h1 := pair_mem hp ht rfl
  have h2 := pair_mem ht hp (show p+2+p=p+(p+2) by omega)
  have h3 := pair_mem hq hr eq
  have h4 := pair_mem hr hq (show r+q=p+(p+2) by omega)
  have sub : ({p,p+2,q,r}:Finset ℕ)⊆primePairs (p+(p+2)) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with h|h|h|h <;> subst a <;> assumption
  have hsize : ({p,p+2,q,r}:Finset ℕ).card=4 := by
    have a : p≠q := by omega
    have b : p≠r := by omega
    have c : p+2≠q := by omega
    have e : p+2≠r := by omega
    have f : q≠r := by omega
    simp [a,b,c,e,f]
  rw [←hsize];exact card_le_card sub

theorem exact_test {p : ℕ} (hp : p.Prime) (ht : (p+2).Prime) (hb : 120000 ≤ p) :
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q+r=p+(p+2) ∧ q≠p) ↔
    (errors (p+(p+2))).card+2 < (powerPairs (p+(p+2))).card := by
  have ct := exact_count (p+(p+2))
  refine ⟨fun other => ?_, fun mass => ?_⟩
  · have := four_orders hp ht other
    omega
  · by_contra none
    rw [only_original hp ht hb none] at ct
    simp at ct
    omega
end

end OMA.R_mse_1148543_R3_H1_R1

theorem OMA.solution : OMA.R_mse_1148543_R3_H1_R1.H2 := OMA.R_mse_1148543_R3_H1_R1.transfer
