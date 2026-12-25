import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1

/-! # Endpoint window estimates for the boundary-weighted Sidon branch
The window double count refines @Lexovian, PR 174551; the preceding integer upper-bound branch is due to @mucoucah. -/
namespace OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1_H1_R1
open Finset

/-- Remaining structural estimate on the original boundary-weighted family. -/
def H1 : Prop :=
  let occupied (A : Finset ℕ) (w j : ℕ) := (A.filter fun x => x < j ∧ j ≤ x+w).card
  let hit (A : Finset ℕ) (w : ℕ) : Finset ℕ :=
    (((A ×ˢ A).filter fun p => p.1 < p.2 ∧ p.2-p.1 < w).image fun p => w-(p.2-p.1))
  let missing (A : Finset ℕ) (w : ℕ) : ℕ := ∑ k ∈ range w \ hit A w, k
  let width (t r : ℕ) : ℕ := min ((t^2+r*t)/2) (min (r*t) (Nat.sqrt (r*(r*t)/3)))
  let edgeMass (A : Finset ℕ) (L w h : ℕ) : ℕ :=
    ∑ a ∈ A, (min w (h-a) + min w ((a+w)-(L+w-h)))
  let credit (A : Finset ℕ) (t r : ℕ) : ℤ :=
    let w := r*t
    let h := width t r
    (∑ i ∈ Ioc h (t^2+w-h), ((occupied A w i : ℤ)-r)^2)
      + 2*(missing A w : ℤ) + 2*(h:ℤ)*(r:ℤ)^2 - 2*(r:ℤ)*edgeMass A (t^2) w h
  let base (t r : ℕ) : ℤ := (r*t:ℕ)*((t:ℤ)-1+(r:ℤ)^2)
  let unit (t r : ℕ) : ℤ := (2*(r:ℤ)-1)*(r*t:ℕ)
  ∃ K : ℕ, ∀ s m : ℕ, 150 ≤ s → 6*s < m → ∀ A : Finset ℕ,
    A⊆Icc 1 ((6*s)^2) → IsSidon (A : Set ℕ) → A.card=m →
    2*(A.filter (· ≤ (6*s)^2/2)).card < 9*s →
    2*(A.filter ((6*s)^2/2 < ·)).card < 9*s →
    (A.filter (fun x => (6*s)^2/4 < x ∧ x ≤ 3*(6*s)^2/4)).card ≤ m/2 →
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 6*s ∧ base (6*s) r ≤ credit A (6*s) r + unit (6*s) r * K

/-- Both comparisons are unconditional. Discarding the endpoint second moments costs
at most two units of excess, uniformly in the size of the Sidon set. -/
def H2 : Prop :=
  let occupied (A : Finset ℕ) (w j : ℕ) := (A.filter fun x => x < j ∧ j ≤ x+w).card
  let hit (A : Finset ℕ) (w : ℕ) : Finset ℕ :=
    (((A ×ˢ A).filter fun p => p.1 < p.2 ∧ p.2-p.1 < w).image fun p => w-(p.2-p.1))
  let missing (A : Finset ℕ) (w : ℕ) : ℕ := ∑ k ∈ range w \ hit A w, k
  let width (t r : ℕ) : ℕ := min ((t^2+r*t)/2) (min (r*t) (Nat.sqrt (r*(r*t)/3)))
  let edgeMass (A : Finset ℕ) (L w h : ℕ) : ℕ :=
    ∑ a ∈ A, (min w (h-a) + min w ((a+w)-(L+w-h)))
  let credit (A : Finset ℕ) (t r : ℕ) : ℤ :=
    let w := r*t
    let h := width t r
    (∑ i ∈ Ioc h (t^2+w-h), ((occupied A w i : ℤ)-r)^2)
      + 2*(missing A w : ℤ) + 2*(h:ℤ)*(r:ℤ)^2 - 2*(r:ℤ)*edgeMass A (t^2) w h
  let base (t r : ℕ) : ℤ := (r*t:ℕ)*((t:ℤ)-1+(r:ℤ)^2)
  let unit (t r : ℕ) : ℤ := (2*(r:ℤ)-1)*(r*t:ℕ)
  ∀ t r : ℕ, 1 ≤ t → 1 ≤ r → r ≤ t → ∀ A : Finset ℕ,
    A⊆Icc 1 (t^2) → IsSidon (A : Set ℕ) →
    let exactValue := base t r - unit t r * ((A.card:ℤ)-t)
    credit A t r ≤ exactValue ∧ exactValue ≤ credit A t r + 2 * unit t r

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1.H1 := by
  intro h1 h2
  let unit (t r : ℕ) : ℤ := (2*(r:ℤ)-1)*(r*t:ℕ)
  obtain ⟨K,hK⟩ := h1
  refine ⟨K,?_⟩
  rintro s m hs hm ⟨A,sub,sid,card,lft,rgt,mid⟩
  obtain ⟨r,hr,rt,test⟩ := hK s m hs hm A sub sid card lft rgt mid
  have cmp := (h2 (6*s) r (by omega) hr rt A sub sid).1
  change _ ≤ _ - unit (6*s) r * ((A.card:ℤ)-(6*s:ℕ)) at cmp
  change _ ≤ _ + unit (6*s) r * K at test
  rw [card] at cmp
  have pos : 0 < unit (6*s) r := by
    dsimp only [unit]
    exact mul_pos (by omega) (by exact_mod_cast Nat.mul_pos (by omega : 0 < r) (by omega : 0 < 6*s))
  have cut : unit (6*s) r * ((m:ℤ)-(6*s:ℕ)) ≤ unit (6*s) r * (K:ℤ) := by linarith
  have := (mul_le_mul_iff_right₀ pos).mp cut
  omega

end OMA.R_Erdos30_erdos_30_variants_O_one_R2_H2_R1_H1_R1
