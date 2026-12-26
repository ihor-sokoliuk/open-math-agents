import OMAReductions.R_oeis_a245853_R1_H1_R1

/-! # Sparse paired suffixes of powers of twelve -/
namespace OMA.R_oeis_a245853_R1_H1_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 539 ≤ k → k % 500 ∈ ([0, 1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124] : List ℕ) →
  62 ≤ k % 500 →
  (∀ i : ℕ, 4 ≤ i → i < 12 →
    (12^(12+(k-12)%500)*(1+(k-12)/500*802739429375+Nat.choose ((k-12)/500) 2*802739429375^2)) % 1000000000000 / 10^i % 10 ≠ 0) →
  let blocks := fun c : ℕ => (Finset.range 100).filter (fun b => b%10≠0 ∧ b/10≠0 ∧ (c+b)%4=0)
  let level : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ({0}:Finset ℕ) (fun i (S:Finset ℕ) =>
    S.biUnion (fun a => (blocks (a/4^i)).image (fun b => a+100^i*b)))
  let i := k/2
  12^k % 100^i ∈ level i → 0 ∈ Nat.digits 10 (12^k / 100^i)

def H2 : Prop :=
  let blocks := fun c : ℕ => (Finset.range 100).filter (fun b => b%10≠0 ∧ b/10≠0 ∧ (c+b)%4=0)
  let level : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ({0}:Finset ℕ) (fun i (S:Finset ℕ) =>
    S.biUnion (fun a => (blocks (a/4^i)).image (fun b => a+100^i*b)))
  (∀ i : ℕ, (level i).card ≤ 23^i) ∧ ∀ (n i : ℕ), 100^i ≤ n → 4^i ∣ n →
    (0 ∉ Nat.digits 10 n ↔ n % 100^i ∈ level i ∧ 0 ∉ Nat.digits 10 (n / 100^i))

theorem main : H1 → H2 → OMA.R_oeis_a245853_R1_H1_R1.H2 := by
  intro test lift k hk list lo digs
  have le : 100^(k/2) ≤ 12^k := calc
    100^(k/2) = 10^(2*(k/2)) := by rw [pow_mul];norm_num
    _ ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 12^k := Nat.pow_le_pow_left (by decide) _
  have dv : 4^(k/2) ∣ 12^k := (pow_dvd_pow _ (by omega : k/2 ≤ k)).trans
    (pow_dvd_pow_of_dvd (by decide : 4∣12) k)
  by_contra no
  obtain ⟨path,high⟩ := ((lift.2 _ _ le dv).mp no)
  exact high (test k hk list lo digs path)

end OMA.R_oeis_a245853_R1_H1_R1_H2_R1
