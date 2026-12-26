import OMAReductions.R_oeis_a030701_R1_H3_R1

/-! # A sparse block test at increasing digit depth

We keep the parent residue list and cutoff. Count
multipliers by consecutive digit pairs and inject exponent blocks into their
surviving suffixes. The open condition searches only the higher digits.

Parent source
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a030701.R1.H3.R1.lean
-/
namespace OMA.R_oeis_a030701_R1_H3_R1_H3_R1

open Finset

/-- For a surviving exponent in the scale block, require a zero above the
inspected suffix. Preserve the precise parent residue list. -/
def H1 : Prop :=
  let S := fun h : ℕ => (Ico (25^h) (25^(h+1))).filter fun n =>
      h+2≤n ∧ ∀ j : Fin (2*(h+2)), 4^n/10^j.val%10 ≠ 0
  ∀ h n : ℕ, n∈S h → 43<n → n%6250 ∈ ([5837,838,2088,3338,4588,5838,2090,3340,4590,5840,842,3342,4592,5842,843,2093,3343,4593,845,2095,3345,4595,5845,846,2096,3346,4596,5846,2097,3347,4597,5847,2098,3348,4598,5848,849,2099,3349,4599,5849,850,2100,3350,4600,5850,854,2104,3354,4604,5854,858,2108,3358,5858,862,2112,4612,5862,863,2113,3363,4613,5863,864,3364,4614,5864,2116,3366,4616,5866,867,2117,3367,4617,5867,868,3368,4618,5868,869,2119,3369,4619,5869,2120,3370,4620,5870,872,2122,3372,4622,5872,873,2123,4623,5873,876,2126,3376,5876,877,2127,3377,4627,5877,878,2128,3378,4628,879,2129,3379,4629,5879,880,3380,4630,5880,882,2132,3382,5882,883,3383,4633,5883,884,2134,3384,5884,885,2135,3385,5885,2136,3386,4636,5886,887,2137,3387,4637,5887,888,2138,3388,4638,5888,889,3389,4639,5889,890,2140,3390,4640,5890,2143,3393,4643,5893,895,2145,3395,4645,896,2146,3396,4646,5896,2147,3397,4647,5897,900,2150,3400,5900,904,2154,3404,4654,5904,907,2157,3407,4657,5907,908,2158,4658,5908,2159,3409,4659,5909,910,2160,3410,4660,5910,2162,3412,4662,5912,915,2165,3415,4665,916,2166,3416,4666,917,2167,4667,5917,918,2168,4668,5918,919,2169,3419,4669,5919,920,2170,3420,4670,5920,922,2172,3422,5922,923,2173,3423,4673,5923,924,2174,4674,5924,925,2175,3425,4675,5925,926,2176,3426,4676,927,2177,4677,5927,928,2178,3428,4678,5928,929,2179,3429,4679,5929,930,2180,3430,4680,5930,932,2182,3432,4682,5932,933,2183,3433,4683,5933,934,2184,3434,4684,5934,935,2185,3435,4685,5935,938,2188,3438,4688] : List ℕ) →
    0 ∈ Nat.digits 10 (4^n / 100^(h+2))

/-- Global two-digit counting, exact exponent period, scale-wise count, and
faithfulness of trimming a suffix known to have no zero. -/
def H2 : Prop :=
  let S := fun h : ℕ => (Ico (25^h) (25^(h+1))).filter fun n =>
      h+2≤n ∧ ∀ j : Fin (2*(h+2)), 4^n/10^j.val%10 ≠ 0
  (∀ h : ℕ, ((range (100^h)).filter fun x =>
    4^h ∣ x ∧ ∀ j : Fin (2*h), x/10^j.val%10 ≠ 0).card ≤ 23^h) ∧
  (∀ k t : ℕ, 4^t ≡ 1 [MOD 5^(k+1)] ↔ 2*5^k ∣ t) ∧
  (∀ h : ℕ, (S h).card ≤ 23^(h+2)) ∧
  (∀ n : ℕ, 43<n → 0 ∉ Nat.digits 10 (4^n) → n∈S (Nat.log 25 n)) ∧
  (∀ h n : ℕ, n∈S h →
    (0 ∈ Nat.digits 10 (4^n) ↔ 0 ∈ Nat.digits 10 (4^n / 100^(h+2))))

theorem main : H1 → H2 → OMA.R_oeis_a030701_R1_H3_R1.H3 := by
  intro high certificate n hn res
  by_contra no
  have mem := certificate.2.2.2.1 n hn no
  exact no ((certificate.2.2.2.2 _ _ mem).mpr (high _ _ mem hn res))

/-- With the unconditional certificate the sparse condition is also necessary. -/
theorem converse (h : OMA.R_oeis_a030701_R1_H3_R1.H3) (certificate : H2) : H1 := by
  dsimp only [H1]
  intro k n mem hn res
  exact (certificate.2.2.2.2 k n mem).mp (h n hn res)

end OMA.R_oeis_a030701_R1_H3_R1_H3_R1
