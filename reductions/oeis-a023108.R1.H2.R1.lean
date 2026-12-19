import OMAReductions.R_oeis_a023108_R1

/-! A one-digit overflow from a symmetric word of raw digit sums
forces every coefficient to be zero or eleven. We peel off both ends,
tracking a common boundary carry at the two ends of the shorter word. -/

namespace OMA.R_oeis_a023108_R1_H2_R1
open OMA.S_oeis_a023108

lemma raw_bound {l : List ℕ} (h : ∀ a ∈ l, a ≤ 18) :
    Nat.ofDigits 10 l + 2 ≤ 2 * 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

lemma strip {a b r : ℕ} {l s : List ℕ} (hr : r ≤ 1)
    (ha : a ≤ 18) (hb : b < 10) (hl : ∀ d ∈ l, d ≤ 18)
    (hs : ∀ d ∈ s, d < 10) (len : s.length = l.length + 1)
    (eq : Nat.ofDigits 10 (a :: (l ++ [a])) + r * (1 + 10 ^ (l.length+2)) =
        Nat.ofDigits 10 (b :: (s ++ [b]))) :
    ∃ c : ℕ, c ≤ 1 ∧ a = 11*c ∧
      Nat.ofDigits 10 l + c * (1 + 10 ^ l.length) = Nat.ofDigits 10 s := by
  have lo := raw_bound hl
  have hi := Nat.ofDigits_lt_base_pow_length (l := b::s) (by decide : 1 < 10)
    (fun d hd => by rcases List.mem_cons.mp hd with rfl|hd; exact hb; exact hs d hd)
  rw [List.length_cons, len, pow_succ, Nat.ofDigits_cons] at hi
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, len,
    show l.length + 2 = l.length + 1 + 1 by rfl, pow_succ] at eq
  let P := 10 ^ (l.length + 1)
  have aux : a + 10 * Nat.ofDigits 10 l + r + (a + 10*r)*P =
      b + 10 * Nat.ofDigits 10 s + 10*b*P := by
    dsimp only [P]
    rw [pow_succ]
    linear_combination (norm := ring) eq
  have smaller : a + 10 * Nat.ofDigits 10 l + r < 3*P := by
    dsimp only [P]
    rw [pow_succ]
    omega
  have upper : a + 10*r < 10*b+10 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right P h
    rw [Nat.add_mul] at hh
    change b + 10 * Nat.ofDigits 10 s < P * 10 at hi
    omega
  have lower : 10*b < a + 10*r + 3 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right P h
    rw [Nat.add_mul] at hh
    omega
  have rem : (a + r) % 10 = b % 10 := by
    have h : (a + r) + 10 * (Nat.ofDigits 10 l + (a+10*r)*10^l.length) =
        b + 10 * (Nat.ofDigits 10 s + 10*b*10^l.length) := by
      linear_combination (norm := ring) eq
    calc
      _ = ((a+r) + 10 * (Nat.ofDigits 10 l + (a+10*r)*10^l.length)) % 10 :=
        (Nat.add_mul_mod_self_left _ _ _).symm
      _ = _ := (congrArg (· % 10) h).trans (Nat.add_mul_mod_self_left _ _ _)
  have casesAB : (a = 0 ∧ b = r) ∨ (a = 11 ∧ b = r + 1) := by
    clear * - ha hb hr upper lower rem
    interval_cases r <;> interval_cases b <;> omega
  rcases casesAB with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine ⟨0, by decide, rfl, ?_⟩
    simp only [zero_mul, zero_add, add_zero] at eq ⊢
    nlinarith
  · refine ⟨1, by decide, rfl, ?_⟩
    nlinarith

lemma forced {u v : List ℕ} {r : ℕ} (hr : r ≤ 1)
    (pu : u.Palindrome) (pv : v.Palindrome) (len : v.length = u.length + 1)
    (hu : ∀ d ∈ u, d ≤ 18) (hv : ∀ d ∈ v, d < 10)
    (eq : Nat.ofDigits 10 u + r * (1 + 10 ^ u.length) = Nat.ofDigits 10 v) :
    ∀ d ∈ u, d = 0 ∨ d = 11 := by
  induction pu generalizing v r with
  | nil => simp
  | singleton a =>
    have ha := hu a (by simp)
    cases pv with
    | nil => simp at len
    | singleton => simp at len
    | @cons_concat b s ps =>
      have hl : s = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst s
      simp [Nat.ofDigits_cons] at eq
      simp only [List.mem_singleton, forall_eq]
      omega
  | @cons_concat a l pl ih =>
    cases pv with
    | nil => simp at len
    | singleton => simp at len
    | @cons_concat b s ps =>
      have hl (d : ℕ) (hd : d ∈ l) := hu d (by simp [hd])
      have hs (d : ℕ) (hd : d ∈ s) := hv d (by simp [hd])
      have ln : s.length = l.length + 1 := by simp at len; omega
      simp only [List.length_cons, List.length_append, List.length_nil] at eq
      obtain ⟨c,hc,ha,he⟩ := strip hr (hu a (by simp)) (hv b (by simp)) hl hs ln eq
      intro d hd
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with h|h|h
      · omega
      · exact ih hc ps ln hl hs he d h
      · omega

lemma strip_prev {a b d i j : ℕ} {l s : List ℕ} (hi : i ≤ 1)
    (ha : a ≤ 18) (hb : b < 10) (hd : d < 10) (hl : ∀ z ∈ l, z ≤ 18)
    (hs : ∀ z ∈ s, z < 10) (len : s.length = l.length)
    (bd : b + d = 0 ∨ b + d = 11)
    (eq : Nat.ofDigits 10 (a :: (l ++ [a])) + i =
        Nat.ofDigits 10 (b :: (s ++ [d])) + j * 10 ^ (l.length+2)) :
    ∃ k : ℕ, k ≤ 1 ∧
      Nat.ofDigits 10 l + j = Nat.ofDigits 10 s + k * 10 ^ l.length ∧
      ((b = 0 ∧ d = 0 ∧ k = i) ∨
       (b = 5 + i ∧ d = 5 + k ∧ k+i = 1)) := by
  have lo := raw_bound hl
  have up := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hs
  rw [len] at up
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, len, pow_succ] at eq
  let P := 10 ^ l.length
  have aux : (a + i) + 10 * (Nat.ofDigits 10 l + a*P) =
        b + 10 * (Nat.ofDigits 10 s + (d+10*j)*P) := by
    dsimp only [P]
    linear_combination (norm := ring) eq
  have rem : (a+i)%10 = b%10 := by
    calc
      _ = ((a+i) + 10 * (Nat.ofDigits 10 l + a*P)) % 10 :=
        (Nat.add_mul_mod_self_left _ _ _).symm
      _ = _ := (congrArg (· % 10) aux).trans (Nat.add_mul_mod_self_left _ _ _)
  have hdiv : ∃ c : ℕ, c ≤ 1 ∧ a+i = b + 10*c := by
    exact ⟨(a+i)/10, by omega, by omega⟩
  obtain ⟨c,hc,he⟩ := hdiv
  have mid : Nat.ofDigits 10 l + c + a*P = Nat.ofDigits 10 s + (d+10*j)*P := by omega
  have lower : a ≤ d+10*j := by
    by_contra! h
    have hh := Nat.mul_le_mul_right P h
    rw [Nat.succ_mul] at hh
    change Nat.ofDigits 10 s < P at up
    omega
  have upper : d+10*j < a+2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right P h
    rw [Nat.add_mul] at hh
    change Nat.ofDigits 10 l + 2 ≤ 2 * P at lo
    omega
  let k := d+10*j-a
  have hk : k ≤ 1 := by dsimp only [k]; omega
  have hk' : d + 10*j = a + k := by dsimp only [k]; omega
  have pair : c = j ∧ ((b = 0 ∧ d = 0 ∧ k = i) ∨
      (b = 5 + i ∧ d = 5 + k ∧ k+i = 1)) := by
    clear * - hi hb hd bd hc he hk hk'
    omega
  rw [hk', Nat.add_mul, pair.1] at mid
  exact ⟨k,hk,by change Nat.ofDigits 10 l + j = Nat.ofDigits 10 s + k * P; omega,pair.2⟩

lemma zip_ends (b d : ℕ) (s : List ℕ) :
    (b :: (s ++ [d])).zipWith (· + ·) (b :: (s ++ [d])).reverse =
      (b+d) :: (s.zipWith (· + ·) s.reverse ++ [d+b]) := by
  rw [List.reverse_cons, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.cons_append, List.zipWith_cons_cons, List.zipWith_append (by simp)]
  rfl

/-- With no zeros, the carry state (i,j) moves to (j,1-i) and the
word has a period-four decimal expansion, with phase fixed by that state. -/
lemma period_step {s : List ℕ} {i j k : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hk : k+i = 1)
    (h : 9999 * Nat.ofDigits 10 s + (6655 - 99*j - 990*k) =
      10 ^ s.length * (6655 - 99*k - 990*j)) :
    9999 * Nat.ofDigits 10 ((5+i) :: (s ++ [5+k])) + (6655 - 99*i - 990*j) =
      10 ^ ((5+i) :: (s ++ [5+k])).length * (6655 - 99*j - 990*i) := by
  interval_cases i <;> interval_cases j <;>
    have he : k = 1 ∨ k = 0 := by omega
  all_goals
    rcases he with rfl|rfl <;> first | omega | skip
  all_goals
    simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil,
      List.length_cons, List.length_append, List.length_nil, pow_succ]
    norm_num at h ⊢
    omega

lemma previous {v u : List ℕ} {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1)
    (pu : u.Palindrome) (len : v.length = u.length)
    (hu : ∀ d ∈ u, d ≤ 18) (hv : ∀ d ∈ v, d < 10)
    (eq : Nat.ofDigits 10 u + i = Nat.ofDigits 10 v + j * 10 ^ u.length)
    (pairs : ∀ d ∈ v.zipWith (· + ·) v.reverse, d = 0 ∨ d = 11) :
    (∀ d ∈ v, d = 0 ∨ d = 5 ∨ d = 6) ∧ v.count 5 = v.count 6 ∧
    (0 ∉ v → 9999 * Nat.ofDigits 10 v + (6655 - 99*i - 990*j) =
      10 ^ v.length * (6655 - 99*j - 990*i)) := by
  induction v using List.bidirectionalRecOn generalizing u i j with
  | H0 =>
    have h : u = [] := List.length_eq_zero_iff.mp len.symm
    subst u
    simp at eq
    simp [eq]
  | H1 b =>
    have h := pairs (b+b) (by simp)
    have hb : b = 0 := by omega
    simp [hb]
  | Hn b s d ih =>
    cases pu with
    | nil => simp at len
    | singleton => simp at len
    | @cons_concat a l pl =>
      have hl (z : ℕ) (hz : z ∈ l) := hu z (by simp [hz])
      have hs (z : ℕ) (hz : z ∈ s) := hv z (by simp [hz])
      have ln : s.length = l.length := by simpa using len
      rw [zip_ends] at pairs
      simp only [List.length_cons, List.length_append, List.length_nil] at eq
      obtain ⟨k,hk,he,hd⟩ := strip_prev hi (hu a (by simp)) (hv b (by simp))
        (hv d (by simp)) hl hs ln (pairs (b+d) (by simp)) eq
      obtain ⟨alphabet, count, per⟩ := ih hj hk pl ln hl hs he
        (fun z hz => pairs z (by simp [hz]))
      refine ⟨?_,?_,?_⟩
      · intro z hz
        simp at hz
        rcases hz with hz|hz|hz
        · omega
        · exact alphabet z hz
        · omega
      · have ends : (b = 0 ∧ d = 0) ∨ (b = 5 ∧ d = 6) ∨ (b = 6 ∧ d = 5) := by omega
        rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [List.count_append, count]
      · intro nz
        rcases hd with ⟨rfl,_,_⟩|⟨rfl,rfl,hki⟩
        · exact (nz (by simp)).elim
        · exact period_step hi hj hki (per (fun h => nz (by simp [h])))

lemma zip_bound {l t : List ℕ} (hl : ∀ d ∈ l, d < 10) (ht : ∀ d ∈ t, d < 10) :
    ∀ d ∈ l.zipWith (· + ·) t, d ≤ 18 := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    cases t with
    | nil => simp
    | cons b t =>
      intro d hd
      rw [List.zipWith_cons_cons, List.mem_cons] at hd
      rcases hd with rfl|hd
      · have := hl a (by simp)
        have := ht b (by simp)
        omega
      · exact ih (fun z hz => hl z (by simp [hz])) (fun z hz => ht z (by simp [hz])) d hd

/-- The raw word used in the parent reduction, with an explicit coefficient bound.
The value and symmetry arguments follow oeis-a023108.R1, next_not_pal,
lines 99–110 of reductions/oeis-a023108.R1.lean (PR 121361). -/
lemma raw (x : ℕ) :
    let l := Nat.digits 10 x
    let u := l.zipWith (· + ·) l.reverse
    u.Palindrome ∧ u.length = l.length ∧
      (∀ d ∈ u, d ≤ 18) ∧ Nat.ofDigits 10 u = T x := by
  intro l u
  have valid (d : ℕ) (hd : d ∈ l) : d < 10 := Nat.digits_lt_base (by decide) hd
  refine ⟨List.Palindrome.of_reverse_eq ?_, by simp [u,List.length_zipWith],
    zip_bound valid (fun d hd => valid d (List.mem_reverse.mp hd)), ?_⟩
  · dsimp only [u]
    rw [List.reverse_zipWith,List.reverse_reverse,List.zipWith_comm_of_comm Nat.add_comm]
    simp
  · dsimp only [u]
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp)]
    change Nat.ofDigits 10 (Nat.digits 10 x) + rev x = _
    rw [Nat.ofDigits_digits]
    rfl

lemma forced_input {x : ℕ} {s : List ℕ} (len : s.length+1 = (Nat.digits 10 x).length)
    (ps : s.reverse = s) (hs : ∀ d ∈ s, d < 10)
    (eq : T x = 10 ^ (Nat.digits 10 x).length + 10 * Nat.ofDigits 10 s + 1) :
    let l := Nat.digits 10 x
    ∀ d ∈ l.zipWith (· + ·) l.reverse, d = 0 ∨ d = 11 := by
  obtain ⟨pu,lu,hu,eu⟩ := raw x
  have pv := List.Palindrome.cons_concat 1 (List.Palindrome.of_reverse_eq ps)
  refine forced (r := 0) (by decide) pu pv ?_ hu ?_ ?_
  · simp [lu,len]
  · intro d hd
    simp at hd
    rcases hd with rfl|h|rfl
    · decide
    · exact hs d h
    · decide
  · rw [eu,eq,← len,pow_succ]
    simp only [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_nil]
    ring

/-- A word satisfying the mirror-sum condition cannot begin with one.
Consequently it could not have been produced by a width increase. -/
lemma no_growth {v : List ℕ} {w : ℕ}
    (hv : ∀ d ∈ v, d < 10)
    (pairs : ∀ d ∈ v.zipWith (· + ·) v.reverse, d = 0 ∨ d = 11)
    (len : v.length = w+1)
    (lo : 10^w ≤ Nat.ofDigits 10 v) (up : Nat.ofDigits 10 v < 2 * 10^w) :
    False := by
  induction v using List.bidirectionalRecOn with
  | H0 => simp at len
  | H1 b =>
    have h := pairs (b+b) (by simp)
    have hw : w = 0 := by simpa using len.symm
    simp [hw] at lo
    omega
  | Hn b s d _ =>
    have h : s.length+1 = w := by simpa using len
    have hb := hv b (by simp)
    rw [zip_ends] at pairs
    have bd := pairs (b+d) (by simp)
    have bound := Nat.ofDigits_lt_base_pow_length (l := b::s) (by decide : 1 < 10)
      (fun z hz => hv z (by simp at hz ⊢; tauto))
    rw [List.length_cons,h] at bound
    change 10^w ≤ Nat.ofDigits 10 ((b::s) ++ [d]) at lo
    change Nat.ofDigits 10 ((b::s) ++ [d]) < 2 * 10^w at up
    rw [Nat.ofDigits_append,List.length_cons,h,Nat.ofDigits_singleton] at lo up
    by_cases hd : d = 0
    · simp [hd] at lo
      omega
    · have hh := Nat.mul_le_mul_left (10^w) (show 2 ≤ d by omega)
      rw [Nat.mul_comm (10^w) 2] at hh
      omega

lemma previous_iterate {y : ℕ}
    (pairs : ∀ d ∈ (Nat.digits 10 (T y)).zipWith (· + ·) (Nat.digits 10 (T y)).reverse,
      d = 0 ∨ d = 11) :
    let v := Nat.digits 10 (T y)
    (∀ d ∈ v, d = 0 ∨ d = 5 ∨ d = 6) ∧ v.count 5 = v.count 6 ∧
    (0 ∉ v → 9999 * T y + 6655 = 10 ^ v.length * 6655) := by
  intro v
  have hv (d : ℕ) (hd : d ∈ v) : d < 10 := Nat.digits_lt_base (by decide) hd
  have val : Nat.ofDigits 10 v = T y := Nat.ofDigits_digits ..
  obtain ⟨pu,lu,hu,eu⟩ := raw y
  let w := (Nat.digits 10 y).length
  have len : v.length = w := by
    have lower : w ≤ v.length :=
      Nat.le_length_digits_le 10 _ _ (show y ≤ T y from Nat.le_add_right ..)
    by_cases small : T y < 10^w
    · exact le_antisymm ((Nat.digits_length_le_iff (by decide) _).mpr small) lower
    · have h := raw_bound hu
      rw [eu,lu] at h
      have up : T y < 2 * 10^w := by dsimp only [w]; omega
      have ul : v.length ≤ w+1 :=
        (Nat.digits_length_le_iff (by decide) _).mpr (by rw [pow_succ]; omega)
      have ll : w < v.length :=
        (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (Nat.le_of_not_gt small)
      exact (no_growth (v := v) (w := w) hv pairs (by omega)
        (val ▸ Nat.le_of_not_gt small) (val ▸ up)).elim
  obtain ⟨alpha,count,per⟩ := previous (i := 0) (j := 0) (by decide) (by decide)
    pu (len.trans lu.symm) hu hv (by rw [eu,val]; simp) pairs
  exact ⟨alpha,count,by rw [← val]; exact per⟩

/-- Arithmetic exclusion of the zero-free period-four family. -/
def H1 : Prop := ∀ k : ℕ,
  let x := T^[k] 196
  9999 * x + 6655 ≠ 10 ^ (Nat.digits 10 x).length * 6655

/-- Sparse balanced words with at least one zero are absent from the orbit. -/
def H2 : Prop := ∀ k : ℕ,
  let l := Nat.digits 10 (T^[k] 196)
  0 ∈ l → l.count 5 = l.count 6 → ∃ d ∈ l, d ≠ 0 ∧ d ≠ 5 ∧ d ≠ 6

theorem main : H1 → H2 → OMA.R_oeis_a023108_R1.H2 := by
  intro h₁ h₂ k x w s hs ps valid eq
  have pair := forced_input hs ps valid eq
  dsimp only [x] at pair
  cases k with
  | zero =>
    have := pair 7 (by decide)
    omega
  | succ k =>
    have ha := h₁ (k+1)
    have hb := h₂ (k+1)
    rw [Function.iterate_succ_apply'] at pair ha hb
    obtain ⟨alpha,count,per⟩ := previous_iterate pair
    by_cases h : 0 ∈ Nat.digits 10 (T (T^[k] 196))
    · obtain ⟨d,hd,h0,h5,h6⟩ := hb h count
      have := alpha d hd
      omega
    · exact ha (per h)

end OMA.R_oeis_a023108_R1_H2_R1
