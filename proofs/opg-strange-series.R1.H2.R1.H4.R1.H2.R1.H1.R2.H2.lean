import OMAReductions.R_opg_strange_series_R1_H2_R1_H4_R1_H2_R1_H1_R2

/-!
# A uniform parity-frequency obstruction and its certified dyadic cylinders

For a prefix with every input at least s>1, each odd unaccelerated Collatz
step satisfies 2f(x) ≤ (6+2/s)x and each even step satisfies 2f(x)=x.
If the initial value n≥319 has not descended by time k>0, the exact product
bound and (6+2/319)^46 < 2^119 imply 119o>46k for the odd count o.

Translating a starting value by a multiple of 2^k preserves its k parities
while the reference path stays above 1. The certified scans below cover
the first four representatives of each inherited residue and extend them
to whole progressions modulo 2^176. They respect f(1)=1.
-/
namespace OMA.R_opg_strange_series_R1_H2_R1_H4_R1_H2_R1_H1_R2
open OMA.S_opg_strange_series

def odds (n k : ℕ) := ((Finset.range k).filter (fun i => f^[i] n % 2 = 1)).card

theorem odds_step (n k : ℕ) : odds n (k+1)=odds n k + if f^[k] n%2=1 then 1 else 0 := by
  simp only [odds,Finset.range_add_one,Finset.filter_insert]
  split <;> simp_all

/-- A lower bound s on all inputs in the prefix controls the product of its odd-step distortions. -/
theorem prefix_product {n s k : ℕ} (hs : 1 < s)
    (floor : ∀ i < k, s ≤ f^[i] n) :
    (f^[k] n : ℚ)*2^k ≤ n*(6+2/(s:ℚ))^(odds n k) := by
  induction k with
  | zero => simp [odds]
  | succ k ih =>
    have prev := ih (fun i h => floor i (by omega))
    let x := f^[k] n
    have hx : s ≤ x := floor k (by omega)
    have x1 : x≠1 := by omega
    have sn : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
    have sx : (s:ℚ)≤x := by exact_mod_cast hx
    change (x:ℚ)*2^k ≤ _ at prev
    rw [Function.iterate_succ_apply',odds_step]
    change (f x:ℚ)*2^(k+1) ≤ n*(6+2/(s:ℚ))^(odds n k+if x%2=1 then 1 else 0)
    by_cases odd : x%2=1
    · simp only [f,if_neg x1,if_pos odd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ]
      have step : (3*(x:ℚ)+1)*2 ≤ (x:ℚ)*(6+2/(s:ℚ)) := by
        field_simp
        linarith
      calc
        _ = ((3*(x:ℚ)+1)*2)*2^k := by ring
        _ ≤ ((x:ℚ)*(6+2/(s:ℚ)))*2^k := mul_le_mul_of_nonneg_right step (by positivity)
        _ = ((x:ℚ)*2^k)*(6+2/(s:ℚ)) := by ring
        _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right prev (by positivity : (0:ℚ)≤6+2/(s:ℚ))
    · have he : x/2*2=x := by omega
      have he' : ((x/2 : ℕ):ℚ)*2=x := by exact_mod_cast he
      simp only [f,if_neg x1,if_neg odd,Nat.add_zero,pow_succ]
      calc
        _ = (((x/2 : ℕ):ℚ)*2)*2^k := by ring
        _ ≤ _ := by rw [he']; exact prev

theorem exact_obstruction {n k : ℕ} (hn : 1 < n) (h : ∀ i ≤ k, n ≤ f^[i] n) :
    (2:ℚ)^k ≤ (6+2/(n:ℚ))^(odds n k) := by
  have P := prefix_product (n := n) hn (k := k) (fun i hi => h i hi.le)
  have B : (n:ℚ)≤f^[k] n := by exact_mod_cast h k le_rfl
  apply le_of_mul_le_mul_left (a := (n:ℚ))
  · exact (mul_le_mul_of_nonneg_right B (by positivity)).trans P
  · exact_mod_cast (show 0<n by omega)

theorem rational_cut : (6+2/319:ℚ)^46 < 2^119 := by decide +kernel

theorem frequency_obstruction {n k : ℕ} (hn : 319 ≤ n) (hk : 0 < k)
    (h : ∀ i ≤ k, n ≤ f^[i] n) : 46*k < 119*odds n k := by
  have prod := exact_obstruction (by omega : 1<n) h
  let R : ℚ := 6+2/n
  have pos : 0<R := by dsimp [R]; positivity
  have one : 1≤R := by
    dsimp [R]
    have hpos : (0:ℚ)≤2/n := by positivity
    linarith
  have upper : R ≤ 6+2/319 := by
    apply add_le_add_right
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have small : R^46 < (2:ℚ)^119 := (pow_le_pow_left₀ pos.le upper 46).trans_lt rational_cut
  by_contra! bad
  have impossible : ((2:ℚ)^119)^k < (2^119)^k := calc
    _ = (2^k)^119 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (R^(odds n k))^119 := pow_le_pow_left₀ (by positivity) prod _
    _ = R^(119*odds n k) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ R^(46*k) := pow_le_pow_right₀ one bad
    _ = (R^46)^k := pow_mul .. 
    _ < _ := pow_lt_pow_left₀ small (by positivity) hk.ne'
  exact (lt_irrefl _ impossible)

theorem lift_prefix {n k : ℕ} (safe : ∀ j<k, 1 < f^[j] n) (t : ℕ) :
    odds (n+2^k*t) k = odds n k ∧ f^[k] (n+2^k*t)=f^[k] n+6^(odds n k)*t := by
  induction k generalizing t with
  | zero => simp [odds]
  | succ k ih =>
    specialize ih (fun j hj => safe j (by omega)) (2*t)
    have rep : n+2^(k+1)*t=n+2^k*(2*t) := by ring
    let x := f^[k] n
    let u := 6^(odds n k)*t
    have tr : f^[k] (n+2^(k+1)*t)=x+2*u := by rw [rep,ih.2]; dsimp [x,u];ring
    have ct : odds (n+2^(k+1)*t) k=odds n k := by rw [rep]; exact ih.1
    have xx : 1<x := safe k (by omega)
    have x1 : x≠1 := by omega
    have z1 : x+2*u≠1 := by omega
    have mod : (x+2*u)%2=x%2 := by omega
    constructor
    · rw [odds_step,odds_step,ct,tr,mod]
    · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',tr,odds_step]
      change f (x+2*u) = f x+6^(odds n k+if x%2=1 then 1 else 0)*t
      by_cases o : x%2=1
      · simp only [f,if_neg z1,if_neg x1,mod,o,if_true,pow_succ]; dsimp [u];ring
      · simp only [f,if_neg z1,if_neg x1,mod,if_neg o,Nat.add_zero]; change _ = x/2+u;omega

def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, x, k, o =>
    if 1 < x then
      let next := o + if x%2=1 then 1 else 0
      if 119*next≤46*(k+1) then true else scan fuel (f x) (k+1) next
    else false

theorem scan_sound (a : ℕ) {fuel k : ℕ} (safe : ∀ j<k, 1<f^[j] a)
    (passed : scan fuel (f^[k] a) k (odds a k)=true) :
    ∃ j, 0<j ∧ j≤k+fuel ∧ 119*odds a j≤46*j ∧ ∀ i<j, 1<f^[i] a := by
  induction fuel generalizing k with
  | zero => simp [scan] at passed
  | succ fuel ih =>
    by_cases hx : 1 < f^[k] a
    · have safe' : ∀ i<k+1, 1<f^[i] a := by
        intro i hi
        rcases lt_or_eq_of_le (show i≤k by omega) with lt | eq
        · exact safe i lt
        · exact eq ▸ hx
      simp only [scan,if_pos hx,←odds_step] at passed
      split at passed
      next yes => exact ⟨k+1,by omega,by omega,yes,safe'⟩
      next no =>
        rw [←Function.iterate_succ_apply' f k a] at passed
        obtain ⟨j,jp,jl,jo,js⟩ := ih safe' passed
        exact ⟨j,jp,by omega,jo,js⟩
    · simp [scan,hx] at passed

theorem cylinder_test {r K : ℕ} (pass : scan K r 0 0=true) (t : ℕ) :
    ∃ j, 0<j ∧ j≤K ∧ 119*odds (r+2^K*t) j≤46*j := by
  have start : scan K (f^[0] r) 0 (odds r 0)=true := by simpa [odds] using pass
  obtain ⟨j,pos,bound,test,safe⟩ := scan_sound r (by simp) start
  have jk : j≤K := by omega
  have id : r+2^K*t=r+2^j*(2^(K-j)*t) := by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le jk]
  refine ⟨j,pos,jk,?_⟩
  rw [id,(lift_prefix safe _).1];exact test

private def batch0 : List ℕ := [319, 1343, 3391, 4415, 6463, 8511, 9535, 11583, 12607, 14655, 15679, 16703]

private theorem check0 : batch0.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch1 : List ℕ := [19775, 23871, 24895, 25919, 27967, 28991, 31039, 37183, 39231, 41279, 43327, 44351]

private theorem check1 : batch1.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch2 : List ℕ := [45375, 48447, 49471, 52543, 53567, 55615, 57663, 58687, 59711, 60735, 61759, 63807]

private theorem check2 : batch2.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch3 : List ℕ := [65855, 66879, 68927, 69951, 71999, 75071, 78143, 82239, 85311, 86335, 88383, 90431]

private theorem check3 : batch3.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch4 : List ℕ := [91455, 92479, 93503, 94527, 96575, 97599, 100671, 102719, 104767, 106815, 108863, 109887]

private theorem check4 : batch4.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch5 : List ℕ := [110911, 113983, 115007, 118079, 119103, 121151, 123199, 124223, 125247, 126271, 127295, 132415]

private theorem check5 : batch5.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch6 : List ℕ := [135487, 137535, 139583, 142655, 143679, 145727, 146751, 147775, 150847, 151871, 153919, 154943]

private theorem check6 : batch6.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch7 : List ℕ := [155967, 156991, 158015, 159039, 160063, 162111, 163135, 166207, 168255, 170303, 172351, 174399]

private theorem check7 : batch7.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch8 : List ℕ := [175423, 176447, 179519, 184639, 186687, 188735, 190783, 191807, 192831, 194879, 196927, 199999]

private theorem check8 : batch8.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch9 : List ℕ := [201023, 203071, 205119, 206143, 208191, 209215, 211263, 212287, 213311, 216383, 217407, 219455]

private theorem check9 : batch9.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch10 : List ℕ := [220479, 221503, 222527, 223551, 224575, 225599, 227647, 228671, 231743, 233791, 235839, 237887]

private theorem check10 : batch10.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch11 : List ℕ := [240959, 241983, 245055, 246079, 249151, 250175, 252223, 254271, 255295, 256319, 257343, 258367]

private theorem check11 : batch11.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch12 : List ℕ := [260415, 1407, 5503, 14719, 17791, 21887, 25983, 31103, 32127, 34175, 40319, 50559]

private theorem check12 : batch12.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch13 : List ℕ := [54655, 58751, 62847, 63871, 64895, 66943, 71039, 72063, 80255, 83327, 87423, 96639]

private theorem check13 : batch13.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch14 : List ℕ := [99711, 107903, 114047, 116095, 120191, 124287, 128383, 129407, 130431, 132479, 136575, 137599]

private theorem check14 : batch14.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch15 : List ℕ := [145791, 148863, 152959, 157055, 162175, 163199, 165247, 171391, 173439, 179583, 181631, 185727]

private theorem check15 : batch15.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch16 : List ℕ := [189823, 193919, 194943, 195967, 198015, 203135, 214399, 218495, 222591, 227711, 228735, 230783]

private theorem check16 : batch16.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch17 : List ℕ := [236927, 238975, 245119, 255359, 261503, 1439, 2463, 4511, 5535, 7583, 8607, 9631]

private theorem check17 : batch17.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch18 : List ℕ := [12703, 16799, 17823, 18847, 20895, 21919, 23967, 30111, 32159, 34207, 36255, 37279]

private theorem check18 : batch18.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

private def batch19 : List ℕ := [38303, 41375, 42399, 45471, 46495, 48543, 50591]

private theorem check19 : batch19.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by decide +kernel

def residues : List ℕ := [319,1343,3391,4415,6463,8511,9535,11583,12607,14655,15679,16703,19775,23871,24895,25919,27967,28991,31039,37183,39231,41279,43327,44351,45375,48447,49471,52543,53567,55615,57663,58687,59711,60735,61759,63807,65855,66879,68927,69951,71999,75071,78143,82239,85311,86335,88383,90431,91455,92479,93503,94527,96575,97599,100671,102719,104767,106815,108863,109887,110911,113983,115007,118079,119103,121151,123199,124223,125247,126271,127295,132415,135487,137535,139583,142655,143679,145727,146751,147775,150847,151871,153919,154943,155967,156991,158015,159039,160063,162111,163135,166207,168255,170303,172351,174399,175423,176447,179519,184639,186687,188735,190783,191807,192831,194879,196927,199999,201023,203071,205119,206143,208191,209215,211263,212287,213311,216383,217407,219455,220479,221503,222527,223551,224575,225599,227647,228671,231743,233791,235839,237887,240959,241983,245055,246079,249151,250175,252223,254271,255295,256319,257343,258367,260415,1407,5503,14719,17791,21887,25983,31103,32127,34175,40319,50559,54655,58751,62847,63871,64895,66943,71039,72063,80255,83327,87423,96639,99711,107903,114047,116095,120191,124287,128383,129407,130431,132479,136575,137599,145791,148863,152959,157055,162175,163199,165247,171391,173439,179583,181631,185727,189823,193919,194943,195967,198015,203135,214399,218495,222591,227711,228735,230783,236927,238975,245119,255359,261503,1439,2463,4511,5535,7583,8607,9631,12703,16799,17823,18847,20895,21919,23967,30111,32159,34207,36255,37279,38303,41375,42399,45471,46495,48543,50591]

theorem checked_centers : residues.all (fun r => (List.range 4).all (fun t => scan 176 (r+262144*t) 0 0))=true := by
  change (batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19).all _ = true
  simp only [List.all_append,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,Bool.and_true]

theorem residue_lower {n : ℕ} (h : n%262144 ∈ residues) : 319 ≤ n := by
  have all : residues.all (fun r => decide (319≤r)) = true := by decide +kernel
  have m := List.all_eq_true.mp all (n%262144) h
  have b : 319≤n%262144 := of_decide_eq_true m
  exact b.trans (Nat.mod_le ..)

theorem certificate_on_lifts {n : ℕ} (h : n%262144 ∈ residues)
    (small : n%(2^176)<1048576) :
    ∃ k, 0<k ∧ k≤176 ∧ 119*odds n k≤46*k := by
  let r := n%262144
  let y := n%(2^176)
  have ymod : y%262144 = r := Nat.mod_mod_of_dvd n (by decide +kernel)
  have d : y/262144 < 4 := by change n%(2^176)/262144 < 4; omega
  have all := List.all_eq_true.mp checked_centers r h
  have ok := List.all_eq_true.mp all (y/262144) (List.mem_range.mpr d)
  have rep : r+262144*(y/262144)=y := by rw [←ymod,Nat.mod_add_div]
  rw [rep] at ok
  obtain ⟨k,pos,bound,test⟩ := cylinder_test ok (n/2^176)
  have original : y+2^176*(n/2^176) = n := Nat.mod_add_div .. 
  rw [original] at test
  exact ⟨k,pos,bound,test⟩

theorem imbalance_descends {n k : ℕ} (hn : 319≤n) (hk : 0<k) (low : 119*odds n k≤46*k) :
    ∃ j≤k, f^[j] n < n := by
  by_contra! no
  have bound := frequency_obstruction hn hk no
  omega

theorem certified : H2 := by
  intro n _ _ r
  change n%262144 ∈ residues at r
  constructor
  · rintro ⟨k,hk,low⟩
    obtain ⟨j,_,hit⟩ := imbalance_descends (residue_lower r) hk low
    exact ⟨j,hit⟩
  · intro small
    obtain ⟨k,pos,_,bound⟩ := certificate_on_lifts r small
    exact ⟨k,pos,bound⟩

end OMA.R_opg_strange_series_R1_H2_R1_H4_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H4_R1_H2_R1_H1_R2.H2 := OMA.R_opg_strange_series_R1_H2_R1_H4_R1_H2_R1_H1_R2.certified
