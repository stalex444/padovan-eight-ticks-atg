module
public import Mathlib

/-!
# Eight ticks for Padovan counts from ATG wire prices
Stephanie Alexander

A tick is one simultaneous substitution. The ATG weight of a wire
carrying an index of dimension d is its length times log₂ d. This
specializes the Euclidean price rule of OpenAI to two points on a line.
The word model, placement and quantizer are specified here. The external
tensor theorem itself is outside this formalization.

Palomar compares exactly these four statements. A bound on the number of 1s
yields a sharp price gap over equal-length factors of arbitrary length.
The gap sets the largest bin width valid at every offset. With the initial
0 assigned unit length, a binary wire and bins of width one, eight ticks
are necessary and sufficient for the uniform guarantee.
-/

@[expose] public section
noncomputable section
namespace PadovanWire

/-- Finite words on the alphabet 0, 1, 2. -/
abbrev W := List (Fin 3)

/-- Image of one symbol under the Padovan substitution. -/
def block (i : Fin 3) : W :=
  if i = 0 then [1] else if i = 1 then [2] else [0,1]

/-- Apply the substitution simultaneously to all letters in order. -/
def sub (w : W) : W := w.flatMap block

/-- The word after n ticks. Tick zero leaves the original word in place. -/
def run : ℕ → W → W
  | 0, w => w
  | n+1, w => sub (run n w)

/-- A contiguous factor of any iterate of the single letter 0, including
the empty factor. Two factors can come from different iterates. -/
def Factor (w : W) : Prop := ∃ k, w <:+: run k [0]

/-- Equality of the three letter counts (abelian equivalence). -/
def Match (u v : W) : Prop :=
  u.count 0 = v.count 0 ∧ u.count 1 = v.count 1 ∧ u.count 2 = v.count 2

/-- The plastic number is the real root greater than one of x³ = x + 1. -/
def Plastic (t : ℝ) : Prop := 1 < t ∧ t^3 = t + 1

/-- Right endpoint of contiguous tiles of lengths 1, t, t² starting at zero. -/
def endpoint (t : ℝ) (w : W) : ℝ :=
  w.count 0 + (w.count 1 : ℝ)*t + (w.count 2 : ℝ)*t^2

/-- Normalized price for one shared bit on the real line, from zero to
the endpoint of the actually substituted word. -/
def price (t : ℝ) (n : ℕ) (w : W) : ℝ := dist (0:ℝ) (endpoint t (run n w))

/-- ATG wire weight for one shared index of dimension d. The comparison
uses d ≥ 2, with log₂ 2 = 1 for a single bit. A zero span costs zero. -/
def charge (t : ℝ) (n d : ℕ) (w : W) : ℝ :=
  price t n w * Real.logb 2 (d : ℝ)

/-- For every half-open price interval of width h, all legal words of
the same original length whose prices are in it have the same counts.
Quantifying over the left endpoint covers every bin at every grid offset. -/
def Resolves (t : ℝ) (n d : ℕ) (h : ℝ) : Prop :=
  ∀ u v : W, Factor u → Factor v → u.length = v.length → ∀ a : ℝ,
    charge t n d u ∈ Set.Ico a (a+h) → charge t n d v ∈ Set.Ico a (a+h) → Match u v

namespace Proof
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {t : ℝ} {n k : ℕ} {u v w : W}

/-! ## Root estimates and the count recurrence -/

lemma unique_root : ∃! t : ℝ, Plastic t := by
  let f (x : ℝ) := x^3 - x - 1
  have g : (0:ℝ) ∈ Set.Icc (f 1) (f 2) := by norm_num [f]
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
    (show ContinuousOn f (Set.Icc 1 2) by unfold f; fun_prop) g
  unfold f at e
  have p : 1 < x := by
    have a := hx.1
    by_contra! b
    rw [show x = 1 by linarith] at e
    norm_num at e
  refine ⟨x,⟨p,by linarith⟩,?_⟩
  rintro y ⟨q,r⟩
  have w : (y-x)*(y^2+y*x+x^2-1) = 0 := by linear_combination r - e
  have l : 0 < y^2+y*x+x^2-1 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_right l.ne')

lemma boxes (h : Plastic t) :
    1.3247179572 < t ∧ t < 1.3247179573 ∧
    (1.3247179572:ℝ)^2 ≤ t^2 ∧ t^2 ≤ (1.3247179573:ℝ)^2 := by
  obtain ⟨p,e⟩ := h
  have a : 1.3247179572 < t := by
    by_contra! l
    nlinarith only [e,mul_nonneg (sub_nonneg.mpr l)
      (show 0 ≤ t^2+t*1.3247179572+1.3247179572^2-1 by nlinarith)]
  have b : t < 1.3247179573 := by
    by_contra! l
    nlinarith only [e,mul_nonneg (sub_nonneg.mpr l)
      (show 0 ≤ t^2+t*1.3247179573+1.3247179573^2-1 by nlinarith)]
  exact ⟨a,b,pow_le_pow_left₀ (by norm_num) a.le 2,pow_le_pow_left₀ (by linarith) b.le 2⟩

lemma len_eq (w : W) : w.length = w.count 0 + w.count 1 + w.count 2 := by
  induction w with
  | nil => simp
  | cons i w ih => fin_cases i <;> simp <;> omega

lemma counts (w : W) :
    (sub w).count 0 = w.count 2 ∧
    (sub w).count 1 = w.count 0 + w.count 2 ∧
    (sub w).count 2 = w.count 1 := by
  induction w with
  | nil => simp [sub]
  | cons i w ih =>
    unfold sub at *
    fin_cases i <;> simp [block,ih] <;> omega

/-! ## Absolute discrepancy over arbitrary factors -/

/-- Middle-letter frequency used to center the discrepancy. -/
def freq (t : ℝ) := t^2 - t
/-- Middle-letter discrepancy in the j-th iterate of the single 0. -/
def d (t : ℝ) : ℕ → ℝ
  | 0 => -freq t
  | 1 => 1-freq t
  | 2 => -freq t
  | n+3 => d t n + d t (n+1)

lemma step (t : ℝ) (n : ℕ) : d t (n+3) = d t n + d t (n+1) := by rw [d]

lemma ninth (h : Plastic t) (n : ℕ) :
    d t (n+9) = (5-3*t^2)*d t n + (4-3*t)*d t (n+1) := by
  have e := h.2
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [d,freq];linear_combination -3*t*e
    | 1 => norm_num [d,freq];linear_combination -3*t*e
    | 2 => norm_num [d,freq];linear_combination -3*(t+1)*e
    | k+3 =>
      have a := ih k (by omega)
      have b := ih (k+1) (by omega)
      rw [show k+3+9=k+9+3 by omega, step t (k+9),show k+9+1=k+1+9 by omega,a,b,
        step t k,show k+3+1=k+1+3 by omega,step t (k+1)]
      ring

/-- Finite sum bounding errors from incomplete substitutions. -/
def budget (t : ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, |d t j|

lemma base_sum (h : Plastic t) : budget t 9 < 2.45 := by
  obtain ⟨a,b,c,r⟩ := boxes h
  have f : 0.43015 < freq t ∧ freq t < 0.43017 := by
    unfold freq
    constructor <;> linarith
  have e0 : |d t 0| < 0.431 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  have e1 : |d t 1| < 0.570 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  have e2 : |d t 2| < 0.431 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  have e3 : |d t 3| < 0.140 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  have e4 : |d t 4| < 0.140 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  have e5 : |d t 5| < 0.291 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  have e6 : |d t 6| < 0.280 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  have e7 : |d t 7| < 0.151 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  have e8 : |d t 8| < 0.012 := by
    rw [abs_lt]; norm_num [d]; constructor <;> linarith only [f.1,f.2]
  unfold budget
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  linarith only [e0,e1,e2,e3,e4,e5,e6,e7,e8]

lemma decay (h : Plastic t) (j : ℕ) :
    |d t (j+9)| ≤ 0.265*|d t j| + 0.026*|d t (j+1)| := by
  obtain ⟨a,b,c,r⟩ := boxes h
  have p : |5-3*t^2| ≤ 0.265 := by rw [abs_le];constructor <;> linarith
  have q : |4-3*t| ≤ 0.026 := by rw [abs_le];constructor <;> linarith
  rw [ninth h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right p (abs_nonneg _))
    (mul_le_mul_of_nonneg_right q (abs_nonneg _))

lemma block_sum (h : Plastic t) (n : ℕ) :
    budget t (9+n) ≤ budget t 9 + (0.265*budget t n + 0.026*budget t (n+1)) := by
  unfold budget
  rw [Finset.sum_range_add]
  apply add_le_add le_rfl
  have r : (∑ j ∈ Finset.range n, |d t (j+1)|) ≤ ∑ j ∈ Finset.range (n+1), |d t j| := by
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (abs_nonneg _)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 0.026)))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [Nat.add_comm 9 j]; exact decay h j

theorem budget_bound (h : Plastic t) (k : ℕ) : budget t k < 3.48 := by
  have a := base_sum h
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ 9
    · have p : budget t k ≤ budget t 9 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono small) (by intros; exact abs_nonneg _)
      linarith
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
      linarith only [a,block_sum h n,ih n (by omega),ih (n+1) (by omega)]

/-- Add the contribution of each letter after n more substitutions. -/
def weight (t : ℝ) (n : ℕ) (w : W) :=
  w.count 0 * d t n + w.count 1 * d t (n+1) + w.count 2 * d t (n+2)
lemma append (t : ℝ) (n : ℕ) (u v : W) :
    weight t n (u++v) = weight t n u + weight t n v := by
  simp only [weight,List.count_append,Nat.cast_add];ring
lemma advance (t : ℝ) (n : ℕ) (u : W) :
    weight t n (sub u) = weight t (n+1) u := by
  simp only [weight,(counts u).1,(counts u).2.1,(counts u).2.2,Nat.cast_add,
    show n+1+2=n+3 by omega,step t n]
  ring

/-- Residue of a cut inside a substitution image. -/
def EndBit (w : W) := w=[] ∨ w=[0]
lemma trim (hp : u <+: sub v) :
    ∃ a b : W, a <+: v ∧ EndBit b ∧ u = sub a ++ b := by
  induction v generalizing u with
  | nil =>
    simp [sub] at hp
    exact ⟨[],[],List.nil_prefix,Or.inl rfl,by simp [hp,sub]⟩
  | cons i v ih =>
    change u <+: block i ++ sub v at hp
    by_cases l : u.length < (block i).length
    · refine ⟨[],u,List.nil_prefix,?_,by simp [sub]⟩
      have p := List.prefix_of_prefix_length_le hp (List.prefix_append _ _) l.le
      have e := List.prefix_iff_eq_take.mp p
      rw [e]
      unfold EndBit
      fin_cases i
      · have z : u.length=0 := by have r : u.length < 1 := l;omega
        simp [z]
      · have z : u.length=0 := by have r : u.length < 1 := l;omega
        simp [z]
      · have z : u.length < 2 := l
        interval_cases u.length <;> simp [block]
    · have a := List.prefix_of_prefix_length_le (List.prefix_append _ _) hp (le_of_not_gt l)
      obtain ⟨b,rfl⟩ := a
      obtain ⟨x,y,r,s,f⟩ := ih ((List.prefix_append_right_inj _).mp hp)
      exact ⟨i::x,y,List.cons_prefix_cons.mpr ⟨rfl,r⟩,s,by simp [f,sub]⟩

lemma bit_bound (t : ℝ) (n : ℕ) (p : EndBit u) (q : EndBit v) :
    |weight t n u - weight t n v| ≤ |d t n| := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> simp [weight,abs_nonneg]

lemma prefix_pair (t : ℝ) (k n : ℕ) (p : u <+: run k [0]) (q : v <+: run k [0]) :
    |weight t n u - weight t n v| ≤ ∑ j ∈ Finset.range (k+1), |d t (n+j)| := by
  induction k generalizing n u v with
  | zero =>
    have step {x : W} (a : x <+: run 0 [0]) : EndBit x := by
      change x <+: [0] at a
      have l : x.length ≤ 1 := a.length_le
      rw [List.prefix_iff_eq_take.mp a]
      unfold EndBit
      interval_cases x.length <;> simp
    simpa using bit_bound t n (step p) (step q)
  | succ k ih =>
    rw [run] at p q
    obtain ⟨a,b,i,j,rfl⟩ := trim p
    obtain ⟨x,y,r,s,rfl⟩ := trim q
    rw [append,append,advance,advance,add_sub_add_comm,Finset.sum_range_succ',Nat.add_zero]
    have sum : (∑ j ∈ Finset.range (k+1), |d t (n+(j+1))|) =
        ∑ j ∈ Finset.range (k+1), |d t (n+1+j)| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show n+(j+1)=n+1+j by omega]
    rw [sum]
    exact (abs_add_le _ _).trans (add_le_add (ih (n+1) i r) (bit_bound t n j s))

theorem discrepancy (h : Plastic t) (hw : Factor w) :
    |(w.count 1:ℝ) - w.length*freq t| < 3.48 := by
  obtain ⟨k,p,b,e⟩ := hw
  have a : p ++ w <+: run k [0] := ⟨b,by simpa [List.append_assoc] using e⟩
  have q : p <+: run k [0] := (List.prefix_append _ _).trans a
  have r := prefix_pair t k 0 a q
  rw [append,add_sub_cancel_left] at r
  simp only [Nat.zero_add] at r
  have g : (w.count 1:ℝ) - w.length*freq t = weight t 0 w := by
    rw [len_eq w];simp only [weight,d,Nat.cast_add];ring
  rw [g]
  exact r.trans_lt (budget_bound h (k+1))

theorem balance (h : Plastic t) (a : Factor u) (b : Factor v)
    (e : u.length = v.length) : |(u.count 1:ℤ)-v.count 1| ≤ 6 := by
  have p := abs_lt.mp (discrepancy h a)
  have q := abs_lt.mp (discrepancy h b)
  rw [e] at p
  have l : |(u.count 1:ℝ)-v.count 1| < 7 := by rw [abs_lt];constructor <;> linarith
  have g : |(u.count 1:ℤ)-v.count 1| < 7 := by exact_mod_cast l
  omega

/-! ## Separation in the count lattice -/

lemma lattice_gap (h : Plastic t) (b c : ℤ)
    (lo : -6 ≤ b) (cp : 0 ≤ c) (ne : ¬ (b = 0 ∧ c = 0)) :
    t-1 ≤ |(b:ℝ) + (t+1)*c| := by
  have p := h.1
  have q : t < 4/3 := by
    have r := (boxes h).2.1
    linarith
  by_contra! e
  obtain ⟨l,r⟩ := abs_lt.mp e
  rcases (show c=0 ∨ c=1 ∨ c=2 ∨ 3 ≤ c by omega) with rfl|rfl|rfl|u
  · norm_num at l r
    have a : (-1:ℤ) < b := by exact_mod_cast (by linarith : (-1:ℝ) < b)
    have d : b < (1:ℤ) := by exact_mod_cast (by linarith : (b:ℝ) < 1)
    omega
  · norm_num at l r
    have a : (-3:ℤ) < b := by exact_mod_cast (by linarith : (-3:ℝ) < b)
    have d : b < (-2:ℤ) := by exact_mod_cast (by linarith : (b:ℝ) < -2)
    omega
  · norm_num at l r
    have a : (-5:ℤ) < b := by exact_mod_cast (by linarith : (-5:ℝ) < b)
    have d : b < (-4:ℤ) := by exact_mod_cast (by linarith : (b:ℝ) < -4)
    omega
  · have a : (3:ℝ) ≤ c := by exact_mod_cast u
    have b' : (-6:ℝ) ≤ b := by exact_mod_cast lo
    linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ t+1 by linarith)]

lemma one_way (h : Plastic t) (a : Factor u) (b : Factor v)
    (e : u.length=v.length) (p : ¬ Match u v) (l : v.count 2 ≤ u.count 2) :
    (t-1)^2 ≤ |endpoint t u - endpoint t v| := by
  have d := (abs_le.mp (balance h a b e)).1
  have r : ¬ ((u.count 1:ℤ)-v.count 1=0 ∧ (u.count 2:ℤ)-v.count 2=0) := by
    have s := len_eq u
    have f := len_eq v
    unfold Match at p
    omega
  have g := lattice_gap h _ _ d (by omega) r
  have ht := h.1
  have w : endpoint t u - endpoint t v = (t-1) *
      (↑((u.count 1:ℤ)-v.count 1) + (t+1)*↑((u.count 2:ℤ)-v.count 2)) := by
    have s : (u.count 0:ℝ) + u.count 1 + u.count 2 = (v.count 0:ℝ) + v.count 1 + v.count 2 := by
      exact_mod_cast (len_eq u).symm.trans (e.trans (len_eq v))
    unfold endpoint
    push_cast
    linear_combination s
  rw [w,abs_mul,abs_of_pos (sub_pos.mpr ht),sq]
  exact mul_le_mul_of_nonneg_left g (sub_nonneg.mpr ht.le)

/-! ## Computing the normalized price on the actual iterate -/

lemma scale (h : Plastic t) (w : W) : endpoint t (sub w) = t * endpoint t w := by
  simp only [endpoint,(counts w).1,(counts w).2.1,(counts w).2.2,Nat.cast_add]
  linear_combination -(w.count 2 : ℝ)*h.2

lemma price_eq (h : Plastic t) (n : ℕ) (w : W) :
    price t n w = t^n * endpoint t w := by
  have pos : 0 < t := lt_trans zero_lt_one h.1
  have a : 0 ≤ endpoint t (run n w) := by unfold endpoint; positivity
  rw [price,dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg a]
  clear a
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run,scale h,ih,pow_succ',mul_assoc]

lemma unit (h : Plastic t) : t^8*(t-1)^2=1 := by
  have p : t^4*(t-1)=1 := by linear_combination (t^2-t+1)*h.2
  rw [show (8:ℕ)=4*2 by decide,pow_mul,← mul_pow,p,one_pow]

lemma ratio (h : Plastic t) (n : ℕ) : t^n / t^8 = t^n*(t-1)^2 := by
  have ht : 0 < t := lt_trans zero_lt_one h.1
  apply (div_eq_iff (by positivity : t^8 ≠ 0)).mpr
  rw [mul_assoc,mul_comm ((t-1)^2),unit h,mul_one]

lemma price_lower (h : Plastic t) (n : ℕ) (a : Factor u) (b : Factor v)
    (e : u.length=v.length) (p : ¬ Match u v) :
    t^n / t^8 ≤ |price t n u - price t n v| := by
  have ht : 0 < t := lt_trans zero_lt_one h.1
  rw [price_eq h,price_eq h,← mul_sub,abs_mul,abs_of_pos (pow_pos ht n),ratio h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (v.count 2) (u.count 2) with l|l
  · exact one_way h a b e p l
  · rw [abs_sub_comm]
    exact one_way h b a e.symm (by unfold Match at *;omega) l

/-- No translated half-open interval of width h contains both readings
exactly when their separation is at least h. -/
lemma cells (x y h : ℝ) (hp : 0 < h) :
    (∀ a, x ∈ Set.Ico a (a+h) → y ∉ Set.Ico a (a+h)) ↔ h ≤ |x-y| := by
  constructor
  · intro g
    by_contra! u
    obtain ⟨l,r⟩ := abs_lt.mp u
    rcases le_total x y with p|p
    · exact g x ⟨le_rfl,by linarith⟩ ⟨p,by linarith⟩
    · exact g y ⟨p,by linarith⟩ ⟨le_rfl,by linarith⟩
  · rintro g a ⟨b,c⟩ ⟨d,e⟩
    exact (not_lt.mpr g) (abs_lt.mpr ⟨by linarith,by linarith⟩)

end Proof
open Proof

/-- The discrepancy of the number of 1s is strictly below 3.48 for
every legal factor. Consequently equal-length factors differ in this
count by at most six. These auxiliary bounds are sufficient. -/
theorem middle_letter (t : ℝ) (ht : Plastic t) :
    (∀ w : W, Factor w → |(w.count 1:ℝ) - w.length*(t^2-t)| < 3.48) ∧
    (∀ u v : W, Factor u → Factor v → u.length = v.length →
      |(u.count 1:ℤ) - v.count 1| ≤ 6) := by
  exact ⟨fun _ a => discrepancy ht a, fun _ _ a b e => balance ht a b e⟩

/-- The sharp absolute binary price gap, with an attaining pair at every tick.
The two fixed witnesses are legal, of equal length and have different counts. -/
theorem exact_gap (t : ℝ) (ht : Plastic t) (n : ℕ) :
    (∀ w : W, price t n w = t^n * endpoint t w) ∧
    (∀ u v : W, Factor u → Factor v → u.length = v.length → ¬ Match u v →
      t^n / t^8 ≤ |price t n u - price t n v|) ∧
    (let u : W := [2,2,0,1]
     let v : W := [1,1,2,1]
     Factor u ∧ Factor v ∧ u.length = v.length ∧ ¬ Match u v ∧
       price t n u - price t n v = t^n / t^8) := by
  refine ⟨price_eq ht n,fun _ _ a b e p => price_lower ht n a b e p,?_⟩
  dsimp only
  have a : Factor [2,2,0,1] := ⟨9,[0,1,1,2,1],[],by decide⟩
  have b : Factor [1,1,2,1] := ⟨9,[0],[2,2,0,1],by decide⟩
  refine ⟨a,b,by decide,by unfold Match;decide,?_⟩
  rw [price_eq ht,price_eq ht,ratio ht]
  norm_num [endpoint]
  ring

/-- The largest width at which one interval reading of the wire price
always determines the counts, given the original length. Equality works
because each bin is closed on the left and open on the right. -/
theorem price_resolution (t : ℝ) (ht : Plastic t) (n d : ℕ) (hd : 2 ≤ d)
    (h : ℝ) (pos : 0 < h) :
    Resolves t n d h ↔ h ≤ (t^n / t^8) * Real.logb 2 (d : ℝ) := by
  have ld : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  constructor
  · intro r
    obtain ⟨_,_,a,b,e,p,wit⟩ := exact_gap t ht n
    have g := (cells _ _ h pos).mp
      (fun x y z => p (r _ _ a b e x y z))
    have ht' : 0 < t := lt_trans zero_lt_one ht.1
    rw [charge,charge,← sub_mul,wit,abs_of_pos (by positivity)] at g
    exact g
  · intro r u v a b e x y z
    by_contra p
    apply (cells (charge t n d u) (charge t n d v) h pos).mpr _ x y z
    rw [charge,charge,← sub_mul,abs_mul,abs_of_pos ld]
    exact r.trans (mul_le_mul_of_nonneg_right (price_lower ht n a b e p) ld.le)

/-- There is a unique plastic root. For that root, width-one binary price bins
resolve all equal-length comparisons exactly from tick eight onward.
The worst case ranges over all lengths. Some lengths can be easier. -/
theorem eight_ticks :
    (∃! t : ℝ, Plastic t) ∧
    ∀ t : ℝ, Plastic t → ∀ n : ℕ, Resolves t n 2 1 ↔ 8 ≤ n := by
  refine ⟨unique_root,?_⟩
  intro t ht n
  have p : 0 < t := lt_trans zero_lt_one ht.1
  rw [price_resolution t ht n 2 (by decide) 1 zero_lt_one, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,le_div_iff₀ (pow_pos p 8),one_mul,
    pow_le_pow_iff_right₀ ht.1]

end PadovanWire
