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

/-- The discrepancy of the number of 1s is strictly below 3.48 for
every legal factor. Consequently equal-length factors differ in this
count by at most six. These auxiliary bounds are sufficient. -/
theorem middle_letter (t : ℝ) (ht : Plastic t) :
    (∀ w : W, Factor w → |(w.count 1:ℝ) - w.length*(t^2-t)| < 3.48) ∧
    (∀ u v : W, Factor u → Factor v → u.length = v.length →
      |(u.count 1:ℤ) - v.count 1| ≤ 6) := by
  sorry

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
  sorry

/-- The largest width at which one interval reading of the wire price
always determines the counts, given the original length. Equality works
because each bin is closed on the left and open on the right. -/
theorem price_resolution (t : ℝ) (ht : Plastic t) (n d : ℕ) (hd : 2 ≤ d)
    (h : ℝ) (pos : 0 < h) :
    Resolves t n d h ↔ h ≤ (t^n / t^8) * Real.logb 2 (d : ℝ) := by
  sorry

/-- There is a unique plastic root. For that root, width-one binary price bins
resolve all equal-length comparisons exactly from tick eight onward.
The worst case ranges over all lengths. Some lengths can be easier. -/
theorem eight_ticks :
    (∃! t : ℝ, Plastic t) ∧
    ∀ t : ℝ, Plastic t → ∀ n : ℕ, Resolves t n 2 1 ↔ 8 ≤ n := by
  sorry

end PadovanWire
