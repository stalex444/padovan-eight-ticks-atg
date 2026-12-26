# Eight ticks for Padovan counts from ATG wire prices

Stephanie Alexander

**Eight substitutions suffice to recover the three letter counts of a Padovan block of any known length from a single unit-width reading of a binary wire price.** Seven can fail even for a block of length four.

[Read the four-page proof](paper/Padovan_Eight_Ticks_ATG.pdf) · [Lean statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Verification](verification/README.md)

## The example that makes eight necessary

Starting with `0`, apply the substitution $S(0)=1,\ S(1)=2,\ S(2)=01$ simultaneously. Both `1121` and `2201` occur in $S^9(0)=$ `011212201`. Their respective counts of the three letters are $(0,3,1)$ and $(1,1,2)$. Apply the same number of further substitutions to each block and measure its total tile length in the units below.

| Tick | Price of `1121` | Price of `2201` | Exact gap | Unit bins with origin zero |
| ---: | ---: | ---: | ---: | :--- |
| 7 | 41.015 | 41.770 | $1/\rho$ | Both in $[41,42)$ |
| 8 | 54.334 | 55.334 | $1$ | Bins 54 and 55 |

The displayed prices are rounded to three decimals. The proof shows that this same pair attains the smallest possible separation **over all original lengths** at every tick. [Reproduce these examples](examples/thresholds.py) with rational arithmetic.

## What is measured

A legal block is a contiguous factor of $S^k(0)$ for some $k\ge 0$, including the empty factor. Blocks being compared may come from different iterates. Write $(a,b,c)$ for the counts of $0,1,2$ in the original block $w$, respectively. Let $\rho>1$ satisfy $\rho^3=\rho+1$. Place the tiles in order from zero, giving the three letters lengths $1,\rho,\rho^2$. One tick applies $S$ once. Tick zero is the original block.

Arithmetic tensor geometry (ATG) prices a shared index of dimension $d$ at two sites by their Euclidean distance times $\log_2 d$ [1, 2]. Here the sites are zero and the right endpoint of the substituted block on the real line. Write $L_n(w)$ for the distance after $n$ ticks and $P_{n,d}(w)=L_n(w)\log_2 d$ for its price. Coincident endpoints have zero cost. One binary index gives $d=2$.

A reading specifies a half-open price interval $[x,x+h)$ with known width $h>0$. It resolves counts uniformly if **every** two legal blocks of the same original length whose prices fall in that interval have identical counts, for **every** real $x$. This covers all bins at all grid offsets. The observer knows the original length, tick, scale, dimension and grid.

## Middle-letter bound

`PadovanWire.middle_letter` proves that every legal block satisfies

$$
\left|b-|w|(\rho^2-\rho)\right| < 3.48.
$$

At equal original length the two counts of `1` therefore differ by at most six. These estimates suffice for the proof. We make no optimality claim for them.

To see why the bound is independent of length, center the count of `1` as above and let $e_j$ be its signed discrepancy on $S^j(0)$. Comparing the prefixes at the two ends of a factor leaves at most one unmatched partial image per level, always a `0`. Its contribution has magnitude at most $|e_j|$ after $j$ more ticks. The recurrence $e_{j+3}=e_j+e_{j+1}$ and the cubic give

$$
e_{j+9}=(5-3\rho^2)e_j+(4-3\rho)e_{j+1}.
$$

The first nine absolute discrepancies sum to less than $2.45$. The two coefficient magnitudes are below $0.265$ and $0.026$. Since $2.45+0.291\cdot3.48<3.48$, induction bounds every finite partial sum of the absolute discrepancies by $3.48$.

## Sharp gap

`PadovanWire.exact_gap` proves $L_n(w)=\rho^n(a+b\rho+c\rho^2)$ for every word. Among legal pairs of equal original length with different counts, the minimum absolute difference in binary prices at tick $n$ is

$$
\Delta_n=\rho^n(\rho-1)^2=\frac{\rho^n}{\rho^8}.
$$

Indeed substitution sends $(a,b,c)$ to $(c,a+c,b)$ and multiplies length by $\rho$. Write $B,C$ for the signed differences in $b,c$ and interchange the blocks if needed so that $C\ge 0$. The initial length difference factors as $(\rho-1)(B+(\rho+1)C)$. Given $|B|\le 6$, the cases $C=0,1,2$ and $C\ge3$ exclude a nonzero gap below $(\rho-1)^2$ (see page 3 of the paper). The pair `2201` minus `1121` has $(B,C)=(-2,1)$ and attains equality. The cubic gives $\rho^4(\rho-1)=1$, which accounts for the exponent eight.

## ATG price resolution

`PadovanWire.price_resolution` proves for every integer $d\ge 2$, every tick $n\ge0$ and every real width $h>0$ that

$$
\text{all offsets resolve counts}\quad\Longleftrightarrow\quad
h\le\frac{\rho^n}{\rho^8}\log_2 d.
$$

ATG supplies the factor $\log_2 d$. The Padovan language supplies the exact spacing. At equality a half-open interval cannot contain both endpoints. For any larger width an interval beginning at the lower witness price contains both witnesses. Thus a failure means that **some** grid offset permits a collision.

## Eight ticks

`PadovanWire.eight_ticks` proves existence and uniqueness of the real root greater than one and, for that root, the equivalence

$$
\text{all offsets resolve counts for }d=2,\ h=1
\quad\Longleftrightarrow\quad n\ge8.
$$

The unit is the initial length of `0`. Individual lengths may need fewer ticks. For width one, the more general price formula gives the following consequences.

| Shared index dimension | Price multiplier | First uniform tick |
| ---: | ---: | ---: |
| 2 | 1 | 8 |
| 4 | 2 | 6 |
| 8 | 3 | 5 |
| 16 | 4 | 4 |

## Scope and related work

The observable recovers the count vector, also called the Parikh vector. For example, `01` and `10` have the same counts and price whenever compared as words. The display may use arbitrarily large bin numbers. A binary wire does not limit the display to one bit. The theorem assumes exact bin membership and gives no bound for added measurement noise. The placement, language and observation rule are assumptions of this model. The Lean development defines the two-site price explicitly and does not derive the general tensor price theorem or a selection of the Padovan substitution by ATG.

The tiling model occurs in [3]. Work on balance [4] addresses the spread of letter counts, while additive complexity [5] counts distinct sums at each length. The question here is quantitative. How far apart must two distinct projected counts be, uniformly across lengths? A bound on one coordinate and an attaining pair give the **exact** spacing.

The argument develops Stephanie Alexander's earlier work on uniform Padovan resolution. The [previous three-site project](https://github.com/stalex444/padovan-atg-wire-prices) studies ordered sums and rounding to a later word length. This paper uses two sites and recovers the original counts. The two waiting times answer different questions.

## Sources

1. OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L175-L191), 11 December 2026. Introductory wire weight.
2. OpenAI, [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L47), 24 November 2026. Theorem 1.1.
3. M. Baake and U. Grimm, [Diffraction of a model set with complex windows](https://arxiv.org/abs/1904.08285), 2019, pp. 1–2.
4. B. Adamczewski, [Balances for fixed points of primitive substitutions](https://doi.org/10.1016/S0304-3975%2803%2900092-6), *Theoretical Computer Science* 307 (2003), 47–75, Theorem 13.
5. G. Banero, [On additive complexity of infinite words](https://arxiv.org/abs/1209.4691), 2012, introduction.

## Reproduction and credits

```sh
lake exe cache get
lake build
lake env leanchecker Solution
python3 examples/thresholds.py
```

Both Lean modules import Mathlib independently. Only the four targets in `Challenge.lean` contain intentional placeholders. See the [verification notes](verification/README.md) for dependency pins, the local comparison and its limits. The [metadata](formalization.yaml) lists the source relationships and maps the four sections to the checked declarations.

Stephanie Alexander directed the research. OpenAI Codex (GPT-6) assisted with the argument, Lean development, tests, paper and submission materials. No independent human review is claimed.

[MIT license](LICENSE)
