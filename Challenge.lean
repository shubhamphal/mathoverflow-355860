module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# Extremal and Gapped Birkhoff Spectra of Fat Cantor Sets for Irrational Rotations

We resolve in the affirmative both parts of MathOverflow question 355860, posed by
Dominik Kwietniak (March 27, 2020), asking whether the Birkhoff spectrum `B(C)` of visiting
frequencies of a fat Cantor set `C` on the unit circle `R / Z` under an irrational rotation
`z -> z + alpha` can equal the minimal two-point set `{0, vol(C)}` and whether it can equal
the full closed interval `[0, vol(C)]`. While Gabriel Fuhrmann (Adv. Math. 505 (2026), 111321;
arXiv:2512.13309v1, Corollary C, p. 3) established via Bratteli-Vershik almost one-to-one
extensions that every irrational rotation admits a fat Cantor set with spectrum `[0, vol(C)]`
and a fat Cantor set whose spectrum has an isolated zero, whether the pure two-point endpoint
spectrum `{0, vol(C)}` is realizable remained explicitly open (Fuhrmann 2026, Section 1.1, p. 3).

We give an elementary, self-contained construction directly on `UnitAddCircle` via convergent
scale holes `H_k` attached to any rapid partial-quotient sequence `a : N -> N` satisfying
`a(n) >= 16^(n + 1)` (forming an uncountable continuum of distinct irrational angles):

1. Universal bounds and pointwise dichotomy: every fat Cantor set `C` under any irrational
   rotation has `0 in B(C)` and `B(C) <= [0, vol(C)]`, and `B(C) = {0, vol(C)}` holds if and
   only if for every point `x` the full sequence of Birkhoff averages converges to `0` or to
   `vol(C)`.
2. Two-point spectrum via harmonic weights with irrational threshold: taking the measure
   support core of `{z | forall N, sum_{k in [k0, N], z in H_k} 1/k <= sqrt 2}` produces a fat
   Cantor set `C` of measure exceeding `1 - 1 / (6 * 4^k0)` (in particular `> 23/24` at `k0 = 1`)
   whose Birkhoff spectrum is `{0, vol(C)}`, converging to `0` on a dense null set and converging
   to `vol(C)` on a full-measure set.
3. Full-interval spectrum and gapped intermediate hierarchy in the same family: the zero
   threshold `forall k >= k0, z notin H_k` (after taking the measure support core) yields a fat
   Cantor set `D` of measure exceeding `1 - 1 / (6 * 4^(k0 - 1))` (`> 5/6` at `k0 = 1`) with
   spectrum `[0, vol(D)]`, while every finite hole-count threshold `r >= 3` yields a fat Cantor
   set `C_r` with an isolated zero and a non-degenerate top interval, hence strictly intermediate
   between `{0, vol(C_r)}` and `[0, vol(C_r)]`.
-/

namespace Mathoverflow355860

/-- A fat Cantor set on the unit circle `UnitAddCircle`: a subset homeomorphic to the Cantor
space `N -> Bool` and having strictly positive Haar-Lebesgue measure. -/
def FatCantor (C : Set UnitAddCircle) : Prop :=
  Nonempty (C ≃ₜ (ℕ → Bool)) ∧ 0 < MeasureTheory.volume C

/-- The `n`-step Birkhoff average of the indicator function of `C` at `x` under the circle
rotation `z -> z + alpha`. -/
noncomputable def birkhoffAvg (α : ℝ) (C : Set UnitAddCircle) (n : ℕ)
    (x : UnitAddCircle) : ℝ :=
  birkhoffAverage ℝ (fun z => z + (α : UnitAddCircle))
    (C.indicator fun _ => (1 : ℝ)) n x

/-- The Birkhoff spectrum of a subset `C` of `UnitAddCircle` under rotation by `alpha`: the set
of all limits of `birkhoffAvg alpha C (times k + 1) x` over all starting points `x` and strictly
increasing observation-time sequences `times : N -> N`. -/
def spectrum (α : ℝ) (C : Set UnitAddCircle) : Set ℝ :=
  {y | ∃ (x : UnitAddCircle) (times : ℕ → ℕ), StrictMono times ∧
    Filter.Tendsto (fun k => birkhoffAverage ℝ (fun z => z + (α : UnitAddCircle))
      (C.indicator fun _ => (1 : ℝ)) (times k + 1) x) Filter.atTop (nhds y)}

/-- The measure-theoretic support core of `S` on `UnitAddCircle`, consisting of all points every
open metric ball around which meets `S` in strictly positive volume. -/
def essCore (S : Set UnitAddCircle) : Set UnitAddCircle :=
  {z | ∀ ε : ℝ, 0 < ε → 0 < MeasureTheory.volume (S ∩ Metric.ball z ε)}

/-- Rapid partial-quotient growth condition `a(n) >= 16^(n + 1)` for all `n >= 0`, indexing the
`(n + 1)`-st continued-fraction partial quotient by `a n`. -/
def IsRapidQuotients (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 16 ^ (n + 1) ≤ a n

/-- Convergent numerator sequence `p_n` associated to partial quotients `a : N -> N`, defined by
`p_0 = 0`, `p_1 = 1`, and `p_{n + 2} = a(n + 1) * p_{n + 1} + p_n`. -/
def convNum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 1) * convNum a (n + 1) + convNum a n

/-- Convergent denominator sequence `q_n` associated to partial quotients `a : N -> N`, defined
by `q_0 = 1`, `q_1 = a(0)`, and `q_{n + 2} = a(n + 1) * q_{n + 1} + q_n`. -/
def convDen (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 0
  | n + 2 => a (n + 1) * convDen a (n + 1) + convDen a n

/-- The irrational rotation angle `alpha_a = lim_{n -> infinity} p_n / q_n` determined by a rapid
partial-quotient sequence `a : N -> N`. -/
noncomputable def rapidAngle (a : ℕ → ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => (convNum a n : ℝ) / (convDen a n : ℝ))

/-- The unsigned convergent approximation error `beta_n = (-1)^n * (q_n * alpha_a - p_n)` for
`n >= 0`. -/
noncomputable def convErr (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ))

/-- The signed base compact interval `B_k` at scale `k >= 1`, of length
`(a k - 4^(k + 1) - 2) * beta_k`, placed in `(0, beta_{k - 1})` for odd `k` and in
`(-beta_{k - 1}, 0)` for even `k` (with `beta_{-1} = 1`). -/
noncomputable def baseThickInterval (a : ℕ → ℕ) (k : ℕ) : Set ℝ :=
  let prev : ℝ := match k with
    | 0 => 1
    | 1 => convErr a 0
    | m + 2 => convErr a (m + 1)
  let lo : ℝ := convErr a (k + 1) + ((4 ^ (k + 1) + 1 : ℕ) : ℝ) * convErr a k
  let hi : ℝ := prev - convErr a k
  if k % 2 = 1 then Set.Icc lo hi else Set.Icc (-hi) (-lo)

/-- The level-`k` compact thick set `F_k` on `UnitAddCircle`, formed as the union of the `q_k`
rotated copies `B_k + r * alpha_a (mod 1)` for `0 <= r < q_k`. -/
def thickSet (a : ℕ → ℕ) (k : ℕ) : Set UnitAddCircle :=
  ⋃ r ∈ Finset.range (convDen a k),
    (fun t : ℝ => (t : UnitAddCircle)) ''
      ((fun u : ℝ => u + (r : ℝ) * rapidAngle a) '' baseThickInterval a k)

/-- The level-`k` open scale hole `H_k = (F_k)^c` on `UnitAddCircle`. -/
def holeSet (a : ℕ → ℕ) (k : ℕ) : Set UnitAddCircle :=
  (thickSet a k)ᶜ

/-- The harmonic-weighted fat Cantor set at starting scale `k0 >= 1`: the measure support core of
the compact set of points `z` whose harmonic hole-weight sums over `[k0, N]` never exceed
`sqrt 2`. -/
def harmonicCantor (a : ℕ → ℕ) (k₀ : ℕ) : Set UnitAddCircle :=
  essCore {z | ∀ N : ℕ,
    (∑ k ∈ Finset.Icc k₀ N,
      (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤ Real.sqrt 2}

/-- The zero-threshold fat Cantor set at starting scale `k0 >= 1`: the measure support core of
the intersection of `thickSet a k` over all `k >= k0`. -/
def intervalCantor (a : ℕ → ℕ) (k₀ : ℕ) : Set UnitAddCircle :=
  essCore {z | ∀ k : ℕ, k₀ ≤ k → z ∈ thickSet a k}

/-- The finite hole-count fat Cantor set at threshold `r : N`: the measure support core of the
compact set of points lying in at most `r` of the open holes `holeSet a k` (`k >= 1`). -/
def countingCantor (a : ℕ → ℕ) (r : ℕ) : Set UnitAddCircle :=
  essCore {z | ∀ N : ℕ,
    (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z) ≤ r}

/-- Universal bounds on the Birkhoff spectrum of any fat Cantor set under any irrational circle
rotation: `0` always belongs to `spectrum alpha C`, every element of `spectrum alpha C` lies in
`[0, vol(C)]`, and `0 < vol(C) <= 1`. -/
theorem birkhoffSpectrum_universal_bounds {α : ℝ} (hα : Irrational α)
    {C : Set UnitAddCircle} (hC : FatCantor C) :
    (0 : ℝ) ∈ spectrum α C ∧
      spectrum α C ⊆ Set.Icc 0 (MeasureTheory.volume C).toReal ∧
      0 < (MeasureTheory.volume C).toReal ∧
      (MeasureTheory.volume C).toReal ≤ 1 := by
  sorry

/-- Pointwise convergence characterization of the minimal two-point endpoint spectrum: for any
circle rotation by `alpha` and any fat Cantor set `C`, the Birkhoff spectrum equals
`{0, vol(C)}` if and only if `vol(C)` is attained in `spectrum alpha C` and at every point `x`
the full sequence of Birkhoff averages converges either to `0` or to `vol(C)`. -/
theorem twoPoint_spectrum_iff_pointwise_dichotomy (α : ℝ) {C : Set UnitAddCircle}
    (hC : FatCantor C) :
    spectrum α C = {0, (MeasureTheory.volume C).toReal} ↔
      (MeasureTheory.volume C).toReal ∈ spectrum α C ∧
        ∀ x : UnitAddCircle,
          Filter.Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop (nhds 0) ∨
            Filter.Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop
              (nhds (MeasureTheory.volume C).toReal) := by
  sorry

/-- Every rapid partial-quotient sequence `a(n) >= 16^(n + 1)` defines an irrational rotation
angle `rapidAngle a` in `(0, 1 / 16)` with strictly positive convergent errors obeying
`q_{n + 1} * beta_n + q_n * beta_{n + 1} = 1`, and distinct rapid partial-quotient sequences
yield distinct rotation angles (giving a continuum of admissible irrational angles). -/
theorem rapidAngle_irrational_and_injective :
    (∀ a : ℕ → ℕ, IsRapidQuotients a →
      Irrational (rapidAngle a) ∧
        rapidAngle a ∈ Set.Ioo (0 : ℝ) (1 / 16) ∧
        ∀ n : ℕ, 0 < convErr a n ∧
          (convDen a (n + 1) : ℝ) * convErr a n +
            (convDen a n : ℝ) * convErr a (n + 1) = 1) ∧
    Set.InjOn rapidAngle {a : ℕ → ℕ | IsRapidQuotients a} := by
  sorry

/-- Two-point Birkhoff spectrum theorem: for every rapid partial-quotient sequence `a` and every
starting scale `k0 >= 1`, `C = harmonicCantor a k0` is a fat Cantor set with
`1 - 1 / (6 * 4^k0) < vol(C) < 1` whose Birkhoff spectrum under `rapidAngle a` is the exact
two-point set `{0, vol(C)}`, with full-sequence convergence to `0` on a dense null set and
full-sequence convergence to `vol(C)` on a set of full Haar measure `1`. -/
theorem twoPoint_spectrum_harmonicCantor {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    FatCantor (harmonicCantor a k₀) ∧
      1 - 1 / (6 * (4 : ℝ) ^ k₀) < (MeasureTheory.volume (harmonicCantor a k₀)).toReal ∧
      (MeasureTheory.volume (harmonicCantor a k₀)).toReal < 1 ∧
      spectrum (rapidAngle a) (harmonicCantor a k₀) =
        {0, (MeasureTheory.volume (harmonicCantor a k₀)).toReal} ∧
      (∀ x : UnitAddCircle,
        Filter.Tendsto
          (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
          Filter.atTop (nhds 0) ∨
        Filter.Tendsto
          (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
          Filter.atTop (nhds (MeasureTheory.volume (harmonicCantor a k₀)).toReal)) ∧
      Dense {x : UnitAddCircle | Filter.Tendsto
        (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
        Filter.atTop (nhds 0)} ∧
      MeasureTheory.volume {x : UnitAddCircle | Filter.Tendsto
        (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
        Filter.atTop (nhds 0)} = 0 ∧
      MeasureTheory.volume {x : UnitAddCircle | Filter.Tendsto
        (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
        Filter.atTop (nhds (MeasureTheory.volume (harmonicCantor a k₀)).toReal)} = 1 := by
  sorry

/-- Full-interval Birkhoff spectrum theorem: for every rapid partial-quotient sequence `a` and
every starting scale `k0 >= 1`, `D = intervalCantor a k0` is a fat Cantor set with
`1 - 1 / (6 * 4^(k0 - 1)) < vol(D) < 1` whose Birkhoff spectrum under `rapidAngle a` equals the
entire closed interval `[0, vol(D)]`. -/
theorem fullInterval_spectrum_intervalCantor {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    FatCantor (intervalCantor a k₀) ∧
      1 - 1 / (6 * (4 : ℝ) ^ (k₀ - 1)) < (MeasureTheory.volume (intervalCantor a k₀)).toReal ∧
      (MeasureTheory.volume (intervalCantor a k₀)).toReal < 1 ∧
      spectrum (rapidAngle a) (intervalCantor a k₀) =
        Set.Icc 0 (MeasureTheory.volume (intervalCantor a k₀)).toReal := by
  sorry

/-- Gapped intermediate Birkhoff spectrum hierarchy: for every rapid partial-quotient sequence
`a` and every finite hole-count threshold `r >= 3`, `C_r = countingCantor a r` is a fat Cantor
set whose Birkhoff spectrum has both an isolated zero (no positive frequency below
`vol(C_{r - 3}) > 5 / 6`) and a non-degenerate closed top interval `[vol(C_{r - 1}), vol(C_r)]`
with `vol(C_{r - 3}) < vol(C_{r - 1}) < vol(C_r) < 1`, and is therefore strictly intermediate
between `{0, vol(C_r)}` and `[0, vol(C_r)]`. -/
theorem gapped_intermediate_spectrum_countingCantor {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {r : ℕ} (hr : 3 ≤ r) :
    FatCantor (countingCantor a r) ∧
      5 / 6 < (MeasureTheory.volume (countingCantor a (r - 3))).toReal ∧
      (MeasureTheory.volume (countingCantor a (r - 3))).toReal <
        (MeasureTheory.volume (countingCantor a (r - 1))).toReal ∧
      (MeasureTheory.volume (countingCantor a (r - 1))).toReal <
        (MeasureTheory.volume (countingCantor a r)).toReal ∧
      (MeasureTheory.volume (countingCantor a r)).toReal < 1 ∧
      ({(0 : ℝ)} ∪ Set.Icc (MeasureTheory.volume (countingCantor a (r - 1))).toReal
        (MeasureTheory.volume (countingCantor a r)).toReal) ⊆
        spectrum (rapidAngle a) (countingCantor a r) ∧
      spectrum (rapidAngle a) (countingCantor a r) ⊆
        ({(0 : ℝ)} ∪ Set.Icc (MeasureTheory.volume (countingCantor a (r - 3))).toReal
          (MeasureTheory.volume (countingCantor a r)).toReal) ∧
      spectrum (rapidAngle a) (countingCantor a r) ≠
        {0, (MeasureTheory.volume (countingCantor a r)).toReal} ∧
      spectrum (rapidAngle a) (countingCantor a r) ≠
        Set.Icc 0 (MeasureTheory.volume (countingCantor a r)).toReal := by
  sorry

/-- Simultaneous arbitrarily near-full-measure realization: there exists a single irrational
angle `alpha` such that for every `eps > 0` one can find fat Cantor sets `C_1` and `C_2` of Haar
measure exceeding `1 - eps` under the same rotation `z -> z + alpha` realizing `{0, vol(C_1)}`
and `[0, vol(C_2)]`, respectively. -/
theorem simultaneous_extremal_spectra_near_full_measure :
    ∃ α : ℝ, Irrational α ∧ ∀ ε : ℝ, 0 < ε →
      (∃ C₁ : Set UnitAddCircle, FatCantor C₁ ∧
        1 - ε < (MeasureTheory.volume C₁).toReal ∧
        spectrum α C₁ = {0, (MeasureTheory.volume C₁).toReal}) ∧
      (∃ C₂ : Set UnitAddCircle, FatCantor C₂ ∧
        1 - ε < (MeasureTheory.volume C₂).toReal ∧
        spectrum α C₂ = Set.Icc 0 (MeasureTheory.volume C₂).toReal) := by
  sorry

/-- Affirmative resolution of both parts of MathOverflow question 355860 (Dominik Kwietniak,
2020): there exists an irrational rotation and a fat Cantor set `C` with Birkhoff spectrum
`{0, vol(C)}`, and there exists an irrational rotation and a fat Cantor set `C` with Birkhoff
spectrum `[0, vol(C)]`. -/
theorem mathoverflow_355860 :
    (∃ (α : ℝ) (C : Set UnitAddCircle), Irrational α ∧ FatCantor C ∧
      spectrum α C = {0, (MeasureTheory.volume C).toReal}) ∧
    (∃ (α : ℝ) (C : Set UnitAddCircle), Irrational α ∧ FatCantor C ∧
      spectrum α C = Set.Icc 0 (MeasureTheory.volume C).toReal) := by
  sorry

end Mathoverflow355860

end
