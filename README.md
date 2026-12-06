# Extremal and Gapped Birkhoff Spectra of Fat Cantor Sets for Irrational Rotations

Lean 4 (`leanprover/lean4:v4.35.0-rc2`) formalization and companion paper resolving
[MathOverflow question 355860](https://mathoverflow.net/questions/355860) (*Possible Birkhoff
spectra for irrational rotations*, asked by Dominik Kwietniak on March 27, 2020) and the open
two-point endpoint spectrum problem recorded by Gabriel Fuhrmann (*Adv. Math.* 505 (2026),
art. 111321; `arXiv:2512.13309v1`, Section 1.1).

## Overview

For an irrational rotation `x |-> x + alpha (mod 1)` on `UnitAddCircle` and a fat Cantor set `C`
(homeomorphic to `Nat -> Bool` with positive Haar measure `mu(C) = (volume C).toReal`), the
Birkhoff spectrum `spectrum alpha C` consists of all limits of finite-time visiting averages along
strictly increasing observation times and satisfies `{0, mu(C)} subseteq spectrum alpha C subseteq
[0, mu(C)]`. Kwietniak asked whether fat Cantor sets can achieve the minimal two-point spectrum
`{0, mu(C)}` and the full interval `[0, mu(C)]`; Fuhrmann (Corollary C) established `[0, mu(C)]`
for every irrational rotation via symbolic almost one-to-one extensions, leaving `{0, mu(C)}` open.

Using a unified scale-hole architecture over rapid continued-fraction sequences `a_n >= 16^(n + 1)`
and the measure support core `essCore`, we construct a continuum of irrational angles `alpha_a`
simultaneously realizing three regimes with `mu(C)` arbitrarily close to `1`:

- **Harmonic threshold (`sum_{k >= k_0} (1 / k) * 1_{H_k} <= sqrt 2`)**: exact two-point spectrum
  `spectrum alpha_a C = {0, mu(C)}`, with every orbit converging either to `0` (on a dense null
  set) or to `mu(C)` (on a dense full-measure set).
- **Zero threshold (`forall k >= k_0, z in F_k`)**: self-contained construction of the full-interval
  spectrum `spectrum alpha_a C = [0, mu(C)]`.
- **Finite-count threshold (`sum_{k >= 1} 1_{H_k} <= r`, `r >= 3`)**: gapped intermediate spectra
  with `0` strictly isolated from `(0, mu(C))` and a positive-length subinterval up to `mu(C)`.

Whether every irrational rotation (in particular bounded-type rotations) admits a fat Cantor set
with two-point spectrum `{0, mu(C)}` remains open and is discussed in Remark 6.1 of the paper.

## Formalized Results

All `15` public definitions, `8` exported theorems, and `155` private supporting declarations live
in `Mathoverflow355860.lean` (`8,066` lines):

- [`Mathoverflow355860.birkhoffSpectrum_universal_bounds`](Mathoverflow355860.lean#L7782) and
  [`Mathoverflow355860.twoPoint_spectrum_iff_pointwise_dichotomy`](Mathoverflow355860.lean#L7796):
  universal inclusion `{0, mu(C)} subseteq spectrum alpha C subseteq [0, mu(C)]` and equivalence
  between `spectrum alpha C = {0, mu(C)}` and global pointwise convergence to `0` or `mu(C)`.
- [`Mathoverflow355860.rapidAngle_irrational_and_injective`](Mathoverflow355860.lean#L7825):
  irrationality, bounds `0 < alpha_a < 1 / 16`, convergent-error conservation, and injectivity on
  `IsRapidQuotients`.
- [`Mathoverflow355860.twoPoint_spectrum_harmonicCantor`](Mathoverflow355860.lean#L7842): fat
  Cantor property, measure bound `mu(C) > 1 - 1 / (6 * 4^k_0)`, exact two-point spectrum
  `{0, mu(C)}`, and pointwise dichotomy with dense basins for `harmonicCantor a k_0` (`k_0 >= 1`).
- [`Mathoverflow355860.fullInterval_spectrum_intervalCantor`](Mathoverflow355860.lean#L7949): fat
  Cantor property, measure bound `mu(C) > 1 - 1 / (6 * 4^(k_0 - 1))`, and full-interval spectrum
  `[0, mu(C)]` for `intervalCantor a k_0` (`k_0 >= 1`).
- [`Mathoverflow355860.gapped_intermediate_spectrum_countingCantor`](Mathoverflow355860.lean#L7965):
  two-sided gapped intermediate spectrum inclusions for `countingCantor a r` for every `r >= 3`.
- [`Mathoverflow355860.simultaneous_extremal_spectra_near_full_measure`](Mathoverflow355860.lean#L8015)
  and [`Mathoverflow355860.mathoverflow_355860`](Mathoverflow355860.lean#L8051): simultaneous
  near-full-measure realization across a continuum of irrational rotations and resolution of both
  existence questions of MathOverflow 355860.

## Repository Layout

- `Mathoverflow355860.lean` -- complete Lean 4 definitions and proofs (zero `sorry`, standard
  axioms `propext`, `Quot.sound`, and `Classical.choice`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement specification, solution entry
  point, and Comparator configuration (`8` exported theorems).
- `paper/mathoverflow_355860.tex`, `paper/mathoverflow_355860.pdf` -- `27`-page companion paper in
  AMS format.
- `formalization.yaml` -- Palomar `v0.4` metadata and 1-to-1 declaration alignment.

## Build and Verification

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py Mathoverflow355860.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Released under the Apache License 2.0 (see `LICENSE`).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
