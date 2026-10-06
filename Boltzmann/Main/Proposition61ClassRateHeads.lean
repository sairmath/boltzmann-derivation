module

public import Boltzmann.Main.Proposition61CoveredClosureOfPieceRates

/-!
# The per-class (14.28) rate heads of the covered Proposition 6.1

Locked arXiv:2408.07818v3, Section 14.3 (the sub-leading terms): the count
`C^n |log eps|^{C* rho}` of the molecules with `|M| = n` and `rho(M) = rho`,
the per-class bound (14.28) `tau^{n/9} eps^{upsilon/3 + rho/C14*}` and the
cutting property (14.30) `#good >= rho / (10 Gamma)`; Definition 1.6(2)
(constants `C` independent of `L`, constants `C*` depending on `L`, `epsilon`
small depending on `C*`).

The two contextual piece-rates of the covered Proposition 6.1
(`coveredResidualPieceBound`, `coveredSubleadingPieceBound`) are Bol norms of
countable class sums. This module freezes the per-class heads that the
summation consumes, in the exact objects of those two sums: the class index
types `Definition511T ⟨Lambda_ell, Gamma⟩ ell` and
`ExactDefinition320TError (tParameters ell)`, the literal integrand
`section14InputQ tau g` against `section14TopFixedKernel` at the literal root
chart, and the covered factor `g` at layer `ell - 1`.

## Definitions

* `coveredSubleadingClassMass`: the own-root whole-Q mass of one supported,
  positive-atom `T` class; the nonzero branch of the summand of
  `coveredSubleadingPieceBound`.
* `coveredErrorClassMass`: a public copy of the private summand of
  `errorOwnRootWholeQClassSum`;
  `errorOwnRootWholeQClassSum_eq_tsum_coveredErrorClassMass` is the definitional
  identity.
* `coveredMoleculeRho`: Definition 3.13's `rho` of the whole atom set, as a
  natural number. `coveredClassRate d C K eps width n rho g` is the rate
  `|log eps|^{K(1+rho)} (C width^{1/9})^n eps^{upsilon g}`; the heads take the
  fixed layer width `Delta = T / L`.
* Three rate heads, each a Bol^{beta_ell} bound of one class mass as a function
  of the root phase (a supremum over every phase, not an a.e. bound):
  - `CoveredSubleadingClassRate`: `rho > 0` `T` classes, with an INTEGER good
    count `g ≥ 1` and `rho ≤ 10 Gamma g`;
  - `CoveredTreeTailRate`: `rho = 0` `T` classes with `Lambda_ell ≤ |M|_p`
    (no `epsilon` gain; the gain comes from `n = |M|_p - 1 ≥ Lambda_ell - 1`);
  - `CoveredErrorClassRate`: every `T^err` class, with `g ≥ 1` and
    `rho ≤ 10 Gamma g + 1`, and the power `n - 1` (the extra O-atom).
* Two counting heads, `CoveredSubleadingClassCount` and `CoveredErrorClassCount`:
  every fiber of a given atom count `n` and `rho = r` is finite with at most
  `C^n |log eps|^{K(1+r)}` classes.

Every rate head is stated under exactly the contextual hypotheses of
`CoveredP61ContextualPieceRates`, in the same binder order: fixed `Gamma`, a
constant `C` chosen before the layer bound `L1`, a log power `K L` and a
threshold `epsilon1 L` chosen after `L`, the horizon `L tau ≤ T`, the classical
initial regularity, the same solution `q` with its standing Bol bound, and the
strict induction hypothesis `ActualCoveredProposition61Before` at `ell`.

## Design notes

* Integer good count (decision D4): `eps^{upsilon rho/(10 Gamma)}` alone is
  weaker than `eps^{theta_0}` once `10 Gamma ≥ 3^7`, so the heads keep the
  integer `g ≥ 1`.
* `T^err`: the creation certificate adds exactly one atom and raises `rho` by
  exactly one (`ExactDefinition320TErrorGeneration.section14_data`). A
  positive-`rho` source is paid by the source bound through the comparison
  majorant, which gives `tau`-power `n - 1` and `10 Gamma g ≥ rho - 1`; the
  head is stated in that form.
* Counting: Definition 7.1's `rho` of a one-root class contains the root
  crossing `s_ell = 1`, so the count uses `|log eps|^{K(1+r)}`.
* Fixed width: the rates use `Delta = T / L` in place of the actual layer width
  `tau`. The horizon only bounds `tau` from above (`tau ≤ Delta`), while the
  threshold `epsilon1 L` is chosen before `tau`; the time-clock estimate pays the
  omitted atoms at a scale `≥ 1/width`, which is affordable at width `Delta` but
  not for `tau ≪ |log eps|^{-C}`. As in the fixed-`Delta` payment of the
  Section 9.2 closure, the per-class bound is therefore stated at width `Delta`;
  the summation only needs `D C Delta^{1/9} ≤ 1/4`, which holds for `L` large.

## Nonclaims

No rate, count or piece bound is proved here. The heads are open producer
obligations (nodes B2, B3, B5, B6 of the closure plan); their summation into
`CoveredP61ContextualPieceRates` is a separate module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-! ## The class masses and statistics -/

/-- The own-root whole-Q mass of one supported, positive-atom `T` class at the
root phase `phase`: the nonzero branch of the summand of
`coveredSubleadingPieceBound`, with the same epsilon factor, integrand, kernel
and root chart `freeTransport (-(ell tau)) phase`. -/
def coveredSubleadingClassMass {d : ℕ} (parameters : Definition57Parameters) (ell : ℕ)
    (cls : Definition511T parameters ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    ℝ≥0∞ :=
  let M := Quotient.out cls
  let root := (actualFNativePaperGeometry parameters ell).rooted M supported hasAtom
  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
    ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ tau g state|
      ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d epsilon
        (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase)

/-- The own-root whole-Q mass of one corrected `T^err` class at the root phase
`phase`. This is a public copy of the private summand of
`Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum`: the
representative's chosen error-generation certificate supplies the unique root,
the connectivity and the atom, and the root chart is
`freeTransport (-(ellHi tau)) phase`. -/
def coveredErrorClassMass {earlier : MoleculeData.Definition320TParameters}
    (errorClass : ExactDefinition320TError earlier) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    ℝ≥0∞ :=
  let M := (Quotient.out errorClass).1
  let generation : ExactDefinition320TErrorGeneration earlier M :=
    Classical.choice (Quotient.out errorClass).2
  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon) *
    ∫⁻ state, ENNReal.ofReal |M.data.section14InputQ tau g state|
      ∂section14TopFixedKernel M generation.section14_unique_root generation.section14_connected
        generation.section14_data.1 d epsilon
        (fun _ => Kinetic.freeTransport (-((M.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) phase)

/-- The complete error own-root sum is, by definition, the sum of the public
error class masses. -/
theorem errorOwnRootWholeQClassSum_eq_tsum_coveredErrorClassMass
    (earlier : MoleculeData.Definition320TParameters) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum earlier epsilon tau g phase =
      ∑' errorClass : ExactDefinition320TError earlier,
        coveredErrorClassMass errorClass epsilon tau g phase :=
  rfl

/-- Definition 3.13's recollision number `rho(M)` of the whole atom set, as a
natural number. -/
def coveredMoleculeRho (M : LabeledMolecule) : ℕ :=
  (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ).toNat

/-- The natural `rho` casts back to the integer recollision number (Remark 3.14). -/
theorem coveredMoleculeRho_cast (M : LabeledMolecule) :
    (coveredMoleculeRho M : ℤ) =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ :=
  Int.toNat_of_nonneg (M.data.incidence.recollisionNumber_nonneg _ _)

/-- The natural `rho` vanishes exactly when the recollision number does. -/
theorem coveredMoleculeRho_eq_zero_iff (M : LabeledMolecule) :
    coveredMoleculeRho M = 0 ↔
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0 := by
  rw [← coveredMoleculeRho_cast M]
  exact_mod_cast Iff.rfl

/-- The per-class rate `|log eps|^{K(1+rho)} (C width^{1/9})^n eps^{upsilon g}`
with the integer good count `g`. -/
def coveredClassRate (d : ℕ) (C K epsilon width : ℝ) (n rho good : ℕ) : ℝ :=
  |Real.log epsilon| ^ (K * (1 + (rho : ℝ))) * (C * width ^ ((1 : ℝ) / 9)) ^ n *
    epsilon ^ (initialLinkUpsilon d * (good : ℝ))

/-! ## The per-class rate heads -/

/-- **(14.28) for the `rho > 0` exact-`T` classes.** Under the contextual
hypotheses of `CoveredP61ContextualPieceRates`, every supported positive-atom
class of `Definition511T ⟨Lambda_ell, Gamma⟩ ell` with `rho > 0` has an integer
good count `g ≥ 1` with `rho ≤ 10 Gamma g` such that the Bol^{beta_ell} norm of
its own-root mass, as a function of the root phase, is at most
`|log eps|^{K(1+rho)} (C Delta^{1/9})^n eps^{upsilon g}` with the fixed layer
width `Delta = T / L`. The constant `C` is chosen before `L1`; `K` and the
threshold depend on `L`. -/
def CoveredSubleadingClassRate (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (q : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B0 f0 →
        FiniteIntervalClassicalBoltzmannSolution T f0 q →
        (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
        ∀ (ell : ℕ) (_positive : 1 ≤ ell) (_bounded : ell ≤ p.L),
          ActualCoveredProposition61Before p hd two f0 finite beta q ell →
          ∀ (cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell)
            (supported : (Quotient.out cls).1.data.IsFull ∧
              (Quotient.out cls).1.data.incidence.linkCount = 0)
            (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom),
            0 < coveredMoleculeRho (Quotient.out cls).1 →
            ∃ good : ℕ, 1 ≤ good ∧ coveredMoleculeRho (Quotient.out cls).1 ≤ 10 * Gamma * good ∧
              Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
                (coveredSubleadingClassMass ⟨p.Lambda ell, p.Gamma⟩ ell cls supported hasAtom
                  p.epsilon p.tau
                  (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
                ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
                  (Quotient.out cls).1.data.incidence.atomCount
                  (coveredMoleculeRho (Quotient.out cls).1) good)

/-- **The `rho = 0` tree tail.** Under the same contextual hypotheses, every
supported positive-atom class of `Definition511T ⟨Lambda_ell, Gamma⟩ ell` with
`rho = 0` and `Lambda_ell ≤ |M|_p` (the complement of the leading trees) has
own-root mass of Bol^{beta_ell} norm at most `|log eps|^K (C Delta^{1/9})^n`
with `Delta = T / L` (the rate `coveredClassRate` with `rho = 0` and `g = 0`). -/
def CoveredTreeTailRate (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (q : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B0 f0 →
        FiniteIntervalClassicalBoltzmannSolution T f0 q →
        (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
        ∀ (ell : ℕ) (_positive : 1 ≤ ell) (_bounded : ell ≤ p.L),
          ActualCoveredProposition61Before p hd two f0 finite beta q ell →
          ∀ (cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell)
            (supported : (Quotient.out cls).1.data.IsFull ∧
              (Quotient.out cls).1.data.incidence.linkCount = 0)
            (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom),
            coveredMoleculeRho (Quotient.out cls).1 = 0 →
            p.Lambda ell ≤ (Quotient.out cls).1.data.incidence.lineCount →
              Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
                (coveredSubleadingClassMass ⟨p.Lambda ell, p.Gamma⟩ ell cls supported hasAtom
                  p.epsilon p.tau
                  (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
                ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
                  (Quotient.out cls).1.data.incidence.atomCount 0 0)

/-- **(14.28) for the `T^err` classes.** Under the same contextual hypotheses,
every class of `ExactDefinition320TError (tParameters ell)` has an integer good
count `g ≥ 1` with `rho ≤ 10 Gamma g + 1` such that the Bol^{beta_ell} norm of
its own-root mass is at most
`|log eps|^{K(1+rho)} (C Delta^{1/9})^{n-1} eps^{upsilon g}` with
`Delta = T / L`; here `n` and `rho` are the error representative's own, one more
than its source's. -/
def CoveredErrorClassRate (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (q : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B0 f0 →
        FiniteIntervalClassicalBoltzmannSolution T f0 q →
        (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
        ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L),
          ActualCoveredProposition61Before p hd two f0 finite beta q ell →
          ∀ errorClass : ExactDefinition320TError
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩),
            ∃ good : ℕ, 1 ≤ good ∧
              coveredMoleculeRho (Quotient.out errorClass).1 ≤ 10 * Gamma * good + 1 ∧
              Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
                (coveredErrorClassMass errorClass p.epsilon p.tau
                  (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
                ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
                  ((Quotient.out errorClass).1.data.incidence.atomCount - 1)
                  (coveredMoleculeRho (Quotient.out errorClass).1) good)

/-! ## The counting heads -/

/-- The supported classes of `Definition511T parameters ell` with `n` atoms and
`rho = r`. -/
abbrev CoveredSubleadingClassFiber (parameters : Definition57Parameters) (ell n r : ℕ) :=
  {cls : Definition511T parameters ell //
    ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
      (Quotient.out cls).1.data.incidence.atomCount = n ∧
      coveredMoleculeRho (Quotient.out cls).1 = r}

/-- The classes of `ExactDefinition320TError earlier` with `n` atoms and
`rho = r`. -/
abbrev CoveredErrorClassFiber (earlier : MoleculeData.Definition320TParameters) (n r : ℕ) :=
  {errorClass : ExactDefinition320TError earlier //
    (Quotient.out errorClass).1.data.incidence.atomCount = n ∧
      coveredMoleculeRho (Quotient.out errorClass).1 = r}

/-- **The Section 14.3 count of the `T` classes** ("the same proof of
Proposition 7.2"): for dimension-compatible blocks with `p.Gamma = Gamma`,
`p.L = L ≥ L1` and `p.epsilon ≤ epsilon1 L`, every fiber of supported classes
with `n` atoms and `rho = r` is finite with at most `C^n |log eps|^{K(1+r)}`
elements. -/
def CoveredSubleadingClassCount (d Gamma : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      ∀ (ell : ℕ), 1 ≤ ell → ell ≤ p.L → ∀ n r : ℕ,
        Finite (CoveredSubleadingClassFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) ∧
          (Nat.card (CoveredSubleadingClassFiber ⟨p.Lambda ell, p.Gamma⟩ ell n r) : ℝ) ≤
            C ^ n * |Real.log p.epsilon| ^ (K L * (1 + (r : ℝ)))

/-- **The count of the `T^err` classes**: under the same block hypotheses,
every fiber of error classes with `n` atoms and `rho = r` is finite with at
most `C^n |log eps|^{K(1+r)}` elements. -/
def CoveredErrorClassCount (d Gamma : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L) (n r : ℕ),
        Finite (CoveredErrorClassFiber
          (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r) ∧
          (Nat.card (CoveredErrorClassFiber
            (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) n r) : ℝ) ≤
            C ^ n * |Real.log p.epsilon| ^ (K L * (1 + (r : ℝ)))

end

end Boltzmann.Main
