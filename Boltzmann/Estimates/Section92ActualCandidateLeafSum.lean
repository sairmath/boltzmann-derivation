module

public import Boltzmann.Main.BlueprintActualCoveredTheoremOneFromScaledProducers
public import Boltzmann.Estimates.Prop97C12ErrorFinaleExport
public import Boltzmann.Estimates.Section92WholeRateNumericAbsorption
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport

/-!
# The per-candidate (9.81) leaf sum and the scaled rooted per-candidate rates

Locked arXiv:2408.07818v3: (9.51)–(9.53) and the proof of Proposition 6.2
assuming Proposition 9.7 (printed pp. 84–85), the per-leaf estimate (9.81),
the paragraph after it and Part 6 (printed p. 90).

## The input consumed here

`UniformActualCandidateLeafSumProducer d Gamma hd` is the per-candidate form
of the paper's (9.81) on the three actual candidate inputs of
`BlueprintActualImageClassRateAssembly` (regular, later-error, first-error),
in the scaled quantifier order `∀ T β A B0, ∃ C > 0, ∀ L ≥ 1, ∃ K ≥ 0,
∀ Δ ∈ (0,1), ∃ ε0 > 0`, under exactly the D1 hypotheses of
`UniformActualImageCandidateRateProducerRooted`: for every genuine candidate
of a NONEMPTY root set (regular `H.Nonempty`, error families `1 ≤ s`; the
only cases the class rates read) with its published membership, every
Proposition 9.7 Output of the candidate input (any constants) carrying the
lower no-weak export (`LowerNoWeakExport`, resp.
`NormalizedErrorLowerNoWeakExport`),

  candidateOriginalPlusIntegral ≤ ∑_{leaf} ofReal (|log ε|^(K(ρ+g)) ·
    ε^(υ g − (d−1) b) · (C Δ)^m)

with `ρ`, `m` read from the candidate source and `g = goodCount`,
`b = badCount` of the leaf.  The root factor `ε^((d−1)|H|)` is NOT in the
leaf scalar: it enters only through the rooted heads.  This input is not
proved here (the `{33B}` word chain produces it).

## What is proved

`uniformActualImageCandidateRateProducerScaledPositive_of_leafSum`: the
input implies the scaled rooted per-candidate rates at every candidate of a
NONEMPTY root set (regular `H.Nonempty`, error families `1 ≤ s`), with the
class-rate constants chosen in the paper's order — `C' = 2^36 · C` after the
datum and before the layer count, the class-rate family (`K + C*`, `C13`,
the integer root loss `D ≥ C*`) after the layer count, and the threshold
after the payment width.  Ingredients, all published: the Proposition 9.7
export `c12_prop97_export` (one constant tuple, `caseBase = 2^36`), the
Output's leaf count and (9.51) (with the `F^err` loss `C*·|H|` paid by the
integer root loss `D`, as in Part 6), the identity `rootCard = |H|`
(resp. `= s`) of the candidates, the profile readbacks, and the numerical
absorption `exists_whole_rate_numeric_absorption`.

The leaf split (`candidateOriginalPlusIntegral_eq_sum_leafOriginalPlusIntegral`,
`candidateOriginalPlusIntegral_le_sum_of_leafOriginalPlusIntegral_le`, with
the regular instance `regularCandidate_leafSum_of_leafCells`) turns per-leaf
bounds on the `originalCell`s of an Output's word into the leaf-sum input.

## Nonclaims

* The leaf-sum input is not proved.
* The frozen rooted heads `RegularImageCandidateRateRooted`,
  `LaterErrorImageCandidateRateRooted` and `FirstErrorImageCandidateRateRooted`
  also quantify over the EMPTY root set (`H = ∅`, `s = 0`).  There `ρ` may be
  zero, (9.51) gives no gain, and the paper's interpolation ("Since ρ > 0",
  p. 90; `|H| = s_ℓ ≥ 1`) does not apply; the class-rate consumers only use
  nonempty roots.  Those instances are not derived here, so the frozen
  `UniformActualImageCandidateRateProducerScaled` is not concluded; the
  positive-root heads below are its restriction to the instances the
  consumers use (`uniformActualImageCandidateRateProducerScaledPositive_of_scaled`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCandidateLeafSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromScaledProducers
open Section92DiscreteInterpolation Section92WholeRateNumericAbsorption
open scoped ENNReal BigOperators

noncomputable section

section LeafScalar

/-- The paper's per-leaf (9.81) scalar
`|log ε|^(K·(ρ+g)) · ε^(υ·g − (d−1)·b) · (C·Δ)^m`, with no root factor:
the root factor `ε^((d−1)|H|)` enters only through the rooted heads. -/
def leafScalar (d : ℕ) (epsilon C K Delta : ℝ) (m rho good bad : ℕ) : ℝ :=
  |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
    epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) * (C * Delta) ^ m

end LeafScalar

section LeafSumInput

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

/-- The per-candidate (9.81) leaf sum on the actual regular image, at the
nonempty root sets (the only ones the regular class rate reads): every
genuine normalization candidate with its published qualified membership,
every Proposition 9.7 Output of its candidate input (any constants) with
the lower no-weak export, has its whole PLUS integral bounded by the sum
over the Output's leaves of the per-leaf (9.81) scalar, with `ρ` and `m`
read from the candidate source.  Not proved in this module. -/
def RegularCandidateLeafSum (C K Delta : ℝ) : Prop :=
  ∀ (H : Finset ℕ), H.Nonempty → ∀ (cap : H.card ≤ parameters.A ell.1)
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule),
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
      (actualRegularImageCandidate cap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants)
      (output : Proposition97Qualified.Output outputConstants
        (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)),
      MixedFixedRootComposition.Blocks.LowerNoWeakExport output →
      candidateOriginalPlusIntegral
          (originalSchedule (fullSourceImageRepresentative cap target).1)
          (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
          ((actualRegularImageCandidateInput cap hd two f0 finite convention target
            candidate).originalPlusQ) ≤
        ∑ leaf : Proposition97Qualified.Leaf output.word,
          ENNReal.ofReal (leafScalar d parameters.epsilon C K Delta
            (actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount
            (actualRegularImageCandidate cap target candidate).definition71Rho
            (Proposition97Qualified.goodCount
              (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
              output.word leaf)
            (Proposition97Qualified.badCount output.word leaf))

/-- The per-candidate (9.81) leaf sum on the actual later-error image, at
the positive root counts (the only ones the error class rate reads), for
every normalized `F^err` Output with the lower no-weak export.  Not proved
in this module. -/
def LaterErrorCandidateLeafSum (C K Delta : ℝ) : Prop :=
  ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (laterErrorImageCandidate hd later compatible rootCap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants)
      (output : Proposition97NormalizedError.Output outputConstants
        (laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
          target candidate)),
      Proposition97Qualified.NormalizedErrorLowerNoWeakExport output →
      candidateOriginalPlusIntegral
          (originalSchedule (errorSourceImageRepresentative later hd compatible rootCap target).1)
          (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
            target)
          ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
            target candidate).originalPlusQ) ≤
        ∑ leaf : Proposition97Qualified.Leaf output.word,
          ENNReal.ofReal (leafScalar d parameters.epsilon C K Delta
            (laterErrorImageCandidate hd later compatible rootCap target
              candidate).molecule.data.incidence.atomCount
            (laterErrorImageCandidate hd later compatible rootCap target candidate).definition71Rho
            (Proposition97Qualified.goodCount
              (laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
                target candidate).toQualifiedSourceInput
              output.word leaf)
            (Proposition97Qualified.badCount output.word leaf))

/-- The per-candidate (9.81) leaf sum on the attained first-error image, at
the positive root counts (the only ones the error class rate reads), for
every normalized `F^err` Output with the lower no-weak export.  Not proved
in this module. -/
def FirstErrorCandidateLeafSum (C K Delta : ℝ) : Prop :=
  ∀ (first : ell.1 = 1) (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (firstErrorImageCandidate first rootCap target candidate) →
    ∀ (outputConstants : Proposition97Qualified.Constants)
      (output : Proposition97NormalizedError.Output outputConstants
        (firstErrorImageCandidateInput hd two f0 finite first rootCap target candidate)),
      Proposition97Qualified.NormalizedErrorLowerNoWeakExport output →
      candidateOriginalPlusIntegral
          (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
          (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
            InitialLinkBoundaryConvention.near target)
          ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
            candidate).originalPlusQ) ≤
        ∑ leaf : Proposition97Qualified.Leaf output.word,
          ENNReal.ofReal (leafScalar d parameters.epsilon C K Delta
            (firstErrorImageCandidate first rootCap target
              candidate).molecule.data.incidence.atomCount
            (firstErrorImageCandidate first rootCap target candidate).definition71Rho
            (Proposition97Qualified.goodCount
              (firstErrorImageCandidateInput hd two f0 finite first rootCap target
                candidate).toQualifiedSourceInput
              output.word leaf)
            (Proposition97Qualified.badCount output.word leaf))

end LeafSumInput

section LeafSplit

/-- One leaf's PLUS integral: the candidate's whole PLUS integral on the
SAME original full regular associated measure, schedule and presentations,
restricted to one cell (in use, the leaf's `originalCell`). -/
def leafOriginalPlusIntegral {original : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (candidatePlusQ : Definition73RealAssociatedVariables d original.molecule.data.incidence → ℝ)
    (cell : Set (Definition73RealAssociatedVariables d original.molecule.data.incidence)) :
    ℝ≥0∞ :=
  schedule.definition73FullRegularAssociatedLIntegral input.full
    original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
    (cell.indicator fun state => ENNReal.ofReal (candidatePlusQ state))

/-- **The leaf split**: over a finite measurable partition of the original
variables (in use, the `originalCell`s of one word: `measurableSet_originalCell`,
`originalCell_existsUnique`), the candidate's whole PLUS integral is the sum
of the cell integrals.  The measure is split, so no measurability of the
integrand is needed. -/
theorem candidateOriginalPlusIntegral_eq_sum_leafOriginalPlusIntegral
    {original : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (candidatePlusQ : Definition73RealAssociatedVariables d original.molecule.data.incidence → ℝ)
    {ι : Type*} [Fintype ι]
    (cell : ι → Set (Definition73RealAssociatedVariables d original.molecule.data.incidence))
    (measurable : ∀ i, MeasurableSet (cell i))
    (partition : ∀ state, ∃! i, state ∈ cell i) :
    candidateOriginalPlusIntegral schedule input candidatePlusQ =
      ∑ i, leafOriginalPlusIntegral schedule input candidatePlusQ (cell i) := by
  unfold candidateOriginalPlusIntegral leafOriginalPlusIntegral
    RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [← Finset.mul_sum]
  congr 1
  have disjoint : Pairwise (Function.onFun Disjoint cell) := by
    intro i j different
    rw [Function.onFun, Set.disjoint_left]
    intro state inI inJ
    obtain ⟨k, _, unique⟩ := partition state
    exact different ((unique i inI).trans (unique j inJ).symm)
  have cover : (⋃ i, cell i) = Set.univ := by
    ext state
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, inside, _⟩ := partition state
    exact ⟨k, inside⟩
  have split : schedule.definition73FullRegularAssociatedMeasure input.full
      original.molecule.wellFormed.linePathWellFormed input.presentations epsilon =
      Measure.sum fun i => (schedule.definition73FullRegularAssociatedMeasure input.full
        original.molecule.wellFormed.linePathWellFormed input.presentations epsilon).restrict
          (cell i) := by
    rw [← Measure.restrict_iUnion disjoint measurable, cover, Measure.restrict_univ]
  conv_lhs => rw [split]
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator (measurable i)]

/-- Per-cell bounds give the leaf-sum bound: the form in which a per-leaf
(9.81) estimate on the `originalCell`s of an Output's word supplies the
leaf-sum input of this module. -/
theorem candidateOriginalPlusIntegral_le_sum_of_leafOriginalPlusIntegral_le
    {original : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (candidatePlusQ : Definition73RealAssociatedVariables d original.molecule.data.incidence → ℝ)
    {ι : Type*} [Fintype ι]
    (cell : ι → Set (Definition73RealAssociatedVariables d original.molecule.data.incidence))
    (measurable : ∀ i, MeasurableSet (cell i))
    (partition : ∀ state, ∃! i, state ∈ cell i)
    (bound : ι → ℝ≥0∞)
    (perCell : ∀ i, leafOriginalPlusIntegral schedule input candidatePlusQ (cell i) ≤ bound i) :
    candidateOriginalPlusIntegral schedule input candidatePlusQ ≤ ∑ i, bound i := by
  rw [candidateOriginalPlusIntegral_eq_sum_leafOriginalPlusIntegral schedule input candidatePlusQ
    cell measurable partition]
  exact Finset.sum_le_sum fun i _ => perCell i

/-- The regular instance: per-leaf (9.81) bounds on the `originalCell`s of
the candidate input's Output word give the regular leaf-sum bound (the
candidate's cells live on the original variables, the candidate retaining
the original raw incidence). -/
theorem regularCandidate_leafSum_of_leafCells
    {parameters : Proposition325Parameters} {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    {ell : PositiveCumulantLayerIndex parameters.L}
    (convention : InitialLinkBoundaryConvention) {H : Finset ℕ}
    (cap : H.card ≤ parameters.A ell.1) (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule)
    (word : Proposition97Qualified.Word (actualRegularImageCandidate cap target candidate) d)
    (bound : Proposition97Qualified.Leaf word → ℝ≥0∞)
    (perLeaf : ∀ leaf : Proposition97Qualified.Leaf word,
      leafOriginalPlusIntegral
          (originalSchedule (fullSourceImageRepresentative cap target).1)
          (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
          ((actualRegularImageCandidateInput cap hd two f0 finite convention target
            candidate).originalPlusQ)
          (Proposition97Qualified.originalCell
            (source := actualRegularImageCandidate cap target candidate)
            (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
            word leaf) ≤
        bound leaf) :
    candidateOriginalPlusIntegral
        (originalSchedule (fullSourceImageRepresentative cap target).1)
        (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
        ((actualRegularImageCandidateInput cap hd two f0 finite convention target
          candidate).originalPlusQ) ≤
      ∑ leaf : Proposition97Qualified.Leaf word, bound leaf :=
  candidateOriginalPlusIntegral_le_sum_of_leafOriginalPlusIntegral_le
    (originalSchedule (fullSourceImageRepresentative cap target).1)
    (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
    ((actualRegularImageCandidateInput cap hd two f0 finite convention target
      candidate).originalPlusQ)
    (fun leaf => Proposition97Qualified.originalCell
      (source := actualRegularImageCandidate cap target candidate)
      (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
      word leaf)
    (Proposition97Qualified.measurableSet_originalCell
      (source := actualRegularImageCandidate cap target candidate)
      (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate) word)
    (Proposition97Qualified.originalCell_existsUnique
      (source := actualRegularImageCandidate cap target candidate)
      (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate) word)
    bound perLeaf

end LeafSplit

/-- **The uniform per-candidate leaf-sum producer** (the input of this
module): for every datum `T β A B0` a positive per-atom constant `C` (not
depending on the layer count), at every layer count a logarithmic exponent
`K ≥ 0`, at every payment width in `(0, 1)` an epsilon threshold, under
exactly the D1 hypotheses of `UniformActualImageCandidateRateProducerRooted`,
the three per-candidate leaf sums at the nonempty root sets.  Not proved in
this module. -/
def UniformActualCandidateLeafSumProducer (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∃ K : ℝ, 0 ≤ K ∧
      ∀ Delta : ℝ, 0 < Delta → Delta < 1 → ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon ≤ epsilon0 →
          (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
          (parameters.tau.1 : ℝ) ≤ Delta → nativeGridTime parameters parameters.L ≤ T →
          ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
            (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
            (q : TimeDependentDensity d),
            Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
            FiniteIntervalClassicalBoltzmannSolution T f0 q →
            Boltzmann.Main.maxwellianEssSupBound beta A q T →
            (∀ t ∈ paperSolutionTimeInterval T,
              BolNormBounded beta (q t)
                (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
            ∀ (convention : InitialLinkBoundaryConvention)
              (ell : PositiveCumulantLayerIndex parameters.L),
              ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
              RegularCandidateLeafSum hd two f0 finite ell convention C K Delta ∧
                LaterErrorCandidateLeafSum hd two f0 finite ell convention C K Delta ∧
                FirstErrorCandidateLeafSum hd two f0 finite ell C K Delta

section PositiveRootHeads

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (constants : ClassIntegralRateConstants)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

/-- `RegularImageCandidateRateRooted` at the nonempty root sets, the only
ones the regular class-rate contract `RegularImageClassIntegralRates` reads. -/
def RegularImageCandidateRateRootedPositive (paymentWidth : ℝ) : Prop :=
  ∀ (H : Finset ℕ), H.Nonempty → ∀ (cap : H.card ≤ parameters.A ell.1)
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule),
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
      (actualRegularImageCandidate cap target candidate) →
    ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
      candidateOriginalPlusIntegral
        (originalSchedule (fullSourceImageRepresentative cap target).1)
        (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
        ((actualRegularImageCandidateInput cap hd two f0 finite convention target
          candidate).originalPlusQ) ≤
      ENNReal.ofReal (regularClassRate constants d parameters.epsilon paymentWidth
        (regularImageProfile cap target).1 (regularImageProfile cap target).2)

/-- `LaterErrorImageCandidateRateRooted` at the positive root counts, the
only ones `LaterErrorImageClassIntegralRates` reads. -/
def LaterErrorImageCandidateRateRootedPositive (paymentWidth : ℝ) : Prop :=
  ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (laterErrorImageCandidate hd later compatible rootCap target candidate) →
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      candidateOriginalPlusIntegral
        (originalSchedule (errorSourceImageRepresentative later hd compatible rootCap target).1)
        (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
          target)
        ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
          target candidate).originalPlusQ) ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
        (errorImageProfile later hd compatible rootCap target).1
        (errorImageProfile later hd compatible rootCap target).2 s)

/-- `FirstErrorImageCandidateRateRooted` at the positive root counts, the
only ones `FirstErrorImageClassIntegralRates` reads. -/
def FirstErrorImageCandidateRateRootedPositive (paymentWidth : ℝ) : Prop :=
  ∀ (first : ell.1 = 1) (s : ℕ), 1 ≤ s → ∀ (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (firstErrorImageCandidate first rootCap target candidate) →
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      candidateOriginalPlusIntegral
        (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
        (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
          InitialLinkBoundaryConvention.near target)
        ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
          candidate).originalPlusQ) ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
        (firstErrorAttainedProfile first rootCap target).1
        (firstErrorAttainedProfile first rootCap target).2 s)

end PositiveRootHeads

/-- The rooted uniform producer at the positive root sets: exactly
`UniformActualImageCandidateRateProducerRooted` with each rooted rate read
only at nonempty roots. -/
def UniformActualImageCandidateRateProducerRootedPositive (d L Gamma : ℕ) (hd : 2 ≤ d)
    (T beta A B0 : ℝ) (constants : ClassIntegralRateConstants)
    (paymentWidth epsilon0 : ℝ) : Prop :=
  ∀ (parameters : Proposition325Parameters),
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon ≤ epsilon0 →
    (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
    (parameters.tau.1 : ℝ) ≤ paymentWidth → nativeGridTime parameters parameters.L ≤ T →
    ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
      (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
      (q : TimeDependentDensity d),
      Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
      FiniteIntervalClassicalBoltzmannSolution T f0 q →
      Boltzmann.Main.maxwellianEssSupBound beta A q T →
      (∀ t ∈ paperSolutionTimeInterval T,
        BolNormBounded beta (q t)
          (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
      ∀ (convention : InitialLinkBoundaryConvention)
        (ell : PositiveCumulantLayerIndex parameters.L),
        ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
        RegularImageCandidateRateRootedPositive hd two f0 finite constants ell convention
            paymentWidth ∧
          LaterErrorImageCandidateRateRootedPositive hd two f0 finite constants ell convention
            paymentWidth ∧
          FirstErrorImageCandidateRateRootedPositive hd two f0 finite constants ell paymentWidth

/-- `UniformActualImageCandidateRateProducerScaled` with the rooted
producer read at the positive root sets; same quantifier order (constant
after the datum, class-rate family after the layer count, threshold after
the payment width). -/
def UniformActualImageCandidateRateProducerScaledPositive (d Gamma : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ), 1 ≤ L →
      ∃ classRates : ClassIntegralRateConstants,
        classRates.C = C ∧
        ∀ (paymentWidth : ℝ), 0 < paymentWidth → paymentWidth < 1 →
          ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
            UniformActualImageCandidateRateProducerRootedPositive d L Gamma hd T beta A B0
              classRates paymentWidth epsilon0

/-- The positive-root head is a restriction of the frozen scaled head. -/
theorem uniformActualImageCandidateRateProducerScaledPositive_of_scaled
    (d Gamma : ℕ) (hd : 2 ≤ d)
    (scaled : UniformActualImageCandidateRateProducerScaled d Gamma hd) :
    UniformActualImageCandidateRateProducerScaledPositive d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    scaled T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨C, positiveC, fun L positiveL => ?_⟩
  obtain ⟨classRates, sameC, perWidth⟩ := perL L positiveL
  refine ⟨classRates, sameC, fun paymentWidth positiveWidth smallWidth => ?_⟩
  obtain ⟨epsilon0, positiveEpsilon, producer⟩ := perWidth paymentWidth positiveWidth smallWidth
  refine ⟨epsilon0, positiveEpsilon, ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing convention ell coveredBefore
  obtain ⟨regular, laterError, firstError⟩ :=
    producer parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0
      finite q regularity solution maxwellian standing convention ell coveredBefore
  exact ⟨fun H _nonempty => regular H,
    fun later compatible' s _positiveS => laterError later compatible' s,
    fun first s _positiveS => firstError first s⟩

section ScalarPayment

/-- The P9.7 root count is at most the corrected rho: it is the crossing
number of the top layer, one of the summands of (7.1). -/
theorem rootCard_le_definition71Rho (source : InitialGainMolecule) :
    Proposition97Qualified.rootCard source ≤ source.definition71Rho := by
  have crossing := Finset.single_le_sum
    (fun layer (_ : layer ∈ (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds))) =>
      Nat.zero_le (source.molecule.layerCrossingNumber layer))
    (Finset.mem_univ source.molecule.data.layers.bounds.top)
  have terminal : source.molecule.layerCrossingNumber source.molecule.data.layers.bounds.top =
      Proposition97Qualified.rootCard source := rfl
  rw [terminal] at crossing
  unfold InitialGainMolecule.definition71Rho
  omega

/-- The ingress root factor times the per-leaf (9.81) scalar is the left
side of the numerical absorption: `ε^((d−1)h) · ε^(υg − (d−1)b) =
ε^(υg + (d−1)(h − b))`. -/
theorem rootFactor_mul_leafScalar {d : ℕ} (hd : 1 ≤ d) {epsilon : ℝ}
    (epsilonPositive : 0 < epsilon) (C K Delta : ℝ) (m rho good bad h : ℕ) :
    epsilon ^ (h * (d - 1)) * leafScalar d epsilon C K Delta m rho good bad =
      |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
        epsilon ^ (upsilon d * (good : ℝ) + ((d : ℝ) - 1) * ((h : ℝ) - (bad : ℝ))) *
          (C * Delta) ^ m := by
  have root : (epsilon ^ (h * (d - 1)) : ℝ) = epsilon ^ (((d : ℝ) - 1) * (h : ℝ)) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
    ring
  have split : epsilon ^ (upsilon d * (good : ℝ) + ((d : ℝ) - 1) * ((h : ℝ) - (bad : ℝ))) =
      epsilon ^ (((d : ℝ) - 1) * (h : ℝ)) *
        epsilon ^ (upsilon d * (good : ℝ) - ((d : ℝ) - 1) * (bad : ℝ)) := by
    rw [← Real.rpow_add epsilonPositive]
    congr 1
    ring
  rw [root, split]
  unfold leafScalar
  ring

/-- A root factor distributed over a finite leaf sum, each term paid by one
bound, and the leaf count. -/
theorem ofReal_mul_sum_ofReal_le {ι : Type*} [Fintype ι] {a B N : ℝ} (t : ι → ℝ)
    (aNonnegative : 0 ≤ a) (BNonnegative : 0 ≤ B) (perLeaf : ∀ i, a * t i ≤ B)
    (count : (Fintype.card ι : ℝ) ≤ N) :
    ENNReal.ofReal a * ∑ i, ENNReal.ofReal (t i) ≤ ENNReal.ofReal (N * B) := by
  calc ENNReal.ofReal a * ∑ i, ENNReal.ofReal (t i)
      = ∑ i, ENNReal.ofReal (a * t i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul aNonnegative]
    _ ≤ ∑ _i : ι, ENNReal.ofReal B :=
        Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (perLeaf i)
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (N * B) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right count BNonnegative)

/-- The leaf count `caseBase^m · |log ε|^(C*·ρ)` times the absorbed per-leaf
bound is the regular class rate at `C' = caseBase·C`, `K' = K + C*` and the
same `C13`: the case base enters the per-atom constant and the count
logarithm the analytic exponent. -/
theorem leafCount_mul_absorbed_eq (d : ℕ) {epsilon : ℝ}
    (logPositive : 0 < |Real.log epsilon|) (classRates : ClassIntegralRateConstants)
    (caseBase C K cStar Cthirteen Delta : ℝ) (m rho : ℕ)
    (sameC : classRates.C = caseBase * C) (sameK : classRates.K = K + cStar)
    (sameThirteen : classRates.C13 = Cthirteen) :
    caseBase ^ m * Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)) *
        (epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ K * epsilon ^ (1 / (5 * Cthirteen))) ^ rho) =
      regularClassRate classRates d epsilon Delta m rho := by
  have logNonnegative : 0 ≤ |Real.log epsilon| := logPositive.le
  have key : Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)) *
        (|Real.log epsilon| ^ K * epsilon ^ (1 / (5 * Cthirteen))) ^ rho =
      (|Real.log epsilon| ^ (K + cStar) * epsilon ^ (1 / (5 * Cthirteen))) ^ rho := by
    rw [Real.rpow_eq_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast (|Real.log epsilon| ^ K) rho,
      ← Real.rpow_natCast (|Real.log epsilon| ^ (K + cStar)) rho,
      ← Real.rpow_mul logNonnegative K (rho : ℝ),
      ← Real.rpow_mul logNonnegative (K + cStar) (rho : ℝ),
      ← mul_assoc, ← Real.rpow_add logPositive,
      show cStar * (rho : ℝ) + K * (rho : ℝ) = (K + cStar) * (rho : ℝ) by ring]
  have upsilonSame : initialLinkUpsilon d = upsilon d := rfl
  unfold regularClassRate
  rw [sameC, sameK, sameThirteen, upsilonSame]
  calc caseBase ^ m * Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)) *
        (epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ K * epsilon ^ (1 / (5 * Cthirteen))) ^ rho)
      = epsilon ^ (2 * upsilon d / 5) * (caseBase ^ m * (C * Delta ^ (1 / 9 : ℝ)) ^ m) *
          (Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)) *
            (|Real.log epsilon| ^ K * epsilon ^ (1 / (5 * Cthirteen))) ^ rho) := by
        ring
    _ = epsilon ^ (2 * upsilon d / 5) * (caseBase * C * Delta ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ (K + cStar) * epsilon ^ (1 / (5 * Cthirteen))) ^ rho := by
        rw [key, ← mul_pow, mul_assoc caseBase C]

/-- The numerical absorption statement of
`exists_whole_rate_numeric_absorption` at one threshold, as a predicate. -/
def NumericAbsorption (d : ℕ) (K epsilonZero : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero →
    ∀ (Delta C : ℝ), 0 < Delta → Delta ≤ 1 → 0 < C →
    ∀ (m good roots bad rho D : ℕ), 0 < rho →
    ∀ (Cthirteen Cerr : ℝ), 0 < Cthirteen → Cerr ≤ (D : ℝ) →
      (rho : ℝ) / Cthirteen - Cerr * (roots : ℝ) ≤
        halfGainExponent d good roots bad →
      |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
          epsilon ^ (upsilon d * (good : ℝ) +
            ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ))) * (C * Delta) ^ m ≤
        epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ K * epsilon ^ (1 / (5 * Cthirteen))) ^ rho *
            epsilon ^ (-(D : ℝ) * (roots : ℝ))

/-- **The scalar payment of one candidate**: the ingress root factor times
the leaf sum of (9.81) scalars, each leaf satisfying (9.51) with error
coefficient `Cerr ≤ D`, the leaf count `caseBase^m · |log ε|^(C*ρ)` and a
positive `ρ`, is at most the regular class rate at `C' = caseBase·C`,
`K' = K + C*`, `C13`, times the integer root loss `ε^(−D·h)`. -/
theorem rooted_leafSum_le_classRate {ι : Type*} [Fintype ι] {d : ℕ} (hd : 2 ≤ d)
    {K epsilonZero : ℝ} (absorb : NumericAbsorption d K epsilonZero)
    {epsilon Delta C caseBase cStar Cthirteen Cerr : ℝ} {m h rho D : ℕ}
    (classRates : ClassIntegralRateConstants)
    (sameC : classRates.C = caseBase * C) (sameK : classRates.K = K + cStar)
    (sameThirteen : classRates.C13 = Cthirteen)
    (good bad : ι → ℕ)
    (epsilonPositive : 0 < epsilon) (epsilonSmall : epsilon ≤ epsilonZero)
    (logPositive : 0 < |Real.log epsilon|)
    (deltaPositive : 0 < Delta) (deltaSmall : Delta ≤ 1) (CPositive : 0 < C)
    (rhoPositive : 0 < rho) (thirteenPositive : 0 < Cthirteen) (payment : Cerr ≤ (D : ℝ))
    (count : (Fintype.card ι : ℝ) ≤
      caseBase ^ m * Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)))
    (estimate : ∀ i, (rho : ℝ) / Cthirteen - Cerr * (h : ℝ) ≤
      halfGainExponent d (good i) h (bad i))
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ i, ENNReal.ofReal (leafScalar d epsilon C K Delta m rho (good i) (bad i))) :
    ENNReal.ofReal (epsilon ^ (h * (d - 1))) * I ≤
      ENNReal.ofReal (regularClassRate classRates d epsilon Delta m rho *
        epsilon ^ (-(D : ℝ) * (h : ℝ))) := by
  have BNonnegative : 0 ≤ epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
      (|Real.log epsilon| ^ K * epsilon ^ (1 / (5 * Cthirteen))) ^ rho *
        epsilon ^ (-(D : ℝ) * (h : ℝ)) := by positivity
  have perLeaf : ∀ i, epsilon ^ (h * (d - 1)) *
      leafScalar d epsilon C K Delta m rho (good i) (bad i) ≤
        epsilon ^ (2 * upsilon d / 5) * (C * Delta ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ K * epsilon ^ (1 / (5 * Cthirteen))) ^ rho *
            epsilon ^ (-(D : ℝ) * (h : ℝ)) := by
    intro i
    rw [rootFactor_mul_leafScalar (by omega) epsilonPositive]
    exact absorb epsilon epsilonPositive epsilonSmall Delta C deltaPositive deltaSmall CPositive
      m (good i) h (bad i) rho D rhoPositive Cthirteen Cerr thirteenPositive payment (estimate i)
  have total := ofReal_mul_sum_ofReal_le
    (fun i => leafScalar d epsilon C K Delta m rho (good i) (bad i))
    (pow_nonneg epsilonPositive.le _) BNonnegative perLeaf count
  calc ENNReal.ofReal (epsilon ^ (h * (d - 1))) * I
      ≤ ENNReal.ofReal (epsilon ^ (h * (d - 1))) *
          ∑ i, ENNReal.ofReal (leafScalar d epsilon C K Delta m rho (good i) (bad i)) :=
        mul_le_mul_right leafSum _
    _ ≤ _ := total
    _ = ENNReal.ofReal (regularClassRate classRates d epsilon Delta m rho *
          epsilon ^ (-(D : ℝ) * (h : ℝ))) := by
        rw [← leafCount_mul_absorbed_eq d logPositive classRates caseBase C K cStar Cthirteen
          Delta m rho sameC sameK sameThirteen]
        congr 1
        ring

end ScalarPayment

section OutputPayment

/-- **The regular family**: an actual qualified Proposition 9.7 Output of a
regular source input, with the leaf-sum (9.81) bound on its word and a
positive rho, pays the ingress root factor `ε^((d−1)·rootCard)`: the result
is the regular class rate (no error loss, `D = 0`). -/
theorem rooted_le_of_regularOutput {source : InitialGainMolecule} {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ}
    {input : Proposition97Qualified.QualifiedSourceInput source .regular d epsilon}
    {outputConstants : Proposition97Qualified.Constants}
    (output : Proposition97Qualified.Output outputConstants input)
    {K epsilonZero : ℝ} (absorb : NumericAbsorption d K epsilonZero)
    {C Delta : ℝ} (classRates : ClassIntegralRateConstants)
    (sameC : classRates.C = outputConstants.caseBase * C)
    (sameK : classRates.K = K + outputConstants.cStar)
    (sameThirteen : classRates.C13 = outputConstants.cThirteen)
    (epsilonPositive : 0 < epsilon) (epsilonSmall : epsilon ≤ epsilonZero)
    (logPositive : 0 < |Real.log epsilon|)
    (deltaPositive : 0 < Delta) (deltaSmall : Delta ≤ 1) (CPositive : 0 < C)
    (rhoPositive : 0 < source.definition71Rho)
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ leaf : Proposition97Qualified.Leaf output.word,
      ENNReal.ofReal (leafScalar d epsilon C K Delta
        source.molecule.data.incidence.atomCount source.definition71Rho
        (Proposition97Qualified.goodCount input output.word leaf)
        (Proposition97Qualified.badCount output.word leaf))) :
    ENNReal.ofReal (epsilon ^ (Proposition97Qualified.rootCard source * (d - 1))) * I ≤
      ENNReal.ofReal (regularClassRate classRates d epsilon Delta
        source.molecule.data.incidence.atomCount source.definition71Rho) := by
  have estimate : ∀ leaf : Proposition97Qualified.Leaf output.word,
      (source.definition71Rho : ℝ) / outputConstants.cThirteen -
          (0 : ℝ) * (Proposition97Qualified.rootCard source : ℝ) ≤
        halfGainExponent d (Proposition97Qualified.goodCount input output.word leaf)
          (Proposition97Qualified.rootCard source)
          (Proposition97Qualified.badCount output.word leaf) := by
    intro leaf
    have nineFiftyOne := output.estimate leaf
    simp only [Proposition97Qualified.NineFiftyOne, Proposition97Qualified.errorLoss,
      sub_zero] at nineFiftyOne
    unfold halfGainExponent
    rw [div_eq_inv_mul, zero_mul, sub_zero]
    exact nineFiftyOne
  have paid := rooted_leafSum_le_classRate hd absorb classRates sameC sameK sameThirteen
    (fun leaf => Proposition97Qualified.goodCount input output.word leaf)
    (fun leaf => Proposition97Qualified.badCount output.word leaf)
    epsilonPositive epsilonSmall logPositive deltaPositive deltaSmall CPositive rhoPositive
    outputConstants.cThirteen_pos (le_refl ((0 : ℕ) : ℝ)) output.leafCount
    (fun leaf => by simpa only [Nat.cast_zero] using estimate leaf) I leafSum
  simpa only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] using paid

/-- **The normalized `F^err` families**: an actual normalized-error
Proposition 9.7 Output, with the leaf-sum (9.81) bound on its word and a
positive rho, pays the ingress root factor; its error loss `C*·rootCard`
is paid by the integer root loss `D ≥ C*` of the error class rate (Part 6,
p. 90). -/
theorem rooted_le_of_normalizedErrorOutput {source : InitialGainMolecule} {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ}
    {input : Proposition97NormalizedError.SourceInput source d epsilon}
    {outputConstants : Proposition97Qualified.Constants}
    (output : Proposition97NormalizedError.Output outputConstants input)
    {K epsilonZero : ℝ} (absorb : NumericAbsorption d K epsilonZero)
    {C Delta : ℝ} (classRates : ClassIntegralRateConstants) (D : ℕ)
    (sameC : classRates.C = outputConstants.caseBase * C)
    (sameK : classRates.K = K + outputConstants.cStar)
    (sameThirteen : classRates.C13 = outputConstants.cThirteen)
    (sameD : classRates.D = (D : ℝ)) (payment : outputConstants.cStar ≤ (D : ℝ))
    (epsilonPositive : 0 < epsilon) (epsilonSmall : epsilon ≤ epsilonZero)
    (logPositive : 0 < |Real.log epsilon|)
    (deltaPositive : 0 < Delta) (deltaSmall : Delta ≤ 1) (CPositive : 0 < C)
    (rhoPositive : 0 < source.definition71Rho)
    (I : ℝ≥0∞)
    (leafSum : I ≤ ∑ leaf : Proposition97Qualified.Leaf output.word,
      ENNReal.ofReal (leafScalar d epsilon C K Delta
        source.molecule.data.incidence.atomCount source.definition71Rho
        (Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
        (Proposition97Qualified.badCount output.word leaf))) :
    ENNReal.ofReal (epsilon ^ (Proposition97Qualified.rootCard source * (d - 1))) * I ≤
      ENNReal.ofReal (errorClassRate classRates d epsilon Delta
        source.molecule.data.incidence.atomCount source.definition71Rho
        (Proposition97Qualified.rootCard source)) := by
  have estimate : ∀ leaf : Proposition97Qualified.Leaf output.word,
      (source.definition71Rho : ℝ) / outputConstants.cThirteen -
          outputConstants.cStar * (Proposition97Qualified.rootCard source : ℝ) ≤
        halfGainExponent d
          (Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
          (Proposition97Qualified.rootCard source)
          (Proposition97Qualified.badCount output.word leaf) := by
    intro leaf
    have nineFiftyOne := output.estimate leaf
    unfold Proposition97NormalizedError.NineFiftyOne at nineFiftyOne
    unfold halfGainExponent
    rw [div_eq_inv_mul]
    exact nineFiftyOne
  have paid := rooted_leafSum_le_classRate hd absorb classRates sameC sameK sameThirteen
    (fun leaf => Proposition97Qualified.goodCount input.toQualifiedSourceInput output.word leaf)
    (fun leaf => Proposition97Qualified.badCount output.word leaf)
    epsilonPositive epsilonSmall logPositive deltaPositive deltaSmall CPositive rhoPositive
    outputConstants.cThirteen_pos payment output.leafCount estimate I leafSum
  unfold errorClassRate
  rw [sameD]
  exact paid

end OutputPayment

section ScaledProduction

/-- The class-rate constants of the leaf-sum payment: per-atom constant
`2^36 · C` (the P9.7 case base times the per-atom constant of (9.81), fixed
before the layer count), analytic exponent `K + C*` (the leaf count's
logarithm), the P9.7 `C13`, and the integer root loss `D`. -/
def leafSumClassRates (C K cStar cThirteen : ℝ) (D : ℕ) (CPositive : 0 < C)
    (KNonnegative : 0 ≤ K) (cStarNonnegative : 0 ≤ cStar) (thirteenPositive : 0 < cThirteen) :
    ClassIntegralRateConstants where
  C := 68719476736 * C
  C_positive := mul_pos (by norm_num) CPositive
  K := K + cStar
  K_nonnegative := add_nonneg KNonnegative cStarNonnegative
  C13 := cThirteen
  C13_positive := thirteenPositive
  D := D
  D_nonnegative := Nat.cast_nonneg D

/-- The error root count of an actual normalized candidate with literal
roots `[1, s]` is `s`. -/
theorem rootCard_eq_of_rootLabelSet_Icc (source : InitialGainMolecule) (s : ℕ)
    (roots : source.molecule.labels.rootLabelSet source.molecule.data.layers = Finset.Icc 1 s) :
    Proposition97Qualified.rootCard source = s := by
  have count := Proposition97Qualified.q97_qualified_rootCard_eq
    (⟨Finset.Icc 1 s, roots⟩ : Proposition97Qualified.ExplicitRoots source)
  rw [count, Nat.card_Icc]
  omega

/-- **The leaf-sum producer yields the scaled rooted per-candidate rates at
the positive root sets.**  Given the datum, `C' = 2^36 · C`; given the
layer count, the P9.7 export constants (case base `2^36`, `C*`, `C13`) and
`D = ⌈C*⌉`, the class-rate family `leafSumClassRates`; given the payment
width, the minimum of the leaf-sum threshold, the numerical-absorption
threshold and half the P9.7 threshold.  Every candidate of a nonempty root
set has `rootCard = |H|` (resp. `s`) and positive rho, its P9.7 Output with
the export is supplied by `c12_prop97_export`, and its leaf sum, leaf count
and (9.51) are paid by `rooted_le_of_regularOutput` /
`rooted_le_of_normalizedErrorOutput`. -/
theorem uniformActualImageCandidateRateProducerScaledPositive_of_leafSum
    (d Gamma : ℕ) (hd : 2 ≤ d)
    (leafSum : UniformActualCandidateLeafSumProducer d Gamma hd) :
    UniformActualImageCandidateRateProducerScaledPositive d Gamma hd := by
  intro T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    leafSum T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨68719476736 * C, mul_pos (by norm_num) positiveC, ?_⟩
  intro L positiveL
  obtain ⟨K, nonnegativeK, perWidth⟩ := perL L positiveL
  obtain ⟨outputConstants, caseBase, epsilonExport, exportPositive, _exportSmall,
    regularExport, errorExport⟩ :=
    Proposition97Qualified.c12_prop97_export d L Gamma hd positiveL
  obtain ⟨D, payment⟩ := exists_nat_ge outputConstants.cStar
  have cStarNonnegative : 0 ≤ outputConstants.cStar :=
    zero_le_one.trans outputConstants.cStar_one
  refine ⟨leafSumClassRates C K outputConstants.cStar outputConstants.cThirteen D positiveC
    nonnegativeK cStarNonnegative outputConstants.cThirteen_pos, rfl, ?_⟩
  intro Delta deltaPositive deltaSmall
  obtain ⟨epsilonLeaf, leafPositive, leafRates⟩ := perWidth Delta deltaPositive deltaSmall
  obtain ⟨epsilonNumeric, numericPositive, _numericSmall, absorb⟩ :=
    exists_whole_rate_numeric_absorption d K nonnegativeK
  refine ⟨min epsilonLeaf (min epsilonNumeric (epsilonExport / 2)),
    lt_min leafPositive (lt_min numericPositive (half_pos exportPositive)), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing convention ell coveredBefore
  have smallLeaf : parameters.epsilon ≤ epsilonLeaf := small.trans (min_le_left _ _)
  have smallNumeric : parameters.epsilon ≤ epsilonNumeric :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallExport : parameters.epsilon < epsilonExport :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self exportPositive)
  have logPositive : 0 < |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have sameC : (leafSumClassRates C K outputConstants.cStar outputConstants.cThirteen D
      positiveC nonnegativeK cStarNonnegative outputConstants.cThirteen_pos).C =
        outputConstants.caseBase * C := by
    show (68719476736 : ℝ) * C = outputConstants.caseBase * C
    rw [caseBase]
  have deltaSmallOne : Delta ≤ 1 := deltaSmall.le
  obtain ⟨regularLeaf, laterLeaf, firstLeaf⟩ :=
    leafRates parameters compatible sameL sameGamma smallLeaf logSmall widthBound gridBound two
      f0 finite q regularity solution maxwellian standing convention ell coveredBefore
  refine ⟨?_, ?_, ?_⟩
  · intro H nonempty cap target candidate member
    obtain ⟨output, exported⟩ :=
      regularExport parameters compatible sameL sameGamma smallExport ell
        (actualRegularImageCandidate cap target candidate) member
        (actualRegularImageCandidateInput cap hd two f0 finite convention target candidate)
        (actualRegularImageCandidateInput_aligned cap hd two f0 finite convention target
          candidate)
    have rootEq := actualRegularImageCandidate_rootCard cap target candidate
    have profileEq := actualRegularImageCandidate_profile cap target candidate
    have atomEq : (actualRegularImageCandidate cap target candidate).molecule.data.incidence.atomCount =
        (regularImageProfile cap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (actualRegularImageCandidate cap target candidate).definition71Rho =
        (regularImageProfile cap target).2 := congrArg Prod.snd profileEq
    have rhoPositive : 0 < (actualRegularImageCandidate cap target candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho (actualRegularImageCandidate cap target candidate)
      rw [rootEq] at bound
      exact lt_of_lt_of_le nonempty.card_pos bound
    have paid := rooted_le_of_regularOutput hd output absorb _ sameC rfl rfl
      parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive _
      (regularLeaf H nonempty cap target candidate member outputConstants.toConstants output
        exported)
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid
  · intro later compatible' s positiveS rootCap target candidate member
    obtain ⟨output, exported⟩ :=
      errorExport parameters compatible sameL sameGamma smallExport ell
        (laterErrorImageCandidate hd later compatible' rootCap target candidate) member
        (laterErrorImageCandidateInput hd two f0 finite convention later compatible' rootCap
          target candidate) rfl
    obtain ⟨_aligned, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualErrorImage_input_readback later hd compatible' rootCap two f0 finite convention target
    obtain ⟨roots, profileEq, _candidateAligned⟩ := perCandidate candidate
    have rootEq := rootCard_eq_of_rootLabelSet_Icc
      (laterErrorImageCandidate hd later compatible' rootCap target candidate) s roots
    have atomEq : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).molecule.data.incidence.atomCount =
          (errorImageProfile later hd compatible' rootCap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho = (errorImageProfile later hd compatible' rootCap target).2 :=
      congrArg Prod.snd profileEq
    have rhoPositive : 0 < (laterErrorImageCandidate hd later compatible' rootCap target
        candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho
        (laterErrorImageCandidate hd later compatible' rootCap target candidate)
      rw [rootEq] at bound
      omega
    have paid := rooted_le_of_normalizedErrorOutput hd output absorb _ D sameC rfl rfl rfl payment
      parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive _
      (laterLeaf later compatible' s positiveS rootCap target candidate member
        outputConstants.toConstants output exported)
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid
  · intro first s positiveS rootCap target candidate member
    obtain ⟨output, exported⟩ :=
      errorExport parameters compatible sameL sameGamma smallExport ell
        (firstErrorImageCandidate first rootCap target candidate) member
        (firstErrorImageCandidateInput hd two f0 finite first rootCap target candidate) rfl
    obtain ⟨_aligned, _gain, _roots, _rootCount, _profile, _bounds, perCandidate⟩ :=
      actualFirstErrorAttained_input_readback first rootCap hd two f0 finite
        InitialLinkBoundaryConvention.near target
    obtain ⟨roots, profileEq, _candidateAligned⟩ := perCandidate candidate
    have rootEq := rootCard_eq_of_rootLabelSet_Icc
      (firstErrorImageCandidate first rootCap target candidate) s roots
    have atomEq : (firstErrorImageCandidate first rootCap target
        candidate).molecule.data.incidence.atomCount =
          (firstErrorAttainedProfile first rootCap target).1 := congrArg Prod.fst profileEq
    have rhoEq : (firstErrorImageCandidate first rootCap target candidate).definition71Rho =
        (firstErrorAttainedProfile first rootCap target).2 := congrArg Prod.snd profileEq
    have rhoPositive :
        0 < (firstErrorImageCandidate first rootCap target candidate).definition71Rho := by
      have bound := rootCard_le_definition71Rho
        (firstErrorImageCandidate first rootCap target candidate)
      rw [rootEq] at bound
      omega
    have paid := rooted_le_of_normalizedErrorOutput hd output absorb _ D sameC rfl rfl rfl payment
      parameters.epsilon_positive smallNumeric logPositive deltaPositive deltaSmallOne
      positiveC rhoPositive _
      (firstLeaf first s positiveS rootCap target candidate member outputConstants.toConstants
        output exported)
    rw [rootEq, atomEq, rhoEq] at paid
    exact paid

end ScaledProduction

end

end Boltzmann.Estimates.Section92ActualCandidateLeafSum
