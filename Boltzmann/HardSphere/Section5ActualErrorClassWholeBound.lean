module

public import Boltzmann.HardSphere.Section5ActualFullErrorSourcePaperSum
public import Boltzmann.HardSphere.Section5ActualErrorSplit

/-!
# The original exceptional class average consumes complete lower sources

Every original permutation and every previous-label subset is retained.
The proved finite PAPER prior comparison is pulled through the same root
chart and summed with the unchanged inverse factorial. This is the actual
class consumer before the separate target reindexing and orbit comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorClassWholeBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5ActualFullSourcePaperSum Section5ActualFullErrorSourcePaperSum
open Section5ActualFullErrorPaperPriorSum
open scoped BigOperators ENNReal NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {d s : ℕ}
  (two : 2 ≤ ell.1)

private def prefixLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega,
    (Nat.sub_le ell.1 1).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0),
    leaf.Edge → InitialLinkBoundaryConvention)

private abbrev ErrorAnchor
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  Definition537PhysicalErrorTailPlacementAnchor cls
    (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

variable (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)

private abbrev orbitBase (anchor : ErrorAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  errorAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FErrorParticleCount cls - s) le_rfl

private abbrev orbitMolecule (anchor : ErrorAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  (fullErrorRetainedOneLayer (orbitBase cls anchor full permutation)).molecule

private abbrev Marks (anchor : ErrorAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  {H : Finset ℕ // H ∈ (orbitMolecule cls anchor full permutation).labels.labelSet.powerset}

private abbrev orbitRoots (anchor : ErrorAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  (fullErrorRetainedRepresentative_conditions (orbitBase cls anchor full permutation)).1.1.1.2.2.1

private def readRoot (anchor : ErrorAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (head : Configuration d s) :=
  remark513PaperConfigurationToMoleculeRoot (orbitMolecule cls anchor full permutation) s
    (orbitRoots cls anchor full permutation) ((paperConfigurationMeasurableEquiv d s).symm head)

private theorem pull_roots {s : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    {P : MoleculeRootConfiguration d M.data → Prop} (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume,
      P (remark513PaperConfigurationToMoleculeRoot M s roots
        ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  let index := (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)
  have pulled := (volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d)
    index.symm).quasiMeasurePreserving.ae good
  filter_upwards [pulled] with head law
  have read : MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm head =
      remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  exact read ▸ law

private theorem mark_positive (anchor : ErrorAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (H : Marks cls anchor full permutation) : ∀ label ∈ H.1, 1 ≤ label := by
  intro label member
  have included := Finset.mem_powerset.mp H.2
  obtain ⟨line, named⟩ := ((orbitMolecule cls anchor full permutation).labels.mem_labelSet label).mp
    (included member)
  rw [← named]
  exact (Finset.mem_Icc.mp (fullErrorRetained_labelBounds (orbitBase cls anchor full permutation) line)).1

private def orbitWholeRow (anchor : ErrorAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (head : Configuration d s) : ℝ≥0∞ :=
  ∑ H : Marks cls anchor full permutation,
    fullErrorSourceWholeSum two (orbitBase cls anchor full permutation) H.1
      (Finset.mem_powerset.mp H.2) hd positive tau fA boundaries
      (readRoot cls anchor full permutation head)

/-- The complete lower-source whole-Q row for the actual exceptional class,
with all original permutations, all previous subsets and the original `1/q!`.
No orbit invariance or target-fiber multiplicity is assumed here. -/
def actualErrorClassWholeSourceRow (head : Configuration d s) : ℝ≥0∞ :=
  if present : Nonempty (ErrorAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      ENNReal.ofReal (definition48InverseFactorialReal
        (definition537Definition511FErrorParticleCount cls - s)) *
          ∑ permutation : NonrootLinePermutation anchor.representative.1,
            orbitWholeRow two hd positive tau fA boundaries cls anchor full permutation head
    else 0
  else 0

variable (small : epsilon ≤ 1)
  (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
  (terminalCap : 1 ≤ parameters.Lambda ell.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))
  (cumulant : Definition514RelabelingCoherentCumulant d)
  (inductionBound : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.value H root| ≤ fullSourcePaperSum parameters (prefixLayer two)
        hd positive tau fA boundaries H positiveH root)

include small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 inductionBound in
/-- The original PAPER class row is bounded by the complete actual whole-Q
source row. The sole cumulant estimate is the previous-layer PAPER induction
bound; the geometric row is derived from the proved genuine history L1. -/
theorem ae_actualErrorClassPaperMarkedRow_le_wholeSourceRow :
    ∀ᵐ head : Configuration d s ∂volume,
      actualErrorClassPaperMarkedRow hd positive tau cls
        (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head ≤
      actualErrorClassWholeSourceRow two hd positive tau fA boundaries cls head := by
  by_cases present : Nonempty (ErrorAnchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · have each (permutation : NonrootLinePermutation anchor.representative.1)
          (H : Marks cls anchor full permutation) :=
        pull_roots (orbitMolecule cls anchor full permutation) (orbitRoots cls anchor full permutation)
          (ae_fullErrorPaperPriorIntegral_le_wholeSourceSum two
            (orbitBase cls anchor full permutation) H.1 (Finset.mem_powerset.mp H.2)
            (mark_positive cls anchor full permutation H) hd positive tau fA boundaries
            small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1
            (cumulant.value H.1) (inductionBound H.1 (mark_positive cls anchor full permutation H)))
      have all := ae_all_iff.mpr (fun permutation : NonrootLinePermutation anchor.representative.1 =>
        ae_all_iff.mpr (each permutation))
      filter_upwards [all] with head bounded
      rw [actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_left full,
        actualErrorClassWholeSourceRow, dite_eq_left present, dite_eq_left full]
      apply mul_le_mul_right _ _
      apply Finset.sum_le_sum
      intro permutation _
      exact Finset.sum_le_sum (fun H _ => bounded permutation H)
    · filter_upwards [] with head
      have notFull : ¬ (Classical.choice present).representative.1.data.IsFull := full
      rw [actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_right notFull,
        actualErrorClassWholeSourceRow, dite_eq_left present, dite_eq_right notFull]
  · filter_upwards [] with head
    rw [actualErrorClassPaperMarkedRow, dite_eq_right present,
      actualErrorClassWholeSourceRow, dite_eq_right present]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorClassWholeBound

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorClassWholeBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Section5ActualFullSourcePaperSum Section5ActualErrorSplit
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- The unchanged first error consumes the complete whole-source class row.
Its previous native expansion and PAPER cumulant estimate are precisely the
induction data; all original orbit and marking sums remain in the conclusion. -/
theorem ae_actualNextErrorOne_le_wholeSourceRows
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {d s : ℕ} (two : 2 ≤ ell.1) (twoCap : 2 ≤ parameters.Lambda ell.1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0),
      leaf.Edge → InitialLinkBoundaryConvention)
    (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
    (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (residual : ∀ N, Configuration d N → ℝ) (residualL1 : ∀ N, Integrable (residual N))
    (previousExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive parameters.Lambda parameters.Gamma tau.1
            (ell.1 - 1) f0) N initial =
        actualCoherentTensorDensity N (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial)
    (inductionBound : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
      ∀ᵐ root : LabelConfiguration d H ∂volume,
        |cumulant.coherent.value H root| ≤ fullSourcePaperSum parameters (prefixLayer two)
          hd positive tau fA boundaries H positiveH root) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualNextErrorOne
        (parameters := parameters.definition57ParametersAt ell) (ell := ell.1)
        twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual head| ≤
      ∑' cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
        actualErrorClassWholeSourceRow two hd positive tau fA boundaries cls head := by
  letI : Finite (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
    definition511FError_finite
  letI : Fintype (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
    Fintype.ofFinite _
  have capPositive : ∀ layer, 1 ≤ layer → layer ≤ ell.1 - 1 → 1 ≤ parameters.Lambda layer := by
    intro layer positive bounded
    exact prefixCap ⟨layer, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩
  have capNext : parameters.Lambda (ell.1 - 1 + 1) =
      (parameters.definition57ParametersAt ell).Lambda := by
    change parameters.Lambda (ell.1 - 1 + 1) = parameters.Lambda ell.1
    congr 1
    omega
  have first := ae_actualNextErrorOne_paperMarkedBound
    (parameters := parameters.definition57ParametersAt ell) (ell := ell.1) (s := s)
    twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual
    (Finset.mem_Icc.mp ell.2).1 capPositive capNext finite
    (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) terminalFactorL1
    cumulant previousL1 residualL1 previousExpansion
  have each := ae_all_iff.mpr (fun cls : Definition511FError
      (parameters.definition57ParametersAt ell) ell.1 s =>
    ae_actualErrorClassPaperMarkedRow_le_wholeSourceRow two hd positive tau fA boundaries cls
      small prefixCap (by omega : 1 ≤ parameters.Lambda ell.1) f0 finite initialL1
      prefixFactorL1 terminalFactorL1 cumulant.coherent inductionBound)
  filter_upwards [first, each] with head firstBound classBounds
  simp only [tsum_fintype] at firstBound ⊢
  exact firstBound.trans (Finset.sum_le_sum (fun cls _ => classBounds cls))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorClassWholeBound
