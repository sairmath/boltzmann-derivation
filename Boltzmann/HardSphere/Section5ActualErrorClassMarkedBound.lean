module

public import Boltzmann.HardSphere.Section5FullErrorNativeMarkedExpansion
public import Boltzmann.HardSphere.Section5ErrorMarkedPositivePhysical

/-!
# The original error-class orbit consumes the previous marked expansion

Apply the proved native marked bound to every original full error placement,
then transport each positive marked row to its physically matching original
anchor permutation. The complete ALL-H permutation average has coefficient
one with the original inverse factorial, including infinite positive rows.

The residual is the original absolute input residual in every actual native
paper operator. Its complete permutation average is retained separately;
no residual coherence or symmetry is required. Absent and nonfull anchors
keep their original zero branches. Input L1 and the previous (5.40) identity
are the induction hypotheses; current output L1 and geometric measurability
are not premises.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open Section5GeometricCSourceWeight Section5ErrorMarkedPositivePermutationAverage
open scoped NNReal BigOperators ENNReal
noncomputable section

private theorem pull_paper_roots {d s : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    {P : MoleculeRootConfiguration d M.data → Prop} (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume, P (remark513PaperConfigurationToMoleculeRoot M s roots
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

private theorem ofReal_sum_le {I : Type*} [Fintype I] (term : I → ℝ) :
    ENNReal.ofReal (∑ i, term i) ≤ ∑ i, ENNReal.ofReal (term i) := by
  have bound (indices : Finset I) :
      ENNReal.ofReal (∑ i ∈ indices, term i) ≤ ∑ i ∈ indices, ENNReal.ofReal (term i) := by
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, ENNReal.ofReal_zero, le_refl]
    | @insert i indices absent ih =>
      rw [Finset.sum_insert absent, Finset.sum_insert absent]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  exact bound Finset.univ

private abbrev ErrorAnchor {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511FError parameters ell s) := Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
  (cls : Definition511FError parameters ell s)

private abbrev anchorMolecule (anchor : ErrorAnchor cls) : Definition57ExactFError parameters ell s :=
  ⟨anchor.representative.1, anchor.error.1⟩

private def anchorDeletion (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull) :
    AllODeletedCMolecule anchor.representative.1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _ anchor.representative.1.wellFormed full)

private abbrev orbitBase (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  errorAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FErrorParticleCount cls - s) le_rfl

private abbrev orbitMolecule (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  (fullErrorRetainedOneLayer (orbitBase cls anchor full permutation)).molecule

private abbrev OrbitMarks (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  {H : Finset ℕ // H ∈ (orbitMolecule cls anchor full permutation).labels.labelSet.powerset}

private abbrev orbitRoots (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  (fullErrorRetainedRepresentative_conditions (orbitBase cls anchor full permutation)).1.1.1.2.2.1

private def orbitNativeIntegral (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (input : Configuration d (orbitMolecule cls anchor full permutation).data.incidence.lineCount → ℝ)
    (head : Configuration d s) : ℝ :=
  let base := orbitBase cls anchor full permutation
  let M := fullErrorRetainedOneLayer base
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
      phaseFiberSumReal (fun initial => geometricTrajectory (fullErrorRetainedDeletion base)
        Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight M (fullErrorRetainedDeletion base)
          (fullErrorRetained_labelBounds base) hd positive parameters.Lambda parameters.Gamma tau
          (fullErrorRetainedIndex base) initial * input initial)
        (assembleMoleculeConfiguration Identity.equivFin
          (remark513PaperConfigurationToMoleculeRoot M.molecule s (orbitRoots cls anchor full permutation)
            ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

private def orbitMarkedRow (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ≥0∞ :=
  let base := orbitBase cls anchor full permutation
  let M := orbitMolecule cls anchor full permutation
  ∑ H : OrbitMarks cls anchor full permutation,
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.data epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d M.data, ENNReal.ofReal
        (geometricUnsignedOperator (fullErrorRetainedDeletion base) Identity.equivFin hd positive tau
          (sourceInput M H.1 (Finset.mem_powerset.mp H.2) (fun point => |factor point|)
            (fun previous => |cumulant.value H.1 previous|))
          (assembleMoleculeConfiguration Identity.equivFin
            (remark513PaperConfigurationToMoleculeRoot M s (orbitRoots cls anchor full permutation)
              ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))))

private def anchorMarkedRow (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ≥0∞ :=
  positiveMarkedPermutationRow (anchorMolecule cls anchor) (anchorDeletion cls anchor full)
    hd positive tau factor cumulant permutation
    (remark513PaperConfigurationToMoleculeRoot anchor.representative.1 s
      (anchorMolecule cls anchor).2.1.2.2.1 ((paperConfigurationMeasurableEquiv d s).symm head))

private theorem ae_orbit_marked_bound
    (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (capPositive : 1 ≤ parameters.Lambda) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.value H))
    (residual : ∀ n, Configuration d n → ℝ) (residualL1 : ∀ n, Integrable (residual n))
    (expansion : ∀ᵐ initial : Configuration d (orbitMolecule cls anchor full permutation).data.incidence.lineCount ∂volume,
      actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial =
        (∑ H : OrbitMarks cls anchor full permutation,
          sourceInput (orbitMolecule cls anchor full permutation) H.1 (Finset.mem_powerset.mp H.2)
            factor (cumulant.value H.1) initial) +
          residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
        (fun initial => |actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
          (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head) ≤
      anchorMarkedRow hd positive tau cls anchor full permutation factor cumulant head +
        ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
          (fun initial => |residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head) := by
  let base := orbitBase cls anchor full permutation
  have native := pull_paper_roots (orbitMolecule cls anchor full permutation) (orbitRoots cls anchor full permutation)
    (ae_fullErrorNativeCorrelation_markedExpansion_majorant base hd positive tau capPositive caps L f0 finite
      factor factorL1 cumulant.value (fun H => previousL1 H.1) _ (residualL1 _) expansion)
  obtain ⟨iso⟩ := (errorAnchorFullSectorClass_native cls le_rfl anchor full permutation
    (definition537Definition511FErrorParticleCount cls - s) le_rfl).1
  have physical := ae_fullErrorMarkedPositiveRow_physicalPermutation base (anchorMolecule cls anchor)
    permutation iso (anchorDeletion cls anchor full) hd positive tau
  filter_upwards [native, physical] with head bounded transported
  change ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
      (fun initial => |actualSignedCorrelation epsilon
        (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head) ≤
    orbitMarkedRow hd positive tau cls anchor full permutation factor cumulant head +
      ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
        (fun initial => |residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head) at bounded
  have rowEq : orbitMarkedRow hd positive tau cls anchor full permutation factor cumulant head =
      anchorMarkedRow hd positive tau cls anchor full permutation factor cumulant head := transported factor cumulant
  exact rowEq ▸ bounded

/-- The coefficient-one ALL-H positive row of the actual original error
anchor, retaining its absent and nonfull zero branches. The deletion is
chosen internally from the proved full-molecule existence theorem. -/
def actualErrorClassMarkedPositiveRow
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ≥0∞ :=
  if present : Nonempty (ErrorAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      anchorMarkedRow hd positive tau cls anchor full 1 factor cumulant head
    else 0
  else 0

/-- The original absolute residual in EVERY actual error-permutation native
paper operator, with the original inverse factorial. No permutation of the
residual input is identified with another. -/
def actualErrorClassPropagatedAbsoluteResidual
    (residual : ∀ n, Configuration d n → ℝ) (head : Configuration d s) : ℝ≥0∞ :=
  if present : Nonempty (ErrorAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      ENNReal.ofReal (definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s)) *
        ∑ permutation : NonrootLinePermutation anchor.representative.1,
          ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
            (fun initial => |residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head)
    else 0
  else 0

/-- The original complete error correlation orbit is bounded by its
coefficient-one marked positive row and the unchanged complete absolute
residual orbit. Only the previous-layer input expansion and genuine input
L1 are consumed; all original marks and nonroot permutations remain. -/
theorem ae_actualErrorCorrelationClassTerm_markedBound
    (capPositive : 1 ≤ parameters.Lambda) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.value H))
    (residual : ∀ n, Configuration d n → ℝ) (residualL1 : ∀ n, Integrable (residual n))
    (expansion : ∀ (present : Nonempty (ErrorAnchor cls))
      (full : (Classical.choice present).representative.1.data.IsFull)
      (permutation : NonrootLinePermutation (Classical.choice present).representative.1),
      let M := orbitMolecule cls (Classical.choice present) full permutation
      ∀ᵐ initial : Configuration d M.data.incidence.lineCount ∂volume,
        actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
          M.data.incidence.lineCount initial =
          (∑ H : OrbitMarks cls (Classical.choice present) full permutation,
            sourceInput M H.1 (Finset.mem_powerset.mp H.2) factor (cumulant.value H.1) initial) +
            residual M.data.incidence.lineCount initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal (actualErrorCorrelationClassTerm hd positive tau caps L f0 cls head) ≤
        actualErrorClassMarkedPositiveRow hd positive tau cls factor cumulant head +
        actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head := by
  by_cases present : Nonempty (ErrorAnchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · have each := ae_all_iff.mpr (fun permutation : NonrootLinePermutation anchor.representative.1 =>
        ae_orbit_marked_bound hd positive tau caps L f0 cls anchor full permutation capPositive finite
          factor factorL1 cumulant previousL1 residual residualL1 (expansion present full permutation))
      filter_upwards [each] with head law
      let q := definition537Definition511FErrorParticleCount cls - s
      let coefficient := ENNReal.ofReal (definition48InverseFactorialReal q)
      let correlation (permutation : NonrootLinePermutation anchor.representative.1) :=
        orbitNativeIntegral hd positive tau cls anchor full permutation
          (fun initial => |actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head
      let marked (permutation : NonrootLinePermutation anchor.representative.1) :=
        anchorMarkedRow hd positive tau cls anchor full permutation factor cumulant head
      let remainder (permutation : NonrootLinePermutation anchor.representative.1) :=
        ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
          (fun initial => |residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head)
      have average : coefficient * (∑ permutation, marked permutation) = marked 1 := by
        have identity := positiveMarkedPermutationAverage_eq_identity (anchorMolecule cls anchor)
          (anchorDeletion cls anchor full) hd positive tau factor cumulant
          (remark513PaperConfigurationToMoleculeRoot anchor.representative.1 s
            (anchorMolecule cls anchor).2.1.2.2.1 ((paperConfigurationMeasurableEquiv d s).symm head))
        change ENNReal.ofReal (definition48InverseFactorialReal anchor.representative.1.data.layers.nonrootLineNumber) *
          (∑ permutation, marked permutation) = marked 1 at identity
        rw [anchor.nonrootLineNumber_eq_definition511ParticleCount_sub] at identity
        exact identity
      rw [actualErrorCorrelationClassTerm, dite_eq_left present, dite_eq_left full,
        actualErrorClassMarkedPositiveRow, dite_eq_left present, dite_eq_left full,
        actualErrorClassPropagatedAbsoluteResidual, dite_eq_left present, dite_eq_left full]
      change ENNReal.ofReal (definition48InverseFactorialReal q * ∑ permutation, correlation permutation) ≤
        marked 1 + coefficient * ∑ permutation, remainder permutation
      rw [ENNReal.ofReal_mul (show 0 ≤ definition48InverseFactorialReal q from ENNReal.toReal_nonneg)]
      calc
        _ ≤ coefficient * ∑ permutation, ENNReal.ofReal (correlation permutation) :=
          mul_le_mul_right (ofReal_sum_le correlation) coefficient
        _ ≤ coefficient * ∑ permutation, (marked permutation + remainder permutation) :=
          mul_le_mul_right (Finset.sum_le_sum (fun permutation _ => law permutation)) coefficient
        _ = coefficient * (∑ permutation, marked permutation) + coefficient * ∑ permutation, remainder permutation := by
          rw [Finset.sum_add_distrib, mul_add]
        _ = _ := by rw [average]
    · filter_upwards [] with head
      have notFull : ¬ (Classical.choice present).representative.1.data.IsFull := full
      rw [actualErrorCorrelationClassTerm, dite_eq_left present, dite_eq_right notFull,
        actualErrorClassMarkedPositiveRow, dite_eq_left present, dite_eq_right notFull,
        actualErrorClassPropagatedAbsoluteResidual, dite_eq_left present, dite_eq_right notFull]
      simp only [ENNReal.ofReal_zero, zero_add, le_refl]
  · filter_upwards [] with head
    simp only [actualErrorCorrelationClassTerm, actualErrorClassMarkedPositiveRow,
      actualErrorClassPropagatedAbsoluteResidual, dite_eq_right present, ENNReal.ofReal_zero, zero_add, le_refl]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological



namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics Section5GeometricCSourceWeight
open scoped NNReal BigOperators ENNReal

noncomputable section

variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
  (cls : Definition511FError parameters ell s)

private def orbitPaperMarkedRow
    (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ≥0∞ :=
  ∑ H : OrbitMarks cls anchor full permutation,
    ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
      (sourceInput (orbitMolecule cls anchor full permutation) H.1 (Finset.mem_powerset.mp H.2)
        (fun point => |factor point|) (fun previousRoot => |cumulant.value H.1 previousRoot|)) head)

private theorem ae_orbit_paper_marked_bound
    (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1)
    (capPositive : 1 ≤ parameters.Lambda) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.value H))
    (residual : ∀ n, Configuration d n → ℝ) (residualL1 : ∀ n, Integrable (residual n))
    (expansion : ∀ᵐ initial : Configuration d (orbitMolecule cls anchor full permutation).data.incidence.lineCount ∂volume,
      actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial =
        (∑ H : OrbitMarks cls anchor full permutation,
          sourceInput (orbitMolecule cls anchor full permutation) H.1 (Finset.mem_powerset.mp H.2)
            factor (cumulant.value H.1) initial) +
          residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
        (fun initial => |actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
          (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head) ≤
        orbitPaperMarkedRow hd positive tau cls anchor full permutation factor cumulant head +
          ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
            (fun initial => |residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head) := by
  let base := orbitBase cls anchor full permutation
  have native := pull_paper_roots (orbitMolecule cls anchor full permutation)
    (orbitRoots cls anchor full permutation)
    (ae_fullErrorNativeCorrelation_paperMarkedExpansion_majorant base hd positive tau
      capPositive caps L f0 finite factor factorL1 cumulant.value (fun H => previousL1 H.1)
      _ (residualL1 _) expansion)
  filter_upwards [native] with head bounded
  let correlation := orbitNativeIntegral hd positive tau cls anchor full permutation
    (fun initial => |actualSignedCorrelation epsilon
      (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
      (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head
  let marked := fun H : OrbitMarks cls anchor full permutation =>
    orbitNativeIntegral hd positive tau cls anchor full permutation
      (sourceInput (orbitMolecule cls anchor full permutation) H.1 (Finset.mem_powerset.mp H.2)
        (fun point => |factor point|) (fun previousRoot => |cumulant.value H.1 previousRoot|)) head
  let remainder := orbitNativeIntegral hd positive tau cls anchor full permutation
    (fun initial => |residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head
  change correlation ≤ (∑ H, marked H) + remainder at bounded
  change ENNReal.ofReal correlation ≤ (∑ H, ENNReal.ofReal (marked H)) + ENNReal.ofReal remainder
  exact (ENNReal.ofReal_le_ofReal bounded).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (ofReal_sum_le marked) le_rfl))

/-- The actual exceptional PAPER all-mark row with the original nonroot
permutation average and inverse factorial. Both absent and nonfull anchor
branches are zero. No geometric comparison or permutation collapse occurs. -/
def actualErrorClassPaperMarkedRow
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ≥0∞ :=
  if present : Nonempty (ErrorAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      ENNReal.ofReal (definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s)) *
        ∑ permutation : NonrootLinePermutation anchor.representative.1,
          orbitPaperMarkedRow hd positive tau cls anchor full permutation factor cumulant head
    else 0
  else 0

/-- Bound the original error-correlation class by its complete PAPER all-H
permutation row and its unchanged propagated absolute residual. -/
theorem ae_actualErrorCorrelationClassTerm_paperMarkedBound
    (capPositive : 1 ≤ parameters.Lambda) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.value H))
    (residual : ∀ n, Configuration d n → ℝ) (residualL1 : ∀ n, Integrable (residual n))
    (expansion : ∀ (present : Nonempty (ErrorAnchor cls))
      (full : (Classical.choice present).representative.1.data.IsFull)
      (permutation : NonrootLinePermutation (Classical.choice present).representative.1),
      let M := orbitMolecule cls (Classical.choice present) full permutation
      ∀ᵐ initial : Configuration d M.data.incidence.lineCount ∂volume,
        actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
          M.data.incidence.lineCount initial =
          (∑ H : OrbitMarks cls (Classical.choice present) full permutation,
            sourceInput M H.1 (Finset.mem_powerset.mp H.2) factor (cumulant.value H.1) initial) +
            residual M.data.incidence.lineCount initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal (actualErrorCorrelationClassTerm hd positive tau caps L f0 cls head) ≤
        actualErrorClassPaperMarkedRow hd positive tau cls factor cumulant head +
          actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head := by
  by_cases present : Nonempty (ErrorAnchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · have each := ae_all_iff.mpr (fun permutation : NonrootLinePermutation anchor.representative.1 =>
        ae_orbit_paper_marked_bound hd positive tau caps L f0 cls anchor full permutation capPositive finite
          factor factorL1 cumulant previousL1 residual residualL1 (expansion present full permutation))
      filter_upwards [each] with head law
      let q := definition537Definition511FErrorParticleCount cls - s
      let coefficient := ENNReal.ofReal (definition48InverseFactorialReal q)
      let correlation (permutation : NonrootLinePermutation anchor.representative.1) :=
        orbitNativeIntegral hd positive tau cls anchor full permutation
          (fun initial => |actualSignedCorrelation epsilon
            (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head
      let marked (permutation : NonrootLinePermutation anchor.representative.1) :=
        orbitPaperMarkedRow hd positive tau cls anchor full permutation factor cumulant head
      let remainder (permutation : NonrootLinePermutation anchor.representative.1) :=
        ENNReal.ofReal (orbitNativeIntegral hd positive tau cls anchor full permutation
          (fun initial => |residual (orbitMolecule cls anchor full permutation).data.incidence.lineCount initial|) head)
      rw [actualErrorCorrelationClassTerm, dite_eq_left present, dite_eq_left full,
        actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_left full,
        actualErrorClassPropagatedAbsoluteResidual, dite_eq_left present, dite_eq_left full]
      change ENNReal.ofReal (definition48InverseFactorialReal q * ∑ permutation, correlation permutation) ≤
        coefficient * (∑ permutation, marked permutation) + coefficient * ∑ permutation, remainder permutation
      rw [ENNReal.ofReal_mul (show 0 ≤ definition48InverseFactorialReal q from ENNReal.toReal_nonneg)]
      calc
        _ ≤ coefficient * ∑ permutation, ENNReal.ofReal (correlation permutation) :=
          mul_le_mul_right (ofReal_sum_le correlation) coefficient
        _ ≤ coefficient * ∑ permutation, (marked permutation + remainder permutation) :=
          mul_le_mul_right (Finset.sum_le_sum (fun permutation _ => law permutation)) coefficient
        _ = _ := by rw [Finset.sum_add_distrib, mul_add]
    · filter_upwards [] with head
      have notFull : ¬ (Classical.choice present).representative.1.data.IsFull := full
      rw [actualErrorCorrelationClassTerm, dite_eq_left present, dite_eq_right notFull,
        actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_right notFull,
        actualErrorClassPropagatedAbsoluteResidual, dite_eq_left present, dite_eq_right notFull]
      simp only [ENNReal.ofReal_zero, zero_add, le_refl]
  · filter_upwards [] with head
    simp only [actualErrorCorrelationClassTerm, actualErrorClassPaperMarkedRow,
      actualErrorClassPropagatedAbsoluteResidual, dite_eq_right present, ENNReal.ofReal_zero, zero_add, le_refl]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
