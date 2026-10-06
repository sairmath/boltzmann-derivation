module

public import Boltzmann.HardSphere.Section5ActualRegularClassCorrelation
public import Boltzmann.HardSphere.Section5MarkedActualCorrelationProductStep
public import Boltzmann.HardSphere.Section5ActualMarginalFiniteCoordinates
public import Boltzmann.HardSphere.Section5NativeRootIntegralPhysical
public import Boltzmann.HardSphere.Section5ErrorMarkedPermutationAverage

/-!
# The original regular correlation orbit consumes the previous marked expansion

Apply the already proved component step to each ORIGINAL normalized physical
placement in the complete nonroot-permutation sum.  Transport its root AE
identity back to the same paper root configuration and retain the original
inverse factorial, absent-anchor branch and nonfull branch.

The only induction input is the previous equation-(5.40) expansion and its
input integrability, exactly as in the existing component step.  This module
does not construct that induction input.  Its residual is passed unchanged
through the same complete signed operator; it is never defined as a new
difference.  No output integrability, component identity or orbit identity
is an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators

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

section OneSplit

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Marks := {H : Finset ℕ // H ∈ (owner split small).1.labels.labelSet.powerset}

private def ownerIso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule
    (owner split small).1 :=
  (canonicalSourceSplit split).realization.retainedPhysicalIsoRetainedWithExternalRoots
    (definition510Equation526PhysicalSplit_retainedRerootStable_of_paperRoots _ roots)

private abbrev ownerRoots := definition57ExactFAtRoot_rootLabelSet_eq (owner split small)
private abbrev originalRoots :=
  (ownerIso split small roots).rootLabelSet_eq.symm.trans (ownerRoots split small)

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def ownerIntegral
    (density : Configuration d (owner split small).1.data.incidence.lineCount → ℝ)
    (head : Configuration d s) : ℝ :=
  associatedIntegralEpsilonFactor d (owner split small).1.data epsilon *
    ∫ nonroot, markedActualNativeRetainedOperator split small roots hd positive tau density
      (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot (owner split small).1 s (ownerRoots split small)
          ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

private def componentProduct
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (H : Marks split small) (head : Configuration d s) : ℝ :=
  let marked := markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)
  let componentRoots := (definition514RootConfigurationMeasurableEquiv (owner split small) H.1 d).symm
    (remark513PaperConfigurationToMoleculeRoot (owner split small).1 s (ownerRoots split small)
      ((paperConfigurationMeasurableEquiv d s).symm head))
  (associatedIntegralEpsilonFactor d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data epsilon *
    ∫ nonroot, markedActualNativeLocalOperator split small H.1 roots hd positive tau none
      (definition514CanonicalMarkedComponentEquation542Input d marked fA cumulant none)
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data)
        (componentRoots.1, nonroot))) *
  ∏ single : Definition514SingleRoot (owner split small) H.1,
    associatedIntegralEpsilonFactor d
      (definition514CanonicalSingleEmptyMarkedComponent marked single).molecule.1.data epsilon *
      ∫ nonroot, markedActualNativeLocalOperator split small H.1 roots hd positive tau (some single)
        (definition514CanonicalMarkedComponentEquation542Input d marked fA cumulant (some single))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            (definition514CanonicalSingleEmptyMarkedComponent marked single).molecule.1.data)
          (componentRoots.2 single, nonroot))

private def originalIntegral (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (head : Configuration d s) : ℝ :=
  let M := retainedCanonicalOneLayer split
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot, phaseFiberSumReal
      (fun initial => geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin hd positive tau initial tau.1)
      (fun initial => retainedNativePenroseWeight hd positive tau split small initial *
        actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
          M.molecule.data.incidence.lineCount initial)
      (assembleMoleculeConfiguration Identity.equivFin
        (remark513PaperConfigurationToMoleculeRoot M.molecule s (originalRoots split small roots)
          ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

private theorem ae_originalIntegral_eq_ownerIntegral
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d) :
    ∀ᵐ head : Configuration d s ∂volume,
      originalIntegral split small roots hd positive tau caps L f0 head =
        ownerIntegral split small roots hd positive tau
          (actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            (owner split small).1.data.incidence.lineCount) head := by
  let iso := ownerIso split small roots
  let chart : Configuration d (owner split small).1.data.incidence.lineCount ≃ᵐ
      Configuration d (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount :=
    { toEquiv := iso.dataIso.configurationEquiv d
      measurable_toFun := Measurable.of_eval (fun _ => measurable_pi_apply _)
      measurable_invFun := Measurable.of_eval (fun _ => measurable_pi_apply _) }
  have preserving : MeasurePreserving chart := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount => PhasePoint d)
      iso.dataIso.lineFinEquiv.symm using 1 <;> rfl
  let correlation := actualSignedCorrelation epsilon
    (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
  have inputs : (fun initial => correlation (owner split small).1.data.incidence.lineCount (chart.symm initial)) =ᵐ[volume]
      correlation (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount :=
    ae_actualSignedCorrelation_finiteEquiv hd positive caps parameters.Gamma tau.1 L f0 iso.dataIso.lineFinEquiv.symm
  let flow := fun initial => geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin hd positive tau initial tau.1
  let weight := retainedNativePenroseWeight hd positive tau split small
  have compared := ae_phaseFiberSumReal_comp_congr_of_null_images flow
    (fun _ null => volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (retainedCanonicalDeletion split) Identity.equivFin tau) tau.1 null)
    (fun _ initial => correlation (owner split small).1.data.incidence.lineCount (chart.symm initial))
    (fun _ initial => correlation (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount initial)
    (inputs.mono (fun _ equal _ => equal))
  have operators :
      (fun output => phaseFiberSumReal flow
        (fun initial => weight initial * correlation
          (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount initial)
        (iso.dataIso.configurationEquiv d output)) =ᵐ[volume]
      markedActualNativeRetainedOperator split small roots hd positive tau
        (correlation (owner split small).1.data.incidence.lineCount) := by
    filter_upwards [preserving.quasiMeasurePreserving.ae compared] with output same
    exact (same weight 0).symm
  have integrals := ae_actualPaperNonrootIntegral_physical iso
    (originalRoots split small roots) (ownerRoots split small) _ _ operators
  filter_upwards [integrals] with head equal
  change associatedIntegralEpsilonFactor d (retainedCanonicalOneLayer split).molecule.data epsilon * _ =
    associatedIntegralEpsilonFactor d (owner split small).1.data epsilon * _
  rw [← iso.dataIso.associatedIntegralEpsilonFactor_eq d epsilon]
  exact congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d (owner split small).1.data epsilon * value) equal

private theorem ae_originalIntegral_componentStep
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H ⊆ (owner split small).1.labels.labelSet, Integrable (cumulant.coherent.value H))
    (residual : Configuration d (owner split small).1.data.incidence.lineCount → ℝ) (residualL1 : Integrable residual)
    (expansion : ∀ᵐ initial : Configuration d (owner split small).1.data.incidence.lineCount ∂volume,
      actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
        (owner split small).1.data.incidence.lineCount initial =
        (∑ H : Marks split small, definition514MarkedEquation542Input d
          (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) fA
          (cumulant.coherent.value H.1) initial) + residual initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      originalIntegral split small roots hd positive tau caps L f0 head =
        (∑ H : Marks split small, componentProduct split small roots hd positive tau fA cumulant H head) +
        ownerIntegral split small roots hd positive tau residual head := by
  have step := pull_paper_roots (owner split small).1 (ownerRoots split small)
    (ae_actualRetainedCorrelation_epsilonIntegral_componentStep split small roots hd positive tau
      caps L f0 finite fA factorL1 cumulant previousL1 residual residualL1 expansion)
  filter_upwards [ae_originalIntegral_eq_ownerIntegral split small roots hd positive tau caps L f0, step]
    with head original marked
  exact original.trans marked.2

end OneSplit

private abbrev RegularAnchor {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511F parameters ell s) := Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset (definition537Definition511FParticleCount cls - s) cls le_rfl)

section ClassOrbit

variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
  (cls : Definition511F parameters ell s)

private abbrev orbitBase (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  regularAnchorFullSectorClass cls le_rfl anchor full permutation (definition537Definition511FParticleCount cls - s) le_rfl

private abbrev orbitPair (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  fullRegularRetainedPair (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s)) two
    (orbitBase cls anchor full permutation)

private abbrev orbitSplit (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit two (orbitPair two cls anchor full permutation)

private abbrev orbitSmall (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  fullRegularRetainedPair_regular
    (s_le_N := Nat.le_add_right s (definition537Definition511FParticleCount cls - s))
    two (orbitBase cls anchor full permutation)

private abbrev orbitRoots (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  actualRealizedPairSplit_hasPaperRoots two (orbitPair two cls anchor full permutation)

private abbrev orbitOwner (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  owner (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation)

/-- All previous subsets and all complete actual component integrals in the
original regular-class permutation average. Absent and nonfull branches are zero. -/
def actualRegularClassMarkedProducts
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ :=
  if present : Nonempty (RegularAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
        ∑ permutation : NonrootLinePermutation anchor.representative.1,
          ∑ H : Marks (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation),
            componentProduct (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation)
              (orbitRoots two cls anchor full permutation) hd positive tau fA cumulant H head
    else 0
  else 0

/-- The SAME previous residual, propagated through each original complete
signed retained operator with the original inverse factorial and paper roots. -/
def actualRegularClassPropagatedResidual
    (residual : ∀ n, Configuration d n → ℝ) (head : Configuration d s) : ℝ :=
  if present : Nonempty (RegularAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
        ∑ permutation : NonrootLinePermutation anchor.representative.1,
          ownerIntegral (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation)
            (orbitRoots two cls anchor full permutation) hd positive tau
            (residual (orbitOwner two cls anchor full permutation).1.data.incidence.lineCount) head
    else 0
  else 0

/-- Consume the fixed previous-layer induction input on the original full
regular orbit. Every permutation and previous subset remains in the result;
only one common paper-root conull set is used for this fixed input family. -/
theorem ae_actualRegularCorrelationClassTerm_markedExpansion
    (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (residual : ∀ n, Configuration d n → ℝ) (residualL1 : ∀ n, Integrable (residual n))
    (expansion : ∀ (present : Nonempty (RegularAnchor cls))
      (full : (Classical.choice present).representative.1.data.IsFull)
      (permutation : NonrootLinePermutation (Classical.choice present).representative.1),
      let split := orbitSplit two cls (Classical.choice present) full permutation
      let small := orbitSmall two cls (Classical.choice present) full permutation
      let M := owner split small
      ∀ᵐ initial : Configuration d M.1.data.incidence.lineCount ∂volume,
        actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
          M.1.data.incidence.lineCount initial =
          (∑ H : Marks split small, definition514MarkedEquation542Input d
            (markedActualInputMolecule split small H.1 (Finset.mem_powerset.mp H.2)) fA
            (cumulant.coherent.value H.1) initial) + residual M.1.data.incidence.lineCount initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualRegularCorrelationClassTerm two hd positive tau caps L f0 cls head =
        actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head +
        actualRegularClassPropagatedResidual two hd positive tau cls residual head := by
  by_cases present : Nonempty (RegularAnchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · have each := ae_all_iff.mpr (fun permutation : NonrootLinePermutation anchor.representative.1 =>
        ae_originalIntegral_componentStep
          (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation)
          (orbitRoots two cls anchor full permutation) hd positive tau caps L f0 finite fA factorL1 cumulant
          (fun H _ => previousL1 H) _ (residualL1 _) (expansion present full permutation))
      filter_upwards [each] with head law
      rw [actualRegularCorrelationClassTerm, dite_eq_left present, dite_eq_left full,
        actualRegularClassMarkedProducts, dite_eq_left present, dite_eq_left full,
        actualRegularClassPropagatedResidual, dite_eq_left present, dite_eq_left full]
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply congrArg (fun value : ℝ => definition48InverseFactorialReal
        (definition537Definition511FParticleCount cls - s) * value)
      apply Finset.sum_congr rfl
      intro permutation _
      exact law permutation
    · filter_upwards [] with head
      have notFull : ¬ (Classical.choice present).representative.1.data.IsFull := full
      rw [actualRegularCorrelationClassTerm, dite_eq_left present, dite_eq_right notFull,
        actualRegularClassMarkedProducts, dite_eq_left present, dite_eq_right notFull,
        actualRegularClassPropagatedResidual, dite_eq_left present, dite_eq_right notFull, zero_add]
  · filter_upwards [] with head
    simp only [actualRegularCorrelationClassTerm, actualRegularClassMarkedProducts,
      actualRegularClassPropagatedResidual, dite_eq_right present, zero_add]

private theorem orbitOwner_labelSet (anchor : RegularAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    (orbitOwner two cls anchor full permutation).1.labels.labelSet =
      (anchor.representative.1.relabelByNonrootPermutation permutation).labels.labelSet := by
  obtain ⟨physical⟩ := (regularAnchorFullSectorClass_native cls le_rfl anchor full permutation
    (definition537Definition511FParticleCount cls - s) le_rfl two).1
  exact ((ownerIso (orbitSplit two cls anchor full permutation)
    (orbitSmall two cls anchor full permutation) (orbitRoots two cls anchor full permutation)).symm.trans
      physical).labelSet_eq.symm

private def anchorMarksEquiv (anchor : RegularAnchor cls)
    (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset} ≃
      Marks (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation) :=
  (Equiv.subtypeEquivRight (fun _ => Finset.mem_powerset)).trans
    ((Section5ErrorMarkedPermutationAverage.marksEquiv anchor.representative.1.labels
      (anchor.representative.1.relabelByNonrootPermutation permutation).labels).trans
      (Equiv.subtypeEquivRight (fun _ => by
        rw [Finset.mem_powerset, orbitOwner_labelSet two cls anchor full permutation]
        exact Iff.rfl)))

/-- One fixed previous-label subset of the original anchor, transported through
every original permutation to its actual owner. The component integrals and
the inverse nonroot factorial are exactly those of the original class term. -/
def actualRegularAnchorMarkedOrbitProducts
    (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset})
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ :=
  definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
    ∑ permutation : NonrootLinePermutation anchor.representative.1,
      componentProduct (orbitSplit two cls anchor full permutation) (orbitSmall two cls anchor full permutation)
        (orbitRoots two cls anchor full permutation) hd positive tau fA cumulant
        (anchorMarksEquiv two cls anchor full permutation H) head

/-- Reindex all marks before the outer marked-class equivalence. This is an
exact rearrangement of the original nonconstant permutation terms, with the
same absent-anchor and nonfull branches and no assumption on individual rows. -/
theorem actualRegularClassMarkedProducts_eq_markedOrbitSum
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (head : Configuration d s) :
    actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head =
      if present : Nonempty (RegularAnchor cls) then
        let anchor := Classical.choice present
        if full : anchor.representative.1.data.IsFull then
          ∑ H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset},
            actualRegularAnchorMarkedOrbitProducts two hd positive tau cls anchor full H fA cumulant head
        else 0
      else 0 := by
  by_cases present : Nonempty (RegularAnchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · have fullChoice : (Classical.choice present).representative.1.data.IsFull := full
      simp only [actualRegularClassMarkedProducts, dite_eq_left present, dite_eq_left fullChoice]
      simp only [actualRegularAnchorMarkedOrbitProducts, ← Finset.mul_sum]
      apply congrArg (fun value : ℝ =>
        definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) * value)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro permutation _
      exact (Equiv.sum_comp (anchorMarksEquiv two cls anchor full permutation) _).symm
    · have notFullChoice : ¬ (Classical.choice present).representative.1.data.IsFull := full
      simp only [actualRegularClassMarkedProducts, dite_eq_left present, dite_eq_right notFullChoice]
  · simp only [actualRegularClassMarkedProducts, dite_eq_right present]

end ClassOrbit

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
