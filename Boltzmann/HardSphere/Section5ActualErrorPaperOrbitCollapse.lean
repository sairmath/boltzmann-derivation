module

public import Boltzmann.HardSphere.Section5ActualErrorClassMarkedBound
public import Boltzmann.HardSphere.Section5ActualMarkedClassPaperBound
public import Boltzmann.HardSphere.Section5MarkedCoordinateRelabeling

/-!
# The original error PAPER all-H average at its chosen representative

Transport the complete original PAPER root integrals before inserting a
lower-source estimate. Each previous-label subset is read through its
actual selected particle lines and the coherent cumulant. The existing
native PAPER covariance supplies the root AE equality. The original
nonroot permutation cardinality then cancels its original factorial.
Neither the propagated residual nor any geometric source weight is moved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorPaperOrbitCollapse
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics Section5GeometricCSourceWeight
open Section5MarkedCoordinateRelabeling Section5ErrorMarkedPermutationAverage
open scoped NNReal ENNReal BigOperators
noncomputable section

private abbrev Marks (M : LabeledMolecule) := {H : Finset ℕ // H ∈ M.labels.labelSet.powerset}

private def transportedMolecule {first second : LabeledMolecule}
    (iso : LabeledMoleculeIso first second) : LabeledMolecule :=
  relabel second (iso.dataIso.transportLabeling first.labels)

private def transportPhysical {first second : LabeledMolecule}
    (iso : LabeledMoleculeIso first second) :
    PhysicalLabeledMoleculeIso first (transportedMolecule iso) where
  dataIso := iso.dataIso
  label_map line := iso.dataIso.transportLabeling_apply_map first.labels line

private def markedNames {first second : LabeledMolecule}
    (iso : LabeledMoleculeIso first second) : Marks second ≃ Marks first :=
  (Equiv.subtypeEquivRight (fun _ => Finset.mem_powerset)).trans
    ((marksEquiv second.labels (transportedMolecule iso).labels).trans
      (Equiv.subtypeEquivRight (fun H => by
        rw [Finset.mem_powerset]
        exact (congrArg (fun labels : Finset ℕ => H ⊆ labels)
          (transportPhysical iso).labelSet_eq).to_iff)))

private theorem input_read {first second : LabeledMolecule}
    (iso : LabeledMoleculeIso first second) (H : Marks second)
    {d : ℕ} (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    sourceInput first (markedNames iso H).1 (Finset.mem_powerset.mp (markedNames iso H).2)
        (fun point => |factor point|) (fun root => |cumulant.value (markedNames iso H).1 root|) ∘
          iso.dataIso.configurationEquiv d =
      sourceInput second H.1 (Finset.mem_powerset.mp H.2)
        (fun point => |factor point|) (fun root => |cumulant.value H.1 root|) := by
  let names := (transportedMolecule iso).labels
  let mapped := marksEquiv second.labels names ⟨H.1, Finset.mem_powerset.mp H.2⟩
  have sameLines := selectedLines second.labels names ⟨H.1, Finset.mem_powerset.mp H.2⟩
  have prior : (fun root => |cumulant.value mapped.1 root|) =
      (fun root => |cumulant.value H.1 root|) ∘
        previousConfiguration second names H.1 mapped.1 (Finset.mem_powerset.mp H.2) mapped.2 sameLines := by
    funext root
    exact congrArg abs (cumulant.natural
      (previousLabelEquiv second names H.1 mapped.1 (Finset.mem_powerset.mp H.2) mapped.2 sameLines) root)
  have renamed := sourceInput_relabel second names H.1 mapped.1
    (Finset.mem_powerset.mp H.2) mapped.2 sameLines
    (fun point => |factor point|) (fun root => |cumulant.value H.1 root|)
  rw [← prior] at renamed
  have physical := Section5GeometricCSourceNaturality.sourceInput_physicalIso
    (transportPhysical iso) mapped.1 (Finset.mem_powerset.mp (markedNames iso H).2) mapped.2
    (fun point => |factor point|) (fun root => |cumulant.value mapped.1 root|)
  exact physical.trans renamed

private def paperIntegral {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (index : Definition57ExactPaperOAtomIndexing M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (input : Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (root : MoleculeRootConfiguration d M.molecule.data) : ℝ :=
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
      phaseFiberSumReal
        (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index initial * input initial)
        (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))

private def nativeMarkedRow {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (index : Definition57ExactPaperOAtomIndexing M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (root : MoleculeRootConfiguration d M.molecule.data) : ℝ≥0∞ :=
  ∑ H : Marks M.molecule,
    ENNReal.ofReal (paperIntegral M deleted bounds index hd positive Lambda Gamma tau
      (sourceInput M.molecule H.1 (Finset.mem_powerset.mp H.2)
        (fun point => |factor point|) (fun previous => |cumulant.value H.1 previous|)) root)

private theorem ae_nativeMarkedRow_labeledIso
    {d N K ell : ℕ} (first second : Definition57OneLayerMolecule ell)
    (firstDeleted : AllODeletedCMolecule first.molecule.data)
    (secondDeleted : AllODeletedCMolecule second.molecule.data)
    (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
    (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 K)
    (firstIndex : Definition57ExactPaperOAtomIndexing first)
    (secondIndex : Definition57ExactPaperOAtomIndexing second)
    (iso : LabeledMoleculeIso first.molecule second.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ root : MoleculeRootConfiguration d second.molecule.data ∂volume,
      nativeMarkedRow first firstDeleted firstBounds firstIndex hd positive Lambda Gamma tau factor cumulant
          (iso.dataIso.rootConfigurationMeasurableEquiv d root) =
        nativeMarkedRow second secondDeleted secondBounds secondIndex hd positive Lambda Gamma tau factor cumulant root := by
  let sourceInputH := fun H : Marks second.molecule =>
    sourceInput first.molecule (markedNames iso H).1 (Finset.mem_powerset.mp (markedNames iso H).2)
      (fun point => |factor point|) (fun previous => |cumulant.value (markedNames iso H).1 previous|)
  have each := ae_all_iff.mpr (fun H : Marks second.molecule =>
    ae_nativePaperRootIntegral_dataIso first second firstDeleted secondDeleted firstBounds secondBounds
      iso.dataIso hd positive Lambda Gamma tau firstIndex secondIndex (sourceInputH H))
  filter_upwards [each] with root good
  unfold nativeMarkedRow
  rw [← (markedNames iso).sum_comp]
  apply Finset.sum_congr rfl
  intro H _
  apply congrArg ENNReal.ofReal
  have equal := good H
  have inputs := input_read iso H factor cumulant
  change sourceInputH H ∘ iso.dataIso.configurationEquiv d = _ at inputs
  change paperIntegral first firstDeleted firstBounds firstIndex hd positive Lambda Gamma tau
      (sourceInputH H) (iso.dataIso.rootConfigurationMeasurableEquiv d root) =
    paperIntegral second secondDeleted secondBounds secondIndex hd positive Lambda Gamma tau
      (sourceInputH H ∘ iso.dataIso.configurationEquiv d) root at equal
  rw [inputs] at equal
  exact equal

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

private theorem root_read {d s : ℕ} {first second : LabeledMolecule}
    (iso : LabeledMoleculeIso first second)
    (firstRoots : first.labels.rootLabelSet first.data.layers = Finset.Icc 1 s)
    (secondRoots : second.labels.rootLabelSet second.data.layers = Finset.Icc 1 s)
    (head : Configuration d s) :
    iso.dataIso.rootConfigurationMeasurableEquiv d
        (remark513PaperConfigurationToMoleculeRoot second s secondRoots
          ((paperConfigurationMeasurableEquiv d s).symm head)) =
      remark513PaperConfigurationToMoleculeRoot first s firstRoots
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
  funext line
  rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply,
    remark513PaperConfigurationToMoleculeRoot_apply, remark513PaperConfigurationToMoleculeRoot_apply]
  apply congrArg ((paperConfigurationMeasurableEquiv d s).symm head)
  exact Subtype.ext (iso.rootLabel_map line.1 line.2)

variable {parameters : Definition57Parameters} {ell s d : ℕ}
  (cls : Definition511FError parameters ell s)

private abbrev chosen := definition511FErrorRemark513ChosenNormalizedRepresentative parameters ell s cls
private abbrev chosenOne := definition57ExactFErrorToOneLayerMolecule parameters ell s (chosen cls)

private def chosenDeletion (full : (chosen cls).1.data.IsFull) : AllODeletedCMolecule (chosen cls).1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _ (chosen cls).1.wellFormed full)

private theorem chosenBounds (line : (chosen cls).1.data.incidence.Line) :
    (chosen cls).1.labels line ∈ Finset.Icc 1 (chosen cls).1.data.incidence.particleLineNumber := by
  have member := ((chosen cls).1.labels.mem_labelSet ((chosen cls).1.labels line)).mpr ⟨line, rfl⟩
  rw [definition511FErrorChosenNormalizedRepresentative_normalized parameters ell s cls] at member
  exact member

private theorem chosenIndex : Definition57ExactPaperOAtomIndexing (chosenOne cls) :=
  definition57ExactPaperOAtomIndexing_of_forest (chosenOne cls) (chosen cls).2.1.2.2.2.2.2

/-- The complete original PAPER all-H row on the exact chosen Remark-5.13
error representative. Each summand retains its native nonroot integral
and epsilon factor; no lower-source or geometric bound is inserted. -/
def chosenErrorPaperMarkedRow (full : (chosen cls).1.data.IsFull)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (head : Configuration d s) : ℝ≥0∞ :=
  nativeMarkedRow (chosenOne cls) (chosenDeletion cls full) (chosenBounds cls) (chosenIndex cls)
    hd positive parameters.Lambda parameters.Gamma tau factor cumulant
    (remark513PaperConfigurationToMoleculeRoot (chosen cls).1 s (chosen cls).2.1.2.2.1
      ((paperConfigurationMeasurableEquiv d s).symm head))

private abbrev ErrorAnchor := Definition537PhysicalErrorTailPlacementAnchor cls
  (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
    (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

private def anchorChosenIso (anchor : ErrorAnchor cls) :
    LabeledMoleculeIso anchor.representative.1 (chosen cls).1 := by
  let M : Definition57ExactFError parameters ell s := ⟨anchor.representative.1, anchor.error.1⟩
  have sourceClass : definition511FErrorClass parameters ell s M = cls := by
    simpa only [M, definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using anchor.definition511_eq
  have targetClass := definition511FErrorClass_chosenNormalizedRepresentative parameters ell s cls
  exact Classical.choice ((definition511FErrorClass_eq_iff parameters ell s M (chosen cls)).mp
    (sourceClass.trans targetClass.symm))

private theorem chosenFull (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull) :
    (chosen cls).1.data.IsFull :=
  (anchorChosenIso cls anchor).dataIso.isFull_iff.mpr full

private abbrev orbitBase (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :=
  errorAnchorFullSectorClass cls le_rfl anchor full permutation
    (definition537Definition511FErrorParticleCount cls - s) le_rfl

private def orbitChosenIso (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    LabeledMoleculeIso (fullErrorRetainedOneLayer (orbitBase cls anchor full permutation)).molecule (chosen cls).1 :=
  (Classical.choice (errorAnchorFullSectorClass_native cls le_rfl anchor full permutation
    (definition537Definition511FErrorParticleCount cls - s) le_rfl).1).toLabeledMoleculeIso.trans
      ((anchor.representative.1.relabelByNonrootPermutationIso permutation).symm.trans
        (anchorChosenIso cls anchor))

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)

private def actualOrbitRow (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) (head : Configuration d s) : ℝ≥0∞ :=
  let retained := orbitBase cls anchor full permutation
  nativeMarkedRow (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained) (fullErrorRetainedIndex retained)
    hd positive parameters.Lambda parameters.Gamma tau factor cumulant
    (remark513PaperConfigurationToMoleculeRoot (fullErrorRetainedOneLayer retained).molecule s
      (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
      ((paperConfigurationMeasurableEquiv d s).symm head))

private theorem ae_actualOrbitRow_eq_chosen
    (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualOrbitRow cls hd positive tau factor cumulant anchor full permutation head =
        chosenErrorPaperMarkedRow cls (chosenFull cls anchor full) hd positive tau factor cumulant head := by
  let retained := orbitBase cls anchor full permutation
  let iso : LabeledMoleculeIso (fullErrorRetainedOneLayer retained).molecule
      (chosenOne cls).molecule := orbitChosenIso cls anchor full permutation
  have native := ae_nativeMarkedRow_labeledIso (fullErrorRetainedOneLayer retained) (chosenOne cls)
    (fullErrorRetainedDeletion retained) (chosenDeletion cls (chosenFull cls anchor full))
    (fullErrorRetained_labelBounds retained) (chosenBounds cls)
    (fullErrorRetainedIndex retained) (chosenIndex cls) iso
    hd positive parameters.Lambda parameters.Gamma tau factor cumulant
  have pulled := pull_paper_roots (chosen cls).1 (chosen cls).2.1.2.2.1 native
  filter_upwards [pulled] with head equal
  have read := root_read iso (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
    (chosen cls).2.1.2.2.1 head
  exact (congrArg
    (nativeMarkedRow (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
      (fullErrorRetained_labelBounds retained) (fullErrorRetainedIndex retained)
      hd positive parameters.Lambda parameters.Gamma tau factor cumulant) read.symm).trans equal

/-- The chosen all-H row with exactly the original absent/nonfull support
branches. Only the coherent marked contribution is selected here. -/
def actualErrorClassChosenPaperMarkedRow (head : Configuration d s) : ℝ≥0∞ :=
  if present : Nonempty (ErrorAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      chosenErrorPaperMarkedRow cls (chosenFull cls anchor full) hd positive tau factor cumulant head
    else 0
  else 0

/-- Every original permutation and all previous subsets are first
transported through the complete native PAPER operator. The old exact
permutation cardinality cancels the original inverse factorial, before
any lower-source estimate. The original residual is untouched. -/
theorem ae_actualErrorClassPaperMarkedRow_eq_chosen :
    ∀ᵐ head : Configuration d s ∂volume,
      actualErrorClassPaperMarkedRow hd positive tau cls factor cumulant head =
        actualErrorClassChosenPaperMarkedRow cls hd positive tau factor cumulant head := by
  by_cases present : Nonempty (ErrorAnchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · have each := ae_all_iff.mpr (fun permutation : NonrootLinePermutation anchor.representative.1 =>
        ae_actualOrbitRow_eq_chosen cls hd positive tau factor cumulant anchor full permutation)
      filter_upwards [each] with head equal
      rw [actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_left full,
        actualErrorClassChosenPaperMarkedRow, dite_eq_left present, dite_eq_left full]
      change ENNReal.ofReal (definition48InverseFactorialReal
        (definition537Definition511FErrorParticleCount cls - s)) *
          (∑ permutation : NonrootLinePermutation anchor.representative.1,
            actualOrbitRow cls hd positive tau factor cumulant anchor full permutation head) = _
      have rows : (∑ permutation : NonrootLinePermutation anchor.representative.1,
          actualOrbitRow cls hd positive tau factor cumulant anchor full permutation head) =
          (anchor.representative.1.data.layers.nonrootLineNumber.factorial : ℝ≥0∞) *
            chosenErrorPaperMarkedRow cls (chosenFull cls anchor full) hd positive tau factor cumulant head := by
        simp_rw [equal]
        simp only [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card, nsmul_eq_mul]
      have coefficient : ENNReal.ofReal (definition48InverseFactorialReal
          (definition537Definition511FErrorParticleCount cls - s)) =
          (anchor.representative.1.data.layers.nonrootLineNumber.factorial : ℝ≥0∞)⁻¹ := by
        calc
          _ = ENNReal.ofReal (definition48InverseFactorialReal
              anchor.representative.1.data.layers.nonrootLineNumber) :=
            (congrArg (fun count => ENNReal.ofReal (definition48InverseFactorialReal count))
              anchor.nonrootLineNumber_eq_definition511ParticleCount_sub).symm
          _ = _ := by
            rw [definition48InverseFactorialReal_eq,
              ENNReal.ofReal_inv_of_pos (by exact_mod_cast (Nat.factorial_pos
                anchor.representative.1.data.layers.nonrootLineNumber)), ENNReal.ofReal_natCast]
      rw [rows, coefficient]
      exact ENNReal.inv_mul_cancel_left
        (by exact_mod_cast Nat.factorial_ne_zero anchor.representative.1.data.layers.nonrootLineNumber)
        (ENNReal.natCast_ne_top _)
    · have absentFull : ¬(Classical.choice present).representative.1.data.IsFull := full
      exact Filter.Eventually.of_forall (fun head => by
        simp only [actualErrorClassPaperMarkedRow, actualErrorClassChosenPaperMarkedRow,
          dite_eq_left present]
        rw [dite_eq_right absentFull, dite_eq_right absentFull])
  · exact Filter.Eventually.of_forall (fun head => by
      simp only [actualErrorClassPaperMarkedRow, actualErrorClassChosenPaperMarkedRow, dite_eq_right present])

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorPaperOrbitCollapse

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorPaperOrbitCollapse
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics Section5GeometricCSourceWeight
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- The original complete PAPER permutation average is the all-H PAPER row
of its actual identity-permutation retained endpoint. This reads the same
native integral before applying any previous-source induction estimate. -/
theorem ae_actualErrorClassPaperMarkedRow_eq_identity
    {parameters : Definition57Parameters} {ell s d : ℕ}
    (cls : Definition511FError parameters ell s)
    (present : Nonempty (ErrorAnchor cls))
    (full : (Classical.choice present).representative.1.data.IsFull)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    let retained := orbitBase cls (Classical.choice present) full 1
    let M := fullErrorRetainedOneLayer retained
    ∀ᵐ head : Configuration d s ∂volume,
      actualErrorClassPaperMarkedRow hd positive tau cls factor cumulant head =
        ∑ H : {H : Finset ℕ // H ∈ M.molecule.labels.labelSet.powerset},
          ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data epsilon *
            ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
              phaseFiberSumReal
                (fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
                  Identity.equivFin hd positive tau initial tau.1)
                (fun initial => canonicalNativePaperWeight M (fullErrorRetainedDeletion retained)
                    (fullErrorRetained_labelBounds retained) hd positive
                    parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained) initial *
                  sourceInput M.molecule H.1 (Finset.mem_powerset.mp H.2)
                    (fun point => |factor point|) (fun root => |cumulant.value H.1 root|) initial)
                (assembleMoleculeConfiguration Identity.equivFin
                  (remark513PaperConfigurationToMoleculeRoot M.molecule s
                    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
                    ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))) := by
  have collapsed := ae_actualErrorClassPaperMarkedRow_eq_chosen cls hd positive tau factor cumulant
  have identity := ae_actualOrbitRow_eq_chosen cls hd positive tau factor cumulant
    (Classical.choice present) full 1
  filter_upwards [collapsed, identity] with head average row
  rw [actualErrorClassChosenPaperMarkedRow, dite_eq_left present, dite_eq_left full] at average
  exact average.trans row.symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualErrorPaperOrbitCollapse
