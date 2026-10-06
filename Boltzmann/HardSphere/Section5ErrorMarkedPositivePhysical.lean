module

public import Boltzmann.HardSphere.Section5ErrorMarkedPositivePermutationAverage
public import Boltzmann.HardSphere.Section5ActualErrorClassCorrelation

/-!
# Actual error marked positive rows in the same physical root coordinates

The actual full retained error molecule is transported to the physically
matching permutation of an original error representative. The complete
ALL-H geometric positive row keeps each input, its nonroot volume and its
epsilon factor. Native operator naturality and the genuine nonroot measure
equivalence transport each positive integral, including infinite values.

One original paper-root conull set precedes every factor and coherent
cumulant. The supplied physical isomorphism is exactly the one produced by
the existing errorAnchorFullSectorClass_native reader (and by the original
aligned orbit transport when changing the normalized anchor). No residual
term is transported or averaged by this result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5GeometricCSourceWeight Section5ErrorMarkedPositivePermutationAverage
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal
noncomputable section

private instance positivePhysicalMarksFintype {incidence : RawIncidence}
    (labels : LineLabeling incidence ℕ) :
    Fintype {H : Finset ℕ // H ⊆ labels.labelSet} :=
  Fintype.subtype labels.labelSet.powerset (fun _ => Finset.mem_powerset)

variable {d N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))

private abbrev physicalSource := (fullErrorRetainedOneLayer retained).molecule
private abbrev PhysicalMarks := {H : Finset ℕ // H ∈ (physicalSource retained).labels.labelSet.powerset}

private theorem physicalSource_roots :
    (physicalSource retained).labels.rootLabelSet (physicalSource retained).data.layers = Finset.Icc 1 s :=
  (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1

variable (M : Definition57ExactFError parameters ell s)
  (permutation : NonrootLinePermutation M.1)
  (iso : PhysicalLabeledMoleculeIso (physicalSource retained) (M.1.relabelByNonrootPermutation permutation))
  (deleted : AllODeletedCMolecule M.1.data)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def retainedPositiveRow (factor : PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (root : MoleculeRootConfiguration d (physicalSource retained).data) : ℝ≥0∞ :=
  ∑ H : PhysicalMarks retained,
    ENNReal.ofReal (associatedIntegralEpsilonFactor d (physicalSource retained).data epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d (physicalSource retained).data, ENNReal.ofReal
        (geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
          (sourceInput (physicalSource retained) H.1 (Finset.mem_powerset.mp H.2)
            (fun point => |factor point|) (fun previous => |cumulant.value H.1 previous|))
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))))

private theorem ae_native_positive_row :
    ∀ᵐ root : MoleculeRootConfiguration d M.1.data ∂volume,
      ∀ (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d),
        retainedPositiveRow retained hd positive tau factor cumulant
            (iso.dataIso.rootConfigurationMeasurableEquiv d root) =
          positiveMarkedPermutationRow M deleted hd positive tau factor cumulant permutation root := by
  let source := physicalSource retained
  let target := M.1.relabelByNonrootPermutation permutation
  let sourceLabels := MoleculeDataIso.canonicalNormalizedLineLabeling source.data
  let targetLabels := MoleculeDataIso.canonicalNormalizedLineLabeling target.data
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d target.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d target.data)) := Measure.pi.sigmaFinite _
  let split := moleculeConfigurationSplitMeasurableEquiv d target.data targetLabels
  have inverse : MeasurePreserving split.symm
      ((volume : Measure (MoleculeRootConfiguration d target.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d target.data)))
      (volume : Measure (Configuration d target.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d target.data targetLabels).symm
  have operators := Definition322GeometricOperatorNaturality.ae_geometricUnsignedOperator_iso
    iso.dataIso (fullErrorRetainedDeletion retained) deleted sourceLabels targetLabels
    iso.dataIso.normalizedLineLabelingCompatible_canonical hd positive tau
  filter_upwards [Measure.ae_ae_of_ae_prod (inverse.quasiMeasurePreserving.ae operators)] with root good
  intro factor cumulant
  let marks : PhysicalMarks retained ≃ {H : Finset ℕ // H ⊆ target.labels.labelSet} :=
    Equiv.subtypeEquivRight (fun H => by rw [Finset.mem_powerset, iso.labelSet_eq])
  let targetValue (H : {H : Finset ℕ // H ⊆ target.labels.labelSet}) : ℝ≥0∞ :=
    ENNReal.ofReal (associatedIntegralEpsilonFactor d target.data epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d target.data, ENNReal.ofReal
        (geometricUnsignedOperator deleted targetLabels hd positive tau
          (sourceInput target H.1 H.2 (fun point => |factor point|)
            (fun previous => |cumulant.value H.1 previous|))
          (assembleMoleculeConfiguration targetLabels (root, nonroot))))
  change (∑ H : PhysicalMarks retained, _) = ∑ H, targetValue H
  refine (Finset.sum_congr rfl (fun H _ => ?_)).trans (marks.sum_comp targetValue)
  let sourceInputH := sourceInput source H.1 (Finset.mem_powerset.mp H.2)
    (fun point => |factor point|) (fun previous => |cumulant.value H.1 previous|)
  let targetInputH := sourceInput target (marks H).1 (marks H).2
    (fun point => |factor point|) (fun previous => |cumulant.value (marks H).1 previous|)
  have inputEq : sourceInputH ∘ iso.dataIso.configurationEquiv d = targetInputH :=
    Section5GeometricCSourceNaturality.sourceInput_physicalIso iso H.1
      (Finset.mem_powerset.mp H.2) (marks H).2 (fun point => |factor point|)
      (fun previous => |cumulant.value H.1 previous|)
  let sourceIntegrand := fun nonroot : MoleculeNonrootConfiguration d source.data =>
    geometricUnsignedOperator (fullErrorRetainedDeletion retained) sourceLabels hd positive tau sourceInputH
      (assembleMoleculeConfiguration sourceLabels (iso.dataIso.rootConfigurationMeasurableEquiv d root, nonroot))
  let targetIntegrand := fun nonroot : MoleculeNonrootConfiguration d target.data =>
    geometricUnsignedOperator deleted targetLabels hd positive tau targetInputH
      (assembleMoleculeConfiguration targetLabels (root, nonroot))
  have sectionEq : (fun nonroot => sourceIntegrand (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) =ᵐ[volume]
      targetIntegrand := by
    filter_upwards [good] with nonroot equal
    have law := equal sourceInputH
    rw [inputEq] at law
    change geometricUnsignedOperator (fullErrorRetainedDeletion retained) sourceLabels hd positive tau sourceInputH
        (iso.dataIso.configurationEquiv d (split.symm (root, nonroot))) =
      geometricUnsignedOperator deleted targetLabels hd positive tau targetInputH (split.symm (root, nonroot)) at law
    rw [show split = moleculeConfigurationSplitMeasurableEquiv d target.data targetLabels from rfl,
      moleculeConfigurationSplitMeasurableEquiv_symm_apply,
      iso.dataIso.configurationEquiv_assemble_of_compatible d sourceLabels targetLabels
        iso.dataIso.normalizedLineLabelingCompatible_canonical] at law
    exact law
  have integralEq : (∫⁻ nonroot, ENNReal.ofReal (sourceIntegrand nonroot)) =
      ∫⁻ nonroot, ENNReal.ofReal (targetIntegrand nonroot) :=
    ((iso.dataIso.measurePreserving_nonrootConfigurationMeasurableEquiv d).lintegral_comp_emb
      (iso.dataIso.nonrootConfigurationMeasurableEquiv d).measurableEmbedding
      (fun nonroot => ENNReal.ofReal (sourceIntegrand nonroot))).symm.trans
        (lintegral_congr_ae (sectionEq.mono (fun _ equal => congrArg ENNReal.ofReal equal)))
  change ENNReal.ofReal (associatedIntegralEpsilonFactor d source.data epsilon) *
      (∫⁻ nonroot, ENNReal.ofReal (sourceIntegrand nonroot)) =
    ENNReal.ofReal (associatedIntegralEpsilonFactor d target.data epsilon) *
      (∫⁻ nonroot, ENNReal.ofReal (targetIntegrand nonroot))
  rw [MoleculeDataIso.associatedIntegralEpsilonFactor_eq d iso.dataIso epsilon, integralEq]

private theorem pull_paper_roots {P : MoleculeRootConfiguration d M.1.data → Prop}
    (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume,
      P (remark513PaperConfigurationToMoleculeRoot M.1 s M.2.1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  let index := (remark513RootLineEquivPaperParticleLabel M.1 s M.2.1.2.2.1).trans (paperParticleLabelEquivFin s)
  have pulled := (volume_measurePreserving_piCongrLeft (fun _ : RootLine M.1.data.layers => PhasePoint d)
    index.symm).quasiMeasurePreserving.ae good
  filter_upwards [pulled] with head law
  have read : MeasurableEquiv.piCongrLeft (fun _ : RootLine M.1.data.layers => PhasePoint d) index.symm head =
      remark513PaperConfigurationToMoleculeRoot M.1 s M.2.1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine M.1.data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  exact read ▸ law

include iso in
/-- The actual retained ALL-H positive row equals its physically matching
original error-permutation row at the SAME original paper root. One conull
set precedes all input families. Infinite upper integrals are retained;
the actual residual is outside this equality and keeps its own orbit sum. -/
theorem ae_fullErrorMarkedPositiveRow_physicalPermutation :
    ∀ᵐ head : Configuration d s ∂volume,
      ∀ (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d),
        retainedPositiveRow retained hd positive tau factor cumulant
          (remark513PaperConfigurationToMoleculeRoot (physicalSource retained) s (physicalSource_roots retained)
            ((paperConfigurationMeasurableEquiv d s).symm head)) =
        positiveMarkedPermutationRow M deleted hd positive tau factor cumulant permutation
          (remark513PaperConfigurationToMoleculeRoot M.1 s M.2.1.2.2.1
            ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  have transported := ae_native_positive_row retained M permutation iso deleted hd positive tau
  filter_upwards [pull_paper_roots M transported] with head good
  have rootEq : iso.dataIso.rootConfigurationMeasurableEquiv d
      (remark513PaperConfigurationToMoleculeRoot M.1 s M.2.1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head)) =
      remark513PaperConfigurationToMoleculeRoot (physicalSource retained) s (physicalSource_roots retained)
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply,
      remark513PaperConfigurationToMoleculeRoot_apply, remark513PaperConfigurationToMoleculeRoot_apply]
    apply congrArg ((paperConfigurationMeasurableEquiv d s).symm head)
    apply Subtype.ext
    change M.1.labels (iso.dataIso.incidenceIso.lineEquiv line.1) = (physicalSource retained).labels line.1
    exact (M.1.relabelByNonrootPermutation_rootLabel permutation _
      ((iso.dataIso.isRootLine_iff line.1).mpr line.2)).symm.trans (iso.label_map line.1)
  intro factor cumulant
  rw [← rootEq]
  exact good factor cumulant

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
