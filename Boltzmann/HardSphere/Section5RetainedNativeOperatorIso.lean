module

public import Boltzmann.HardSphere.Section5RetainedNativePhysicalWeight
public import Boltzmann.HardSphere.ExtendedAESelectionIndependence

/-!
# Actual native raw operators for independent retained presentations

Existing genuine geometric trajectory conjugacy and forward null-image
laws identify all raw predecessors. The complete retained weight identity
then gives the original signed operator covariance on one output conull
set before all densities, across independent ambient sectors.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators
noncomputable section

/-- Actual complete native geometric raw operators are covariant under
the original molecule line chart, before every real input density. -/
theorem ae_nativeGeometricRawOperator_iso
    {d : ℕ} {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d target.incidence.lineCount ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        phaseFiberSumReal (fun initial => geometricTrajectory first Identity.equivFin hd positive tau initial tau.1)
            density (iso.configurationEquiv d output) =
          phaseFiberSumReal (fun initial => geometricTrajectory second Identity.equivFin hd positive tau initial tau.1)
            (fun initial => density (iso.configurationEquiv d initial)) output := by
  let P : Configuration d target.incidence.lineCount ≃ᵐ Configuration d source.incidence.lineCount := {
    toEquiv := iso.configurationEquiv d
    measurable_toFun := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
    measurable_invFun := measurable_pi_lambda _ (fun _ => measurable_pi_apply _) }
  have preserving : MeasurePreserving P volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin source.incidence.lineCount => PhasePoint d) iso.lineFinEquiv.symm using 1
    funext initial particle
    simpa only [P, MeasurableEquiv.coe_mk, MoleculeDataIso.configurationEquiv_apply, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply iso.lineFinEquiv.symm
        (β := fun _ : Fin source.incidence.lineCount => PhasePoint d) initial (iso.lineFinEquiv particle)).symm
  let firstFlow := fun initial => geometricTrajectory first Identity.equivFin hd positive tau initial tau.1
  let secondFlow := fun initial => geometricTrajectory second Identity.equivFin hd positive tau initial tau.1
  let conjugate := fun initial => P.symm (firstFlow (P initial))
  have equal : conjugate =ᵐ[volume] secondFlow := by
    filter_upwards [Definition317GeometricDynamicsNaturality.ae_geometricAllOTrajectory_iso
      iso first second Identity.equivFin Identity.equivFin iso.normalizedLineLabelingCompatible_canonical hd positive]
      with initial paths
    have same : firstFlow (P initial) = P (secondFlow initial) := by
      funext particle
      have path := paths tau tau.1 particle
      change geometricTrajectory first Identity.equivFin hd positive tau (iso.configurationEquiv d initial) tau.1 particle =
        geometricTrajectory second Identity.equivFin hd positive tau initial tau.1 (iso.lineFinEquiv particle)
      simpa only [geometricAllOTrajectory_eq] using path
    exact (congrArg P.symm same).trans (P.symm_apply_apply _)
  have firstNull (bad : Set (Configuration d source.incidence.lineCount)) (null : volume bad = 0) :
      volume (firstFlow '' bad) = 0 := volume_image_alexanderModifiedFlow_of_null hd positive
        (allOGeometricGoverning first Identity.equivFin tau) tau.1 null
  have secondNull (bad : Set (Configuration d target.incidence.lineCount)) (null : volume bad = 0) :
      volume (secondFlow '' bad) = 0 := volume_image_alexanderModifiedFlow_of_null hd positive
        (allOGeometricGoverning second Identity.equivFin tau) tau.1 null
  have conjugateNull (bad : Set (Configuration d target.incidence.lineCount)) (null : volume bad = 0) :
      volume (conjugate '' bad) = 0 := by
    have movedNull : volume (P '' bad) = 0 := by
      rw [P.image_eq_preimage_symm]
      exact (preserving.symm P).quasiMeasurePreserving.preimage_null null
    have reachedNull := firstNull (P '' bad) movedNull
    have inverseNull : volume (P.symm '' (firstFlow '' (P '' bad))) = 0 := by
      rw [P.symm.image_eq_preimage_symm]
      exact preserving.quasiMeasurePreserving.preimage_null reachedNull
    simpa only [Set.image_image, Function.comp_def, conjugate] using inverseNull
  filter_upwards [ae_rawFiber_sum_congr_of_nullImages volume volume conjugate secondFlow equal conjugateNull secondNull]
    with output compared
  intro density
  let equivalence : {initial // conjugate initial = output} ≃
      {initial // firstFlow initial = P output} := Equiv.subtypeEquiv P.toEquiv (fun _ => P.symm_apply_eq)
  exact (equivalence.tsum_eq (fun initial => density initial.1)).symm.trans
    (compared (fun initial => density (P initial)))

/-- The complete original signed retained operator is independent of
its chosen containing sector and retained presentation, after the exact
physical chart, on one output conull set for all signed densities. -/
theorem ae_retainedNativeOperator_physical
    {d N K ell s : ℕ} {parameters : Definition57Parameters} {firstFits : s ≤ N} {secondFits : s ≤ K}
    {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters firstFits}
    {second : Definition510Equation525526PhysicalSplitBoundary K ell s parameters secondFits}
    (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule (retainedCanonicalOneLayer second).molecule)
    (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) firstFits).AllRootComponentsSmall
      parameters.Lambda first.source.2.1.1)
    (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) secondFits).AllRootComponentsSmall
      parameters.Lambda second.source.2.1.1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (retainedCanonicalOneLayer second).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (retainedCanonicalOneLayer first).molecule.data.incidence.lineCount → ℝ,
        phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion first)
          Identity.equivFin hd positive tau initial tau.1)
          (fun initial => retainedNativePenroseWeight hd positive tau first firstSmall initial * density initial)
          (iso.dataIso.configurationEquiv d output) =
        phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion second)
          Identity.equivFin hd positive tau initial tau.1)
          (fun initial => retainedNativePenroseWeight hd positive tau second secondSmall initial *
            density (iso.dataIso.configurationEquiv d initial)) output := by
  let firstWeight := fun initial => retainedNativePenroseWeight hd positive tau first firstSmall
    (iso.dataIso.configurationEquiv d initial)
  let secondWeight := retainedNativePenroseWeight hd positive tau second secondSmall
  let flow := fun initial => geometricTrajectory (retainedCanonicalDeletion second)
    Identity.equivFin hd positive tau initial tau.1
  have weights : firstWeight =ᵐ[volume] secondWeight :=
    ae_retainedNativeWeight_physical iso firstSmall secondSmall hd positive tau
  have badNull : volume (flow '' {initial | firstWeight initial ≠ secondWeight initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (retainedCanonicalDeletion second) Identity.equivFin tau) tau.1 (ae_iff.mp weights)
  filter_upwards [ae_nativeGeometricRawOperator_iso iso.dataIso (retainedCanonicalDeletion first)
    (retainedCanonicalDeletion second) hd positive tau, measure_eq_zero_iff_ae_notMem.mp badNull]
    with output raw avoids
  intro density
  refine (raw _).trans ?_
  apply tsum_congr
  intro initial
  have equal : firstWeight initial.1 = secondWeight initial.1 := by
    by_contra different
    exact avoids ⟨initial.1, different, initial.2⟩
  exact congrArg (fun weight => weight * density (iso.dataIso.configurationEquiv d initial.1)) equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
