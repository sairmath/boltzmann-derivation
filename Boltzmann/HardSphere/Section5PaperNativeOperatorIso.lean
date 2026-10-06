module

public import Boltzmann.HardSphere.Section5RetainedNativeOperatorIso

/-!
# Full chronological native operators across retained presentations

The old canonical physical event identity in one containing sector and
the actual cross-ambient native identity preserve the complete unsigned
paper weight. Genuine native raw-operator covariance then retains every
predecessor of the full error majorant, on its original broad carrier.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section
local instance paperPhysicalComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem common_weight {d P ell : ℕ} {first second : Definition57OneLayerMolecule ell}
    (firstDeletion : AllODeletedCMolecule first.molecule.data) (secondDeletion : AllODeletedCMolecule second.molecule.data)
    (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 P)
    (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 P)
    (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (firstIndex : Definition57ExactPaperOAtomIndexing first) (secondIndex : Definition57ExactPaperOAtomIndexing second)
    (native : Configuration d second.molecule.data.incidence.lineCount) :
    canonicalNativePaperWeight first firstDeletion firstBounds hd positive Lambda Gamma tau firstIndex
      (iso.dataIso.configurationEquiv d native) =
    canonicalNativePaperWeight second secondDeletion secondBounds hd positive Lambda Gamma tau secondIndex native := by
  let chart := canonicalProductCoordinates second secondBounds d
  let point := chart.symm (native, 0)
  have secondRead : canonicalPhysicalInput second secondBounds point = native :=
    (canonicalProductCoordinates_fst second secondBounds point).symm.trans (congrArg Prod.fst (chart.apply_symm_apply _))
  have firstRead : canonicalPhysicalInput first firstBounds point = iso.dataIso.configurationEquiv d native := by
    rw [canonicalPhysicalInput_physical firstBounds secondBounds iso point, secondRead]
  have firstWeight := canonicalNativePaperWeight_readback first firstDeletion firstBounds hd positive Lambda Gamma tau firstIndex point
  have secondWeight := canonicalNativePaperWeight_readback second secondDeletion secondBounds hd positive Lambda Gamma tau secondIndex point
  rw [firstRead] at firstWeight
  rw [secondRead] at secondWeight
  rw [firstWeight, secondWeight,
    canonicalPhysical_clusterSupport_eq firstDeletion secondDeletion firstBounds secondBounds iso hd positive Lambda Gamma tau.1 point,
    propext (paperOrderedContactEvent_canonicalPhysical_iff hd positive Lambda Gamma tau.1 firstDeletion secondDeletion
      firstBounds secondBounds iso firstIndex secondIndex point)]

variable {d N K ell : ℕ} {first second : Definition57OneLayerMolecule ell}
  (firstDeletion : AllODeletedCMolecule first.molecule.data) (secondDeletion : AllODeletedCMolecule second.molecule.data)
  (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
  (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 K)
  (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
  (firstIndex : Definition57ExactPaperOAtomIndexing first) (secondIndex : Definition57ExactPaperOAtomIndexing second)

/-- Full original chronological native weights agree across independent
containing sectors, deletion choices, and physical presentations. -/
theorem ae_canonicalNativePaperWeight_physical :
    (fun native => canonicalNativePaperWeight first firstDeletion firstBounds hd positive Lambda Gamma tau firstIndex
      (iso.dataIso.configurationEquiv d native)) =ᵐ[volume]
    canonicalNativePaperWeight second secondDeletion secondBounds hd positive Lambda Gamma tau secondIndex := by
  have firstBound (line : first.molecule.data.incidence.Line) : first.molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := firstBounds line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, by have := (Finset.mem_Icc.mp bound).2; omega⟩
  have secondBound (line : second.molecule.data.incidence.Line) : second.molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := secondBounds line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, by have := (Finset.mem_Icc.mp bound).2; omega⟩
  have preserving : MeasurePreserving (iso.dataIso.configurationEquiv d) volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin first.molecule.data.incidence.lineCount => PhasePoint d) iso.dataIso.lineFinEquiv.symm using 1
    funext initial particle
    simpa only [MoleculeDataIso.configurationEquiv_apply, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply iso.dataIso.lineFinEquiv.symm
        (β := fun _ : Fin first.molecule.data.incidence.lineCount => PhasePoint d) initial (iso.dataIso.lineFinEquiv particle)).symm
  filter_upwards [preserving.quasiMeasurePreserving.ae
    (ae_canonicalNativePaperWeight_ambient_eq first firstDeletion firstBounds firstBound hd positive Lambda Gamma tau firstIndex),
    ae_canonicalNativePaperWeight_ambient_eq second secondDeletion secondBounds secondBound hd positive Lambda Gamma tau secondIndex]
    with native firstEqual secondEqual
  exact firstEqual.trans ((common_weight firstDeletion secondDeletion firstBound secondBound iso hd positive Lambda Gamma
    tau firstIndex secondIndex native).trans secondEqual.symm)

/-- Every full original unsigned native error operator has the actual
physical covariance on one output conull set before all signed densities. -/
theorem ae_canonicalNativePaperOperator_physical :
    ∀ᵐ output : Configuration d second.molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d first.molecule.data.incidence.lineCount → ℝ,
        phaseFiberSumReal (fun initial => geometricTrajectory firstDeletion Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight first firstDeletion firstBounds hd positive Lambda Gamma tau firstIndex initial * density initial)
          (iso.dataIso.configurationEquiv d output) =
        phaseFiberSumReal (fun initial => geometricTrajectory secondDeletion Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight second secondDeletion secondBounds hd positive Lambda Gamma tau secondIndex initial *
            density (iso.dataIso.configurationEquiv d initial)) output := by
  let firstWeight := fun initial => canonicalNativePaperWeight first firstDeletion firstBounds hd positive Lambda Gamma tau firstIndex
    (iso.dataIso.configurationEquiv d initial)
  let secondWeight := canonicalNativePaperWeight second secondDeletion secondBounds hd positive Lambda Gamma tau secondIndex
  let flow := fun initial => geometricTrajectory secondDeletion Identity.equivFin hd positive tau initial tau.1
  have weights : firstWeight =ᵐ[volume] secondWeight := ae_canonicalNativePaperWeight_physical firstDeletion secondDeletion
    firstBounds secondBounds iso hd positive Lambda Gamma tau firstIndex secondIndex
  have badNull : volume (flow '' {initial | firstWeight initial ≠ secondWeight initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive (allOGeometricGoverning secondDeletion Identity.equivFin tau)
      tau.1 (ae_iff.mp weights)
  filter_upwards [ae_nativeGeometricRawOperator_iso iso.dataIso firstDeletion secondDeletion hd positive tau,
    measure_eq_zero_iff_ae_notMem.mp badNull] with output raw avoids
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
