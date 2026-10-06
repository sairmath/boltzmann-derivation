module

public import Boltzmann.HardSphere.Section5RetainedCanonicalOperator
public import Boltzmann.HardSphere.Definition317GeometricDynamicsNaturality

/-!
# Canonical ambient updates under physical molecule isomorphism

Pull the existing geometric-dynamics naturality theorem through the actual
physical projection. Every ambient coordinate is compared, including the
unchanged complement. No BODY support or discarded presentation is needed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {N ell : ℕ} {first second : Definition57OneLayerMolecule ell}
  (firstDeletion : AllODeletedCMolecule first.molecule.data)
  (secondDeletion : AllODeletedCMolecule second.molecule.data)
  (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
  (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 N)
  (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)
  {d : ℕ}

include iso in
/-- The actual ambient input charts agree through the complete physical
line map, even when the molecule has a proper or empty particle subset. -/
theorem canonicalPhysicalInput_physical (initial : Definition51FullConfiguration d N) :
    canonicalPhysicalInput first firstBounds initial =
      iso.dataIso.configurationEquiv d (canonicalPhysicalInput second secondBounds initial) := by
  funext particle
  change initial ⟨first.molecule.labels (Identity.equivFin.symm particle), _⟩ =
    initial ⟨second.molecule.labels (Identity.equivFin.symm (iso.dataIso.lineFinEquiv particle)), _⟩
  rw [MoleculeDataIso.lineFinEquiv_apply]
  change initial ⟨first.molecule.labels (Identity.equivFin.symm particle), _⟩ =
    initial ⟨second.molecule.labels (iso.dataIso.incidenceIso.lineEquiv (Identity.equivFin.symm particle)), _⟩
  exact congrArg initial (Subtype.ext (iso.label_map (Identity.equivFin.symm particle)).symm)

include iso in
/-- ONE ambient input conull set compares every positive layer width and
every physical time, with independently chosen complete deletions. -/
theorem ae_canonicalGeometricUpdate_physical
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (tau : PositiveLayerWidth) (query : ℝ≥0),
        canonicalGeometricUpdate first firstDeletion firstBounds hd positive tau query initial =
          canonicalGeometricUpdate second secondDeletion secondBounds hd positive tau query initial := by
  have trajectories := Definition317GeometricDynamicsNaturality.ae_geometricAllOTrajectory_iso
    iso.dataIso firstDeletion secondDeletion Identity.equivFin Identity.equivFin
    iso.dataIso.normalizedLineLabelingCompatible_canonical hd positive
  filter_upwards [(canonicalPhysicalInput_quasiMeasurePreserving second secondBounds d).ae trajectories]
    with initial compare
  intro tau query
  have conjugate := compare tau
  rw [← canonicalPhysicalInput_physical firstBounds secondBounds iso initial,
    geometricAllOTrajectory_eq, geometricAllOTrajectory_eq] at conjugate
  funext label
  by_cases member : label.1 ∈ first.molecule.labels.labelSet
  · obtain ⟨line, lineEq⟩ := (first.molecule.labels.mem_labelSet label.1).mp member
    have labelEq : (⟨first.molecule.labels line, firstBounds line⟩ : Definition46ParticleLabel N) = label :=
      Subtype.ext lineEq
    have movedLabel :
        (⟨second.molecule.labels (iso.dataIso.incidenceIso.lineEquiv line),
          secondBounds (iso.dataIso.incidenceIso.lineEquiv line)⟩ : Definition46ParticleLabel N) =
          ⟨first.molecule.labels line, firstBounds line⟩ := Subtype.ext (iso.label_map line)
    rw [← labelEq, canonicalGeometricUpdate_line, ← movedLabel, canonicalGeometricUpdate_line]
    have read := conjugate query (Identity.equivFin line)
    have particle : iso.dataIso.lineFinEquiv (Identity.equivFin line) =
        Identity.equivFin (iso.dataIso.incidenceIso.lineEquiv line) := by
      rw [MoleculeDataIso.lineFinEquiv_apply, Equiv.symm_apply_apply]
      rfl
    rw [particle] at read
    exact read
  · have absent : label.1 ∉ second.molecule.labels.labelSet := by rwa [iso.labelSet_eq]
    rw [canonicalGeometricUpdate_outside first firstDeletion firstBounds hd positive tau query initial label member,
      canonicalGeometricUpdate_outside second secondDeletion secondBounds hd positive tau query initial label absent]

include iso in
/-- Actual raw transfer operators agree on one output conull set before
all densities when their physical molecule presentations and input weights
agree. Both forward null-image laws retain every raw predecessor. -/
theorem ae_canonicalWeightedOperator_physical
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (firstWeight secondWeight : Definition51FullConfiguration d N → ℝ)
    (weights : firstWeight =ᵐ[volume] secondWeight) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (canonicalGeometricUpdate first firstDeletion firstBounds hd positive tau tau.1)
            (fun initial => firstWeight initial * density initial) output =
          phaseFiberSumReal (canonicalGeometricUpdate second secondDeletion secondBounds hd positive tau tau.1)
            (fun initial => secondWeight initial * density initial) output := by
  let firstFlow := canonicalGeometricUpdate first firstDeletion firstBounds hd positive tau tau.1
  let secondFlow := canonicalGeometricUpdate second secondDeletion secondBounds hd positive tau tau.1
  have good : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (initial ∈ (Set.univ : Set _) ↔ initial ∈ (Set.univ : Set _)) ∧
        (initial ∈ (Set.univ : Set _) → firstFlow initial = secondFlow initial) := by
    filter_upwards [ae_canonicalGeometricUpdate_physical firstDeletion secondDeletion firstBounds secondBounds
      iso hd positive] with initial compare
    exact ⟨Iff.rfl, fun _ => compare tau tau.1⟩
  have firstNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (firstFlow '' (bad ∩ Set.univ)) = 0 := by
    simpa only [Set.inter_univ] using
      canonicalGeometricUpdate_null_image first firstDeletion firstBounds hd positive tau tau.1 bad null
  have secondNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (secondFlow '' (bad ∩ Set.univ)) = 0 := by
    simpa only [Set.inter_univ] using
      canonicalGeometricUpdate_null_image second secondDeletion secondBounds hd positive tau tau.1 bad null
  have firstFinite (output : Definition51FullConfiguration d N) :
      {initial | firstFlow initial = output ∧ initial ∈ (Set.univ : Set _)}.Finite := by
    simpa only [Set.mem_univ, and_true] using
      canonicalGeometricUpdate_finite_fiber first firstDeletion firstBounds hd positive tau tau.1 output
  have badNull := canonicalGeometricUpdate_null_image second secondDeletion secondBounds hd positive tau tau.1
    {initial | firstWeight initial ≠ secondWeight initial} (ae_iff.mp weights)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    firstFlow secondFlow Set.univ Set.univ good firstNull secondNull firstFinite,
    measure_eq_zero_iff_ae_notMem.mp badNull] with output raw avoids
  intro density
  have compare : phaseFiberSumReal firstFlow (fun initial => firstWeight initial * density initial) output =
      phaseFiberSumReal secondFlow (fun initial => firstWeight initial * density initial) output := by
    simpa only [Set.indicator_univ, phaseFiberSumReal] using
      (raw.1 (fun initial => firstWeight initial * density initial)).2.2
  refine compare.trans ?_
  apply tsum_congr
  intro initial
  have equal : firstWeight initial.1 = secondWeight initial.1 := by
    by_contra different
    exact avoids ⟨initial.1, different, initial.2⟩
  exact congrArg (fun weight => weight * density initial.1) equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
