module

public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.Molecule.Section14RootAtom
public import Boltzmann.HardSphere.Definition317ActualGeometricDynamics
public import Boltzmann.HardSphere.ParticleInitialFreeFlight
public import Boltzmann.HardSphere.ExtendedAESelectionIndependence
public import Boltzmann.HardSphere.AlexanderModifiedNullImages
public import Boltzmann.HardSphere.AlexanderSignedTransfer
public import Boltzmann.HardSphere.AlexanderMatchingLocalFlow

/-!
# The actual atom-free F source and its raw free fiber

The component-root clause of the original F family forces its atom-free
member to have one line. The constructed geometric trajectory is then
free on its initial conull set. Both forward-null image laws transfer
this statement to the actual raw fiber sum before every signed input.

This is the geometric part of the zero-atom native step readback. The
complete actual weight and normalized orbit still require their own
identification; they are not discarded by this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAtomFreeReadback

open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal

noncomputable section

/-- Every actual atom-free F line is its original unique labeled root. -/
theorem actualF_atomFree_line_eq_root
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (noAtom : ¬ Nonempty M.1.data.incidence.Atom)
    (line : M.1.data.incidence.Line) :
    line = M.1.section14RootLine
      ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1) := by
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  obtain ⟨other, otherRoot, read⟩ :=
    M.2.1.2.2.2.1 (definition57ExactComponentOfLine M.1 line)
  have same := uniqueRoot.1.unique otherRoot (M.1.section14RootLine_isRoot uniqueRoot)
  have components : definition57ExactComponentOfLine M.1 (M.1.section14RootLine uniqueRoot) =
      definition57ExactComponentOfLine M.1 line := by
    simpa only [same] using read
  rcases (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
    M.2.1.2.1 _ _).mp components with equal | connected
  · exact equal.symm
  · obtain ⟨firstAtom, _, _⟩ := connected
    exact (noAtom ⟨firstAtom⟩).elim

/-- The original atom-free F carrier has exactly one physical particle. -/
theorem actualF_atomFree_lineCount
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (noAtom : ¬ Nonempty M.1.data.incidence.Atom) :
    M.1.data.incidence.lineCount = 1 := by
  have cardinal : Fintype.card M.1.data.incidence.Line = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨_, actualF_atomFree_line_eq_root M noAtom⟩
  simpa only [Identity.card] using cardinal

/-- The actual selected trajectory is free on the original initial
conull set. No assertion is made about its exceptional fallback. -/
theorem ae_actualF_atomFree_geometricTrajectory
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (noAtom : ¬ Nonempty M.1.data.incidence.Atom)
    (deleted : AllODeletedCMolecule M.1.data)
    (labels : NormalizedLineLabeling M.1.data.incidence)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (query : ℝ≥0) :
    (fun initial => geometricTrajectory deleted labels hd positive tau initial query) =ᵐ[volume]
      configurationFreeTransport (query : ℝ) := by
  letI : Subsingleton (Fin M.1.data.incidence.lineCount) := by
    rw [actualF_atomFree_lineCount M noAtom]
    infer_instance
  let realization := geometricRealization deleted labels hd positive tau
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
    with initial good
  have trajectory : realization.trajectory initial =
      (realization.certificate initial good).trajectory :=
    realization.extendTrajectory_eq_certificate (fun state _ => state) good
  change realization.trajectory initial query = configurationFreeTransport (query : ℝ) initial
  rw [trajectory]
  funext particle
  apply (realization.certificate initial good).particle_eq_freeTransport_initial_of_no_prior_collision
  intro time _ collision
  obtain ⟨other, _, event⟩ := collision
  exact event.discontinuities.distinct (Subsingleton.elim _ _)

/-- Before every signed input, the actual raw geometric fiber evaluates
that same input at the genuine inverse free shear. Both null-image laws
are used, so an initial-AE law is never evaluated at a raw predecessor. -/
theorem ae_actualF_atomFree_phaseFiberSum
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (noAtom : ¬ Nonempty M.1.data.incidence.Atom)
    (deleted : AllODeletedCMolecule M.1.data)
    (labels : NormalizedLineLabeling M.1.data.incidence)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (query : ℝ≥0) :
    ∀ᵐ output : Configuration d M.1.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d M.1.data.incidence.lineCount → ℝ,
        phaseFiberSumReal
          (fun initial => geometricTrajectory deleted labels hd positive tau initial query)
          density output = density (configurationFreeTransport (-(query : ℝ)) output) := by
  let free := configurationFreeTransportHomeomorph d M.1.data.incidence.lineCount (query : ℝ)
  have freeNull : ∀ bad : Set (Configuration d M.1.data.incidence.lineCount),
      volume bad = 0 → volume (configurationFreeTransport (query : ℝ) '' bad) = 0 := by
    intro bad null
    have image : configurationFreeTransport (query : ℝ) '' bad =
        configurationFreeTransport (-(query : ℝ)) ⁻¹' bad := by
      ext output
      constructor
      · rintro ⟨initial, member, equal⟩
        change free initial = output at equal
        change free.symm output ∈ bad
        rw [← equal, free.symm_apply_apply]
        exact member
      · intro member
        change free.symm output ∈ bad at member
        exact ⟨free.symm output, member, free.apply_symm_apply output⟩
    rw [image]
    exact (measurePreserving_configurationFreeTransport (-(query : ℝ))).quasiMeasurePreserving.preimage_null null
  have fibers := ae_rawFiber_sum_congr_of_nullImages volume volume
    (fun initial => geometricTrajectory deleted labels hd positive tau initial query)
    (configurationFreeTransport (query : ℝ))
    (ae_actualF_atomFree_geometricTrajectory M noAtom deleted labels hd positive tau query)
    (fun _ null => volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning deleted labels tau) query null) freeNull
  filter_upwards [fibers] with output same
  intro density
  refine (same density).trans ?_
  let initial : {initial // configurationFreeTransport (query : ℝ) initial = output} :=
    ⟨free.symm output, free.apply_symm_apply output⟩
  rw [tsum_eq_single initial]
  · rfl
  · intro other different
    exact (different (Subtype.ext (free.injective
      (other.property.trans (free.apply_symm_apply output).symm)))).elim

end
end Boltzmann.HardSphere.Section14ActualAtomFreeReadback
