module

public import Boltzmann.Estimates.Section14ActualFNativePaperStep
public import Boltzmann.Molecule.Section14ActualInputIntegrability

/-!
# Signed integrability at the original native paper root

The actual root-boundary convention has precisely one fixed top edge,
namely the original root top. Its native tuple volume is therefore one
physical phase volume. The unchanged physical free shear transports the
proved retained-input conull set and signed marginal L1 to the original
paper row. Unsupported and atom-free branches retain their original laws.

These are the signed measure prerequisites of the complete actual F
class readback in I3. The input remains the same measurable integrable g
supplied at strictly earlier layers of the native recursion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualPaperRowIntegrability

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open RetainedFixedTopDisintegration Section14ActualInputIntegrability

noncomputable section

private theorem boundary_phase_measurePreserving
    {d : ℕ} (M : LabeledMolecule) (root : NativePaperRootData M)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    MeasurePreserving (fun phase : PhasePoint d =>
      fun _ : FixedTopEdge (M.section14RootBoundary root.uniqueRoot root.connected hasAtom).data.incidence =>
        phase) := by
  let boundary := M.section14RootBoundary root.uniqueRoot root.connected hasAtom
  let originalTop := M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine root.uniqueRoot)
  have top : boundary.data.incidence.IsTopEnd originalTop.1 :=
    (M.section14RootBoundary_isEndOnSide_iff root.uniqueRoot root.connected hasAtom .top _).mpr
      originalTop.2
  have fixed : originalTop.1 ∈ boundary.data.incidence.fixedEndEdges :=
    (boundary.data.incidence.mem_fixedEndEdges _).mpr
      ((M.section14RootBoundary_fixed_iff root.uniqueRoot root.connected hasAtom _).mpr rfl)
  let retained : FixedTopEdge boundary.data.incidence := ⟨⟨originalTop.1, top⟩, fixed⟩
  letI : Unique (FixedTopEdge boundary.data.incidence) :=
    { default := retained
      uniq := fun edge => by
        apply Subtype.ext
        apply Subtype.ext
        exact (M.section14RootBoundary_fixed_iff root.uniqueRoot root.connected hasAtom _).mp
          ((boundary.data.incidence.mem_fixedEndEdges _).mp edge.2) }
  letI : Fintype (FixedTopEdge boundary.data.incidence) := Subtype.fintype _
  have preserving := (volume_preserving_funUnique
    (FixedTopEdge boundary.data.incidence) (PhasePoint d)).symm
      (MeasurableEquiv.funUnique (FixedTopEdge boundary.data.incidence) (PhasePoint d))
  have fintypeSame : (Unique.fintype : Fintype (FixedTopEdge boundary.data.incidence)) =
      Subtype.fintype _ := Subsingleton.elim _ _
  rw [fintypeSame] at preserving
  exact preserving

/-- The actual paper row's original inner input is integrable at almost
every physical phase. This follows from the joint measure and the genuine
unique-root chart, rather than restricting an ambient conull set. -/
theorem ae_actualFNativePaperRow_inputIntegrable
    {parameters : Definition57Parameters} {ell d : ℕ}
    (geometry : ActualFNativePaperGeometry parameters ell)
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    let root := geometry.rooted M supported hasAtom
    let boundary := M.1.section14RootBoundary root.uniqueRoot root.connected hasAtom
    let noParent : ∀ parent : boundary.data.incidence.Atom,
        ¬ boundary.data.incidence.Parent parent root.current :=
      fun parent relation => root.noParent parent
        ((M.1.section14RootBoundary_parent_iff root.uniqueRoot root.connected hasAtom
          parent root.current).mp relation)
    ∀ᵐ phase : PhasePoint d ∂volume,
      Integrable (boundary.data.section14InputQ tau g)
        (retainedFixedTopKernel (boundary.section14CanonicalLastSchedule root.current noParent)
          boundary.wellFormed.linePathWellFormed boundary.section14CanonicalPresentations epsilon
          (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (tau.1 : ℝ))) phase)) := by
  dsimp only
  let root := geometry.rooted M supported hasAtom
  let boundary := M.1.section14RootBoundary root.uniqueRoot root.connected hasAtom
  let noParent : ∀ parent : boundary.data.incidence.Atom,
      ¬ boundary.data.incidence.Parent parent root.current :=
    fun parent relation => root.noParent parent
      ((M.1.section14RootBoundary_parent_iff root.uniqueRoot root.connected hasAtom
        parent root.current).mp relation)
  have retained := ae_integrable_section14InputQ_retained boundary.data
    (boundary.section14CanonicalLastSchedule root.current noParent)
    boundary.wellFormed.linePathWellFormed boundary.section14CanonicalPresentations
    hd positive tau g gMeasurable gIntegrable
  have chart := (boundary_phase_measurePreserving (d := d) M.1 root hasAtom).comp
    (Kinetic.measurePreserving_freeTransport (-((ell : ℝ) * (tau.1 : ℝ))))
  exact chart.quasiMeasurePreserving.ae retained

/-- The original complete signed paper row is integrable on physical phase
volume, including its unchanged atom-free and unsupported branches. -/
theorem actualFNativePaperRow_integrable
    {parameters : Definition57Parameters} {ell d : ℕ}
    (geometry : ActualFNativePaperGeometry parameters ell)
    (M : Definition57ExactF parameters ell 1)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable (actualFNativePaperRow geometry M epsilon tau g) volume := by
  unfold actualFNativePaperRow
  split_ifs with supported hasAtom
  · let root := geometry.rooted M supported hasAtom
    let boundary := M.1.section14RootBoundary root.uniqueRoot root.connected hasAtom
    let noParent : ∀ parent : boundary.data.incidence.Atom,
        ¬ boundary.data.incidence.Parent parent root.current :=
      fun parent relation => root.noParent parent
        ((M.1.section14RootBoundary_parent_iff root.uniqueRoot root.connected hasAtom
          parent root.current).mp relation)
    have marginal := (integral_section14InputQ_joint_eq_retained boundary.data
      (boundary.section14CanonicalLastSchedule root.current noParent)
      boundary.wellFormed.linePathWellFormed boundary.section14CanonicalPresentations
      hd positive tau g gMeasurable gIntegrable).1
    have chart := (boundary_phase_measurePreserving (d := d) M.1 root hasAtom).comp
      (Kinetic.measurePreserving_freeTransport (-((ell : ℝ) * (tau.1 : ℝ))))
    exact (chart.integrable_comp_of_integrable marginal).const_mul
      ((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
        definition73AssociatedEpsilonFactor d boundary.data.incidence epsilon)
  · exact (Kinetic.measurePreserving_freeTransport (-(tau.1 : ℝ))).integrable_comp_of_integrable
      gIntegrable
  · exact integrable_zero _ _ _

end
end Boltzmann.Main.Section14ActualPaperRowIntegrability
