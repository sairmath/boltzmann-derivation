module

public import Boltzmann.Molecule.OriginalNondegenerateFrontier
public import Boltzmann.Molecule.OriginalTwoContactGapBoundary
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Actual source-null frontier of the original nondegenerate event


The topology-only gap-level inclusion is combined with nullity under the
SAME actual two-C-contact scheduled joint source. The positive radius is
exactly epsilon^RawIncidence.upsilon d, not a rounded or replaced exponent.
The original presentations and all original fixed labels remain arbitrary.
The native nonfull homeomorphism transports the entire frontier exactly.
No ambient-AE restriction, finite-total-source assumption, fullness or
every-prescribed-fixed-fiber assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNondegenerateFrontierNullity

open MeasureTheory NonfullFixedCoordinateTransfer

noncomputable section

/-- The literal original nondegenerate event has null frontier jointly
under the actual scheduled two-contact source, at every original choice. -/
theorem original_cell_frontier_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (parent : data.incidence.ParentVia bond F G)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      (frontier (OriginalPointwiseNondegenerateCell.cell F G epsilon)) = 0 := by
  exact measure_mono_null
    (OriginalNondegenerateFrontier.frontier_cell_subset_gap_levels F G epsilon)
    (OriginalTwoContactGapBoundary.joint_gap_boundary_eq_zero data wellFormed F G
      different exhaustive presentations bond parent uniqueBond noEmpty schedule hCF hCG
      hd he (Real.rpow_pos_of_pos he (RawIncidence.upsilon d)))

/-- Exact star/time--ALL-fixed transport of the original event frontier.
No conclusion about each conditional fixed tuple follows from this joint law. -/
theorem nonfull_cell_frontier_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (parent : data.incidence.ParentVia bond F G)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
      (frontier ((nonfullFixedCoordinateMeasurableEquiv
        (d := d) (M := data.incidence)).symm ⁻¹'
        OriginalPointwiseNondegenerateCell.cell F G epsilon)) = 0 := by
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
  let homeomorph := nonfullFixedCoordinateHomeomorph (d := d) (M := data.incidence)
  let cell := OriginalPointwiseNondegenerateCell.cell (d := d) F G epsilon
  change (schedule.definition73ScheduledRegularJointMeasure presentations epsilon).map chart
    (frontier (chart.symm ⁻¹' cell)) = 0
  rw [Measure.map_apply chart.measurable isClosed_frontier.measurableSet]
  change schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    (homeomorph ⁻¹' frontier (homeomorph.symm ⁻¹' cell)) = 0
  rw [homeomorph.preimage_frontier]
  have inverseSet : homeomorph ⁻¹' (homeomorph.symm ⁻¹' cell) = cell := by
    ext state
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
  rw [inverseSet]
  exact original_cell_frontier_eq_zero data wellFormed F G different exhaustive
    presentations bond parent uniqueBond noEmpty schedule hCF hCG hd he

end

end Boltzmann.Molecule.OriginalNondegenerateFrontierNullity
