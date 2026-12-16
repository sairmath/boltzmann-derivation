module

public import Boltzmann.Molecule.OriginalClosedNondegenerateCell
public import Boltzmann.Molecule.NonfullSignedNullFrontierProfileLimit

/-!
# Common-profile limits with the literal non-strict gaps of (9.23)


Locked Proposition 9.3(2), printed78--82, and Definition7.3/(7.6),
printed64--65. The paper's closed gap event uses >=, whereas the
complement of the pointwise weak predicates has strict gaps. At the
canonical RawIncidence.upsilon d specialization, we retain the closed
event literally here. Its frontier lies in the same positive
clock/incident-velocity levels, null for the actual original two-contact
joint source. The whole frontier is transported by the native nonfull
homeomorphism, not by restricting an ambient almost-everywhere statement.

Both complementary indicators multiply the SAME signed continuous
compact test. The original profiles, unnormalized flux product, ordinary
star/time--ALL-fixed volume and common real scale remain. No source L1,
boundary-nullity, finite-source or every-prescribed-fixed-fiber premise
is added. This is not an arbitrary Borel profile convergence assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalClosedNondegenerateProfileLimit

open MeasureTheory Filter
open NonfullFixedCoordinateTransfer
open scoped Topology

noncomputable section

/-- The literal closed-gap branch and its complement both converge with
the original common profile scale. All frontier nullity is derived. -/
theorem tendsto_compact_cell_and_complement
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
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    let event := (nonfullFixedCoordinateMeasurableEquiv
      (d := d) (M := data.incidence)).symm ⁻¹'
      OriginalClosedNondegenerateCell.cell F G epsilon
    Tendsto (fun scale : ℝ =>
      ∫ input, event.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 (∫ input, event.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) ∧
    Tendsto (fun scale : ℝ =>
      ∫ input, eventᶜ.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 (∫ input, eventᶜ.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
  let homeomorph := nonfullFixedCoordinateHomeomorph (d := d) (M := data.incidence)
  let cell := OriginalClosedNondegenerateCell.cell (d := d) F G epsilon
  let event := chart.symm ⁻¹' cell
  have measurableEvent : MeasurableSet event :=
    (OriginalClosedNondegenerateCell.measurableSet_cell F G epsilon).preimage
      chart.symm.measurable
  have originalBoundary :
      schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
        (frontier cell) = 0 :=
    measure_mono_null
      (OriginalClosedNondegenerateCell.frontier_cell_subset_gap_levels F G epsilon)
      (OriginalTwoContactGapBoundary.joint_gap_boundary_eq_zero data wellFormed F G
        different exhaustive presentations bond parent uniqueBond noEmpty schedule hCF hCG
        hd he (Real.rpow_pos_of_pos he (RawIncidence.upsilon d)))
  have boundaryNull :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        (frontier event) = 0 := by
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
    exact originalBoundary
  have complementNull :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        (frontier eventᶜ) = 0 := by
    simpa only [frontier_compl] using boundaryNull
  exact ⟨NonfullSignedNullFrontierProfileLimit.tendsto_compact_indicator_of_null_frontier
      schedule wellFormed.linePathWellFormed presentations hd he event
      measurableEvent boundaryNull Q continuousQ compactQ
      profiles nonnegative compactProfiles unitMass,
    NonfullSignedNullFrontierProfileLimit.tendsto_compact_indicator_of_null_frontier
      schedule wellFormed.linePathWellFormed presentations hd he eventᶜ
      measurableEvent.compl complementNull Q continuousQ compactQ
      profiles nonnegative compactProfiles unitMass⟩

end

end Boltzmann.Molecule.OriginalClosedNondegenerateProfileLimit
