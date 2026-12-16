module

public import Boltzmann.Molecule.OriginalNondegenerateFrontierNullity
public import Boltzmann.Molecule.NonfullSignedNullFrontierProfileLimit

/-!
# Signed common-profile limits on the original nondegenerate event and its complement


Locked Definition 7.3/(7.6), Remark 7.4 and Proposition 9.3(2), printed
64--65 and 78--82. The strict original clock/ALL incident-edge gap event
uses exactly the canonical exponent RawIncidence.upsilon d. Its frontier
is null for the actual two-C-contact joint source, and the complement has
the same frontier. Both measurable indicators may therefore multiply the
same signed continuous compact joint test in the established profile law.

The original star/time/ALL-fixed carrier, signed clocks, profiles and
single common real scale are retained. The displayed flux product and
ordinary approximating volume are unchanged and unnormalized. Source and
positive-scale integrability are derived in the provider, not assumed.
No arbitrary Borel limit, finite-total-source, ambient AE restriction,
algorithmic cell selection or every-prescribed-fixed-fiber law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNondegenerateSignedProfileLimit

open MeasureTheory Filter
open NonfullFixedCoordinateTransfer
open scoped Topology

noncomputable section

/-- Both literal complementary branches have the same signed common-real-
scale profile limit under the actual original joint source. No boundary
nullity or integrability premise is supplied. -/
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
      OriginalPointwiseNondegenerateCell.cell F G epsilon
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
  let event := (nonfullFixedCoordinateMeasurableEquiv
    (d := d) (M := data.incidence)).symm ⁻¹'
    OriginalPointwiseNondegenerateCell.cell F G epsilon
  have measurableEvent : MeasurableSet event :=
    (OriginalPointwiseNondegenerateCell.measurableSet_cell F G epsilon).preimage
      (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm.measurable
  have boundaryNull :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        (frontier event) = 0 :=
    OriginalNondegenerateFrontierNullity.nonfull_cell_frontier_eq_zero data wellFormed
      F G different exhaustive presentations bond parent uniqueBond noEmpty schedule hCF hCG hd he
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

end Boltzmann.Molecule.OriginalNondegenerateSignedProfileLimit
