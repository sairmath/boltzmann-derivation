module

public import Boltzmann.Molecule.Cutting.ToyReaderInput
public import Boltzmann.Molecule.Cutting.ToyTrajectoryReaders

/-!
# Original literal Q at the actual reduction reader

The diameter and layer width of the supplied original associated reduction
are the same parameter fields used by the original literal input. Its own
edge phases and event times are read through the existing full real reader
equivalence. The actual source initial-value identity and positive initial
density make this original Q point positive; no scheduled or synthetic phase
assignment is substituted.

The existing singleton/complement split then gives a nonempty selected
reader support with its original support-wide goodness witnesses. This is
a pointwise Q and measurable splitting statement, not a nonzero integral,
positive-measure branch, or prescribed-flow assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

/-- The original source Q is positive at the actual reduction reader, and
its selected singleton branch is measurable, nonempty, and all-good. The
same source epsilon, source width, approximation, and canonical original
line chart occur throughout. Singleton goodness is the sole goodness input. -/
theorem candidate_actualReader_literalBranch
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)
    (d N : ℕ) (gamma : RawTrajectory d N)
    (reduction : AssociatedTopologicalReduction
      (candidate parameters hL m hcap₁ hcap₂).data parameters.epsilon gamma parameters.tau.1)
    (htimes : reduction.events.eventTime ∈ definition73AssociatedTimeDomain
      (candidate parameters hL m hcap₁ hcap₂).data.layers parameters.tau)
    (source : Proposition325Dependencies d parameters)
    (hinitial : Proposition325InitialApproximation source)
    (hpositiveInitial : ∀ z : PhasePoint d, 0 < source.initialOneParticleDensityReal z)
    (hgood : (candidate parameters hL m hcap₁ hcap₂).data.incidence.ToyAllThirtyThreeGood
      (candidate parameters hL m hcap₁ hcap₂).data.layers d parameters.epsilon
      {(reduction.toyEdgePhase, reduction.toyAtomTime)}) :
    let M := candidate parameters hL m hcap₁ hcap₂
    let hfull := candidate_full parameters hL m hcap₁ hcap₂
    let hpositive : 1 ≤ M.data.layers.bounds.ellLo := le_rfl
    let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
    let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := d)
      M.wellFormed labels parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
    let reader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence :=
      (reduction.toyEdgePhase, reduction.toyAtomTime)
    let Q := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull hpositive labels parameters.tau
        source.fA initialLinks)
    let coordinates := M.data.incidence.toyFullRealAssociatedReaderEquiv hfull d
    let cell := coordinates ⁻¹' {reader}
    0 < Q (coordinates.symm reader) ∧
      MeasurableSet cell ∧ Measurable (cell.indicator Q) ∧ Measurable (cellᶜ.indicator Q) ∧
      cell.indicator Q + cellᶜ.indicator Q = Q ∧
      M.data.incidence.ToyAllThirtyThreeGood M.data.layers d parameters.epsilon
        (coordinates '' Function.support (cell.indicator Q)) ∧
      (coordinates '' Function.support (cell.indicator Q)).Nonempty := by
  let M := candidate parameters hL m hcap₁ hcap₂
  let hfull := candidate_full parameters hL m hcap₁ hcap₂
  let hpositive : 1 ≤ M.data.layers.bounds.ellLo := le_rfl
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
  let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := d)
    M.wellFormed labels parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
  let reader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence :=
    (reduction.toyEdgePhase, reduction.toyAtomTime)
  let Q := definition73RealTimeZeroExtension
    (definition73FullLiteralEquation78Input hfull hpositive labels parameters.tau
      source.fA initialLinks)
  let coordinates := M.data.incidence.toyFullRealAssociatedReaderEquiv hfull d
  let cell := coordinates ⁻¹' {reader}
  have hvalue : 0 < Q (coordinates.symm reader) :=
    candidate_realLiteralInput_pos_of_time_domain parameters hL m hcap₁ hcap₂ d source
      hinitial hpositiveInitial reduction.toyEdgePhase reduction.events.eventTime htimes
  have hQ : Measurable Q := measurable_definition73RealTimeZeroExtension
    (measurable_definition73FullLiteralEquation78Input hfull hpositive labels
      parameters.tau source.fA initialLinks)
  obtain ⟨hselected, hcomplement⟩ :=
    M.data.incidence.toy_reader_singleton_branches_measurable hfull d Q hQ reader
  have hnonempty : (Function.support (cell.indicator Q)).Nonempty :=
    (M.data.incidence.toy_reader_singleton_support_nonempty_iff hfull d Q reader).mpr
      hvalue.ne'
  exact ⟨hvalue, M.data.incidence.toy_reader_singleton_cell_measurable hfull d reader,
    hselected, hcomplement,
    M.data.incidence.toy_reader_singleton_indicator_add_compl hfull d Q reader,
    M.data.incidence.toy_reader_singleton_branch_good hfull M.data.layers d
      parameters.epsilon Q reader hgood,
    hnonempty.image coordinates⟩

end
end Boltzmann.Molecule.ToyPathSequence
