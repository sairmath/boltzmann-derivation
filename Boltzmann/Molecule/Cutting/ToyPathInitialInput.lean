module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateCrossings
public import Boltzmann.Molecule.Cutting.ToyPathCandidateFacts
public import Boltzmann.Molecule.Cutting.ToyScheduledInput
public import Boltzmann.Molecule.AssociatedIntegralNaturality
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# The original path candidate reads only the genuine initial density

Every actual line crosses the first layer and therefore starts at layer
one. Each original bottom-end time is zero, and the literal printed-minus
phase is the phase of that same original edge. The source initial-value
clause `Proposition325InitialApproximation` then suffices to evaluate the
input using the given initial density, with no positive-time density claim.

For the same parameters, epsilon and source density, the existing scheduled
singleton/complement split is measurable, its entire selected reader support
is good, and that support is nonempty under pointwise positive initial data.
This does not construct the approximation formula, a physical trajectory,
Delta support, a positive-measure branch or a nonzero associated operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open MeasureTheory

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂

/-- Each original candidate line starts at the actual first layer. This
uses its pointwise crossing membership, not a comparison of line counts. -/
theorem candidate_startLayer_eq_one (line : (M).data.incidence.Line) :
    ((M).data.layers.startLayer line).1 = 1 := by
  have hcross : line ∈ (M).data.layers.linesCrossingAt (M).data.layers.bounds.bottom := by
    rw [candidate_bottom_crossings_eq_univ]
    exact Finset.mem_univ line
  have hle := (((M).data.layers.mem_linesCrossingAt _ _).mp hcross).1
  have hge := AtomLayer.lower_le ((M).data.layers.startLayer line)
  change ((M).data.layers.startLayer line).1 ≤ 1 at hle
  change 1 ≤ ((M).data.layers.startLayer line).1 at hge
  exact Nat.le_antisymm hle hge

/-- Every original bottom-end density factor is evaluated at time zero. -/
theorem candidate_bottomEndStartTime_eq_zero (tau : PositiveLayerWidth)
    (edge : (M).data.incidence.BottomEnd) :
    definition73BottomEndStartTime (data := (M).data) (by exact le_rfl) tau edge = 0 := by
  unfold definition73BottomEndStartTime LayerData.startLayerOfBottomEnd
  rw [candidate_startLayer_eq_one]
  simp

/-- The literal spatial minus shift vanishes, retaining the exact original
bottom-edge phase and its original velocity. -/
theorem candidate_literalInputPhase_eq {d : ℕ} (tau : PositiveLayerWidth)
    (phases : Definition73AllEdgePhaseConfiguration d (M).data.incidence)
    (edge : (M).data.incidence.BottomEnd) :
    associatedInputQMLiteralEquation78Phase (data := (M).data) (by exact le_rfl)
      tau phases edge = phases edge.1 := by
  unfold associatedInputQMLiteralEquation78Phase
  rw [candidate_bottomEndStartTime_eq_zero]
  simp only [NNReal.coe_zero, zero_smul, sub_zero]
  rfl

/-- An arbitrary original bottom phase has positive input density using
only the source initial-value identity and positive initial density. No
scheduled-reader or collision-realization premise is used. -/
theorem candidate_bottomDensity_pos
    (d : ℕ) (source : Proposition325Dependencies d parameters)
    (hinitial : Proposition325InitialApproximation source)
    (hpositiveInitial : ∀ z : Boltzmann.PhasePoint d,
      0 < source.initialOneParticleDensityReal z)
    (tau : PositiveLayerWidth)
    (phases : Definition73AllEdgePhaseConfiguration d (M).data.incidence)
    (edge : (M).data.incidence.BottomEnd) :
    0 < source.fA
      (definition73BottomEndStartTime (data := (M).data) (by exact le_rfl) tau edge)
      (associatedInputQMLiteralEquation78Phase (data := (M).data)
        (by exact le_rfl) tau phases edge) := by
  rw [candidate_bottomEndStartTime_eq_zero, candidate_literalInputPhase_eq, hinitial]
  exact hpositiveInitial (phases edge.1)

/-- For the given source approximation and the same epsilon and time width,
its actual initial-value identity and positive initial density make the
original selected literal-Q branch nonempty. Both indicator branches stay
measurable, and all-33 goodness holds on the whole selected reader support.
The canonical line chart leaves the candidate's natural labels unchanged. -/
theorem candidate_initialDensity_literalBranch_nonempty
    (d : ℕ) (hd : 1 ≤ d) (source : Proposition325Dependencies d parameters)
    (hinitial : Proposition325InitialApproximation source)
    (hpositiveInitial : ∀ z : Boltzmann.PhasePoint d,
      0 < source.initialOneParticleDensityReal z)
    (hsmall : initialLinkFarFactor d parameters.epsilon ≤
      (parameters.tau.1 : ℝ) / ((M).data.incidence.atomCount + 1 : ℝ)) :
    let hfull := candidate_full parameters hL m hcap₁ hcap₂
    let hpositive : 1 ≤ (M).data.layers.bounds.ellLo := le_rfl
    let labels := MoleculeDataIso.canonicalNormalizedLineLabeling (M).data
    let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := d)
      (M).wellFormed labels parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
    let schedule := (M).wellFormed.parentAcyclic.definition73AtomLinearization
    let reader := (M).data.incidence.toyScheduledGoodnessReader
      (M).data.layers schedule parameters.tau d hd
    let Q := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull hpositive labels parameters.tau
        source.fA initialLinks)
    let coordinates := (M).data.incidence.toyFullRealAssociatedReaderEquiv hfull d
    let cell := coordinates ⁻¹' {reader}
    MeasurableSet cell ∧ Measurable (cell.indicator Q) ∧ Measurable (cellᶜ.indicator Q) ∧
      cell.indicator Q + cellᶜ.indicator Q = Q ∧
      (M).data.incidence.ToyAllThirtyThreeGood (M).data.layers d parameters.epsilon
        (coordinates '' Function.support (cell.indicator Q)) ∧
      (coordinates '' Function.support (cell.indicator Q)).Nonempty := by
  let hfull := candidate_full parameters hL m hcap₁ hcap₂
  let hpositive : 1 ≤ (M).data.layers.bounds.ellLo := le_rfl
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling (M).data
  let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := d)
    (M).wellFormed labels parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
  let schedule := (M).wellFormed.parentAcyclic.definition73AtomLinearization
  let reader := (M).data.incidence.toyScheduledGoodnessReader
    (M).data.layers schedule parameters.tau d hd
  obtain ⟨hcell, hsplit, hgood, hnonempty⟩ :=
    (M).data.toy_scheduledReader_literalBranch (M).wellFormed hfull
      (candidate_C parameters hL m hcap₁ hcap₂) hpositive
      (candidate_linkCount parameters hL m hcap₁ hcap₂) schedule parameters.tau d hd
      parameters.epsilon labels source.fA initialLinks hsmall
  have hQ := measurable_definition73RealTimeZeroExtension
    (measurable_definition73FullLiteralEquation78Input hfull hpositive labels
      parameters.tau source.fA initialLinks)
  obtain ⟨hselected, hcomplement⟩ := (M).data.incidence.toy_reader_singleton_branches_measurable
    hfull d _ hQ reader
  refine ⟨hcell, hselected, hcomplement, hsplit, hgood, hnonempty.mpr ?_⟩
  intro edge
  exact (candidate_bottomDensity_pos parameters hL m hcap₁ hcap₂ d source hinitial
    hpositiveInitial parameters.tau reader.1 edge).ne'

end
end Boltzmann.Molecule.ToyPathSequence
