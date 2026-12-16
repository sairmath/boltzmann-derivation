module

public import Boltzmann.Molecule.ActualTerminalDistributionRealization
public import Boltzmann.Molecule.ActualOrderedLiteralIntegral

/-!
# Actual whole-tree cutting of the literal Q_M indicator

The SAME positive joint measure represents the ordered normalized product
of all actual terminal profiles and the original full-root regular source.
The exact joint projection identifies the original literal Q_M and Q_M 1_P;
no discontinuous indicator is passed through a profile limit. This also
supplies the finite-subcase splitting consumer for the actual cut tree.

Only the original root is full. Its labels, initial links, printed-minus
input, all fixed parameters, signed clocks and epsilon normalization remain.
This is the actual regular-source cutting/distributional consumer, not a
proof of prescribed physical acceptance, canonical native-terminal kernel
alignment or the full legal-operation estimate in Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalLiteralIntegral

open Classical MeasureTheory Set Filter
open ActualProfileCutTree ActualTerminalDistributionRealization
open NonfullFixedCoordinateTransfer
open scoped ENNReal Topology CompactlySupported

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
variable (tree : CutTree data wf)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
  (radialProfiles : data.incidence.Atom → ℝ → ℝ)
  (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
  (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
  (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
  (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
  (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
  (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
  (hfull : data.IsFull)

local notation "Joint" => Definition73RealAssociatedVariables d data.incidence ×
  Definition73FixedPhaseConfiguration d data.incidence
local notation "Terminal" => terminalDistributionMeasure tree schedule presentations hd hepsilon
  vectorProfiles radialProfiles vectorNonnegative radialNonnegative
  vectorCompact radialCompact vectorMass radialMass

/-- SAME measurable positive input on the actual whole-tree distribution.
The joint source and its projection are proved, never caller premises. -/
theorem fullRegularAssociatedLIntegral_eq_terminal
    {Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon Q = ∫⁻ joint, Q joint.1 ∂Terminal := by
  rw [terminalDistributionMeasure_eq_original, lintegral_smul_measure]
  have projection := ActualOrderedLiteralIntegral.nonfullFixedRegularJointMeasure_map_fst
    (d := d) schedule hfull wf.linePathWellFormed presentations epsilon
  have pairing :
      (∫⁻ joint, Q joint.1
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫⁻ input, Q input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull wf.linePathWellFormed
          presentations epsilon := by
    rw [← projection]
    exact (lintegral_map hQ measurable_fst).symm
  rw [pairing]
  rfl

variable (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
  (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)

local notation "literalQ" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
local notation "positiveQ" => (fun input => ENNReal.ofReal (literalQ input))

private theorem measurable_positiveLiteral : Measurable positiveQ :=
  ENNReal.measurable_ofReal.comp
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks))

/-- The literal paper input, with its exact original normalization, is
evaluated by the positive realization of the actual terminal product. -/
theorem fullRegularAssociatedLIntegral_literal_eq_terminal :
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon positiveQ = ∫⁻ joint, positiveQ joint.1 ∂Terminal :=
  fullRegularAssociatedLIntegral_eq_terminal tree schedule presentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass hfull
    (measurable_positiveLiteral hfull lowest labels tau fA initialLinks)

/-- Actual Q_M and the SAME measurable subcase are transported together.
This follows from the exact positive measure identity, not a rough limit. -/
theorem fullRegularAssociatedLIntegral_literal_indicator_eq_terminal
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator positiveQ) =
      ∫⁻ joint, event.indicator positiveQ joint.1 ∂Terminal :=
  fullRegularAssociatedLIntegral_eq_terminal tree schedule presentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass hfull
    ((measurable_positiveLiteral hfull lowest labels tau fA initialLinks).indicator hevent)

/-- Compact distributional realization and actual Q_M 1_P use ONE measure.
No extra source, locally-finite-candidate or test-pairing premise remains. -/
theorem terminal_realization_and_literal_indicator
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    (∀ Q : C_c(Joint, ℝ), Tendsto
      (terminalProfilePairing tree presentations epsilon vectorProfiles radialProfiles Q)
        atTop (𝓝 (∫ joint, Q joint ∂Terminal))) ∧
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator positiveQ) =
      ∫⁻ joint, event.indicator positiveQ joint.1 ∂Terminal := by
  constructor
  · intro Q
    exact tendsto_terminalProfilePairing_realization tree schedule presentations hd hepsilon
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass Q
  · exact fullRegularAssociatedLIntegral_literal_indicator_eq_terminal
      tree schedule presentations hd hepsilon vectorProfiles radialProfiles
      vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass
      hfull lowest labels tau fA initialLinks event hevent

/-- The existing finite support splitting now evaluates every subcase
against the SAME actual terminal distribution; infinite values are kept. -/
theorem fullRegularAssociatedLIntegral_literal_eq_sum_terminal
    {ι : Type*} (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d data.incidence))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    (hcover : Function.support literalQ ⊆ ⋃ j ∈ pieces, cells j) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon positiveQ =
      ∑ j ∈ pieces, ∫⁻ joint, (cells j).indicator positiveQ joint.1 ∂Terminal := by
  have positiveCover : Function.support positiveQ ⊆ ⋃ j ∈ pieces, cells j := by
    intro input nonzero
    apply hcover
    change literalQ input ≠ 0
    intro zero
    exact nonzero (by simp only [zero, ENNReal.ofReal_zero])
  calc
    _ = ∑ j ∈ pieces, schedule.definition73FullRegularAssociatedLIntegral
        hfull wf.linePathWellFormed presentations epsilon ((cells j).indicator positiveQ) :=
      schedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator
        hfull wf.linePathWellFormed presentations epsilon pieces cells hmeasurable hdisjoint
        (measurable_positiveLiteral hfull lowest labels tau fA initialLinks) positiveCover
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact fullRegularAssociatedLIntegral_literal_indicator_eq_terminal
        tree schedule presentations hd hepsilon vectorProfiles radialProfiles
        vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass
        hfull lowest labels tau fA initialLinks (cells j) (hmeasurable j hj)

end

end Boltzmann.Molecule.ActualTerminalLiteralIntegral
