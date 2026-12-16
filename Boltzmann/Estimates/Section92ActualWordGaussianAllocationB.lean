module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBBlocksOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordTransport
public import Boltzmann.Estimates.Section14TerminalGaussianAllocation
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The original Gaussian budget on the actual word's extended co-spine

The `{33B}`-carrying analog of
`Section92ActualWordGaussianAllocation`: the SAME original readback graph
argument, but on the extended refined co-spine `outputCoSpineBCore`, which
keeps every `{33B}` component as one `thirtyThreeB` node. The terminal
machinery (`TerminalComponent`, `terminalData`, `terminalState`,
`terminal_endGaussian_product`, `terminal_regularContact_of_original`) is
generic over the underlying actual cut tree, so the whole budget argument
lifts verbatim; `NoThirtyThreeB` is never assumed.

The original regular-contact hypothesis is taken directly (in the no33B
chain it arrives through `wordReadbackGraph`; the extended readback graph
is a separate later producer). This is the Gaussian readback input for the
correlated original J of the coSpineB (9.75): it asserts no integral
bound, no allocation of positive all-end energies, and no word rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordGaussianAllocationB

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact Section14TerminalGaussianAllocation
open ActualWholeEndEnergyBalance
open scoped BigOperators

noncomputable section

private theorem prefix_bottom_energy {source target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix source target) :
    ∀ (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
      (∑ edge ∈ target.incidence.bottomEndEdges,
        ‖((trace.stateTransport state).1 edge).2‖ ^ 2) =
        ∑ edge ∈ source.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  induction trace with
  | done _ _ =>
      intro _ _ _ _
      rfl
  | @step source middle target first rest ih =>
      intro presentations epsilon state regular
      letI : Fintype source.incidence.BottomEnd :=
        Finset.fintypeCoeSort source.incidence.bottomEndEdges
      letI : Fintype middle.incidence.BottomEnd :=
        Finset.fintypeCoeSort middle.incidence.bottomEndEdges
      let next := first.definition73RealAssociatedStateTransport state
      let p := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have nextRegular := first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
        presentations p epsilon state regular
      change (∑ edge ∈ target.incidence.bottomEndEdges,
        ‖((rest.stateTransport next).1 edge).2‖ ^ 2) = _
      rw [ih p epsilon next nextRegular]
      calc
        _ = ∑ edge : middle.incidence.BottomEnd, ‖(next.1 edge.1).2‖ ^ 2 :=
          (Finset.sum_coe_sort _ _).symm
        _ = ∑ edge : source.incidence.BottomEnd,
            ‖(next.1 (first.bottomEndEquiv edge).1).2‖ ^ 2 :=
          (first.bottomEndEquiv.sum_comp (fun edge => ‖(next.1 edge.1).2‖ ^ 2)).symm
        _ = ∑ edge : source.incidence.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro edge _
          have read := first.upperRepresentativePhaseTransport_bottomEndEquiv_of_regular
            presentations epsilon state regular edge
          change next.1 (first.bottomEndEquiv edge).1 = state.1 edge.1 at read
          rw [read]
        _ = _ := by
          change (∑ edge : ↥source.incidence.bottomEndEdges, ‖(state.1 edge.1).2‖ ^ 2) = _
          exact Finset.sum_coe_sort source.incidence.bottomEndEdges
            (fun edge => ‖(state.1 edge).2‖ ^ 2)

private theorem glue_restricted_phase {M : RawIncidence} {d : ℕ}
    (raw : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M raw)
      (definition73RestrictStarPhase d M raw) = raw := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M
      (definition73RestrictFixedPhase d M raw)
      (definition73RestrictStarPhase d M raw) ⟨edge, star⟩
  · have fixed : edge ∈ M.fixedEndEdges := by
      have member : edge ∈ M.starEdges ∪ M.fixedEndEdges := by
        rw [starEdges_union_fixedEndEdges]
        exact Finset.mem_univ _
      exact (Finset.mem_union.mp member).resolve_left star
    exact definition73GlueFixedPhase_apply_fixed d M
      (definition73RestrictFixedPhase d M raw)
      (definition73RestrictStarPhase d M raw) ⟨edge, fixed⟩

/-- The actual original regular contact supplies a SINGLE Gaussian budget
for the complete extended refined tree: its signed terminal factors
multiply to the same original bottom Gaussian, after the literal deletion
prefix. Every `{33B}` component is one terminal of the extended tree. -/
theorem word_terminal_signed_gaussian_product_coSpineB
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (regular : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (gamma : ℝ) :
    let trace := output.word.trace leaf.1
    let tree := (outputCoSpineBCore output leaf select noTwo).1
    let target := output.word.target leaf.1
    let raw := trace.stateTransport state
    let fixed := definition73RestrictFixedPhase d target.incidence raw.1
    let star := (definition73RestrictStarPhase d target.incidence raw.1, raw.2)
    (∏ terminal : TerminalComponent tree,
      Real.exp (-gamma * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
        ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
        ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
          ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2))) =
      Real.exp (-gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
        ‖(state.1 edge).2‖ ^ 2) := by
  intro trace tree target raw fixed star
  let p := trace.target_wellFormed.definition73AtomBranchPresentationFamily
  have read := glue_restricted_phase raw.1
  have targetRegular : ∀ atom, (definition73GlueFixedPhase d target.incidence fixed star.1,
      star.2) ∈ (p atom).definition73RegularContactStateSet epsilon := by
    change ∀ atom, (definition73GlueFixedPhase d target.incidence
      (definition73RestrictFixedPhase d target.incidence raw.1)
      (definition73RestrictStarPhase d target.incidence raw.1), raw.2) ∈
      (p atom).definition73RegularContactStateSet epsilon
    rw [read]
    exact regular_stateTransport trace presentations p epsilon state regular
  have terminalRegular := terminal_regularContact_of_original tree d p epsilon fixed star
    targetRegular
  have budget := terminal_endGaussian_product tree d p epsilon gamma fixed star terminalRegular
  have full : target.incidence.fixedEndEdges = ∅ := targetFullCore output leaf
  rw [read, full, Finset.sum_empty, sub_zero] at budget
  rw [prefix_bottom_energy trace presentations epsilon state regular] at budget
  exact budget

/-- Reserve the ORIGINAL all-end Gaussian while assigning half of the
same root Gaussian to its complete actual extended word. Original contact
supplies energy conservation; no terminal all-end bound or missing rate
is assumed. -/
theorem word_terminal_gaussian_with_original_end_reserve_coSpineB
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (regular : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (gamma : ℝ) (nonnegative : 0 ≤ gamma) :
    let trace := output.word.trace leaf.1
    let tree := (outputCoSpineBCore output leaf select noTwo).1
    let target := output.word.target leaf.1
    let raw := trace.stateTransport state
    let fixed := definition73RestrictFixedPhase d target.incidence raw.1
    let star := (definition73RestrictStarPhase d target.incidence raw.1, raw.2)
    Real.exp (-gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
        ‖(state.1 edge).2‖ ^ 2) ≤
      Real.exp (-(gamma / 4) * ∑ edge ∈ source.molecule.data.incidence.endEdges,
        ‖(state.1 edge).2‖ ^ 2) *
      (∏ terminal : TerminalComponent tree,
        Real.exp (-(gamma / 2) *
          ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
            ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
          ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
            ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2))) := by
  intro trace tree target raw fixed star
  have budget := word_terminal_signed_gaussian_product_coSpineB output leaf select noTwo
    presentations state regular (gamma / 2)
  change (∏ terminal : TerminalComponent tree, _) = _ at budget
  rw [budget, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  let M := source.molecule.data.incidence
  have localEnergy := fun atom : M.Atom =>
    ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (regular atom)
  have path := source.molecule.wellFormed.linePathWellFormed
  have top := sum_topEnd_energy_eq_sum_bottomEnd_energy M path presentations
    (fun edge => (state.1 edge).2) localEnergy
  have ends := Finset.sum_union_inter (s₁ := M.bottomEndEdges) (s₂ := M.topEndEdges)
    (f := fun edge => ‖(state.1 edge).2‖ ^ 2)
  rw [M.bottomEndEdges_union_topEndEdges path,
    M.bottomEndEdges_inter_topEndEdges path, top] at ends
  have emptyNonnegative : 0 ≤ ∑ edge ∈ M.emptyEndEdges, ‖(state.1 edge).2‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have endBound : (∑ edge ∈ M.endEdges, ‖(state.1 edge).2‖ ^ 2) ≤
      2 * ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by linarith
  change -gamma * (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) ≤
    -(gamma / 4) * (∑ edge ∈ M.endEdges, ‖(state.1 edge).2‖ ^ 2) +
      -(gamma / 2) * (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)
  nlinarith

end

end Boltzmann.Estimates.Section92ActualWordGaussianAllocationB
