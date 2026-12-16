module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordTransport
public import Boltzmann.Estimates.Section14TerminalGaussianAllocation
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# The original Gaussian budget on the actual word's complete refined tree

Use the literal O-deletion prefix and the SAME refined co-spine tree of an
actual qualified word leaf. On its original readback graph, certified
bottom-end equivalences retain the original bottom energy through every
deletion. The existing complete-tree signed Gaussian identity then assigns
this original budget to all actual terminals. Copied fixed-end energies
cancel in that identity exactly once, including empty components.

This is the Gaussian readback input for the correlated original J in
(9.75). It does not assert an integral bound, an arbitrary-fiber contact
law, an allocation of positive all-end energies, or the full word rate.
The current co-spine is the published No33B branch; the actual 33B word
extension still needs its qualified producer. No alternate kernel is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordGaussianAllocation

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word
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

/-- The actual original word graph supplies a SINGLE Gaussian budget for
the complete refined tree: its signed terminal factors multiply to the
same original bottom Gaussian, after the literal deletion prefix. -/
theorem word_terminal_signed_gaussian_product
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (parameter : Parameters (wordSpine output leaf no33B).2 d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameter, state) ∈
      wordReadbackGraph output leaf no33B choices orientations presentations)
    (gamma : ℝ) :
    let trace := output.word.trace leaf.1
    let tree := (wordSpine output leaf no33B).1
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
  have regular : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet epsilon := graph.1
  have read := glue_restricted_phase raw.1
  have targetRegular : ∀ atom, (definition73GlueFixedPhase d target.incidence fixed star.1,
      star.2) ∈ (p atom).definition73RegularContactStateSet epsilon := by
    change ∀ atom, (definition73GlueFixedPhase d target.incidence
      (definition73RestrictFixedPhase d target.incidence raw.1)
      (definition73RestrictStarPhase d target.incidence raw.1), raw.2) ∈
      (p atom).definition73RegularContactStateSet epsilon
    rw [read]
    exact regular_stateTransport trace presentations p epsilon state regular
  have terminalRegular := terminal_regularContact_of_original tree d p epsilon fixed star targetRegular
  have budget := terminal_endGaussian_product tree d p epsilon gamma fixed star terminalRegular
  have full : target.incidence.fixedEndEdges = ∅ := targetFull output leaf
  rw [read, full, Finset.sum_empty, sub_zero] at budget
  rw [prefix_bottom_energy trace presentations epsilon state regular] at budget
  exact budget

/-- Reserve the ORIGINAL all-end Gaussian while assigning half of the
same root Gaussian to its complete actual word. Original contact supplies
energy conservation; no terminal all-end bound or missing rate is assumed. -/
theorem word_terminal_gaussian_with_original_end_reserve
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (parameter : Parameters (wordSpine output leaf no33B).2 d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameter, state) ∈
      wordReadbackGraph output leaf no33B choices orientations presentations)
    (gamma : ℝ) (nonnegative : 0 ≤ gamma) :
    let trace := output.word.trace leaf.1
    let tree := (wordSpine output leaf no33B).1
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
  have budget := word_terminal_signed_gaussian_product output leaf no33B choices orientations
    presentations parameter state graph (gamma / 2)
  change (∏ terminal : TerminalComponent tree, _) = _ at budget
  rw [budget, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  let M := source.molecule.data.incidence
  have localEnergy := fun atom : M.Atom =>
    ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (graph.1 atom)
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

end Boltzmann.Estimates.Section92ActualWordGaussianAllocation
