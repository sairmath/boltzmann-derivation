module

public import Boltzmann.Estimates.Section92ActualWordGaussianAllocationB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The bottom-to-terminal Gaussian allocation on the extended co-spine

The `{33B}`-carrying analog of the amplitude half of
`Section92ActualCoveredWordGaussianAmplitude`: the original bottom
Gaussian is bounded by the original-end reserve times the complete
extended-tree terminal allocation. This is the ENNReal wrapper of
`word_terminal_gaussian_with_original_end_reserve_coSpineB`; the weighted
payload branch waits for the extended readback graph (a separate later
producer). No `NoThirtyThreeB`, no integral bound and no rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitudeB

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open Section92ActualWordGaussianAllocationB
open scoped ENNReal BigOperators

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

private theorem realGaussianAllocation_toENNReal {ι : Type*} [Fintype ι]
    (beta bottomEnergy endEnergy : ℝ) (signedEnergy : ι → ℝ)
    (allocation : Real.exp (-(beta / 5) * bottomEnergy) ≤
      Real.exp (-((beta / 5) / 4) * endEnergy) *
        ∏ terminal, Real.exp (-((beta / 5) / 2) * signedEnergy terminal)) :
    ENNReal.ofReal (Real.exp (-(beta / 5) * bottomEnergy)) ≤
      ENNReal.ofReal (Real.exp (-(beta / 20) * endEnergy)) *
        ∏ terminal, ENNReal.ofReal (Real.exp (-(beta / 10) * signedEnergy terminal)) := by
  have quarter : (beta / 5) / 4 = beta / 20 := by ring
  have half : (beta / 5) / 2 = beta / 10 := by ring
  rw [quarter, half] at allocation
  have allocationNN := ENNReal.ofReal_le_ofReal allocation
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)] at allocationNN
  exact allocationNN

/-- The original bottom Gaussian is bounded by the original-end reserve
times the complete extended-tree terminal allocation, on the SAME actual
regular contact. -/
theorem bottomGaussian_le_wordTerminalGaussian_coSpineB
    (input : QualifiedSourceInput source family d epsilon)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta)
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (regular : ∀ atom, raw ∈
      (input.presentations atom).definition73RegularContactStateSet epsilon) :
    let trace := output.word.trace leaf.1
    let tree := (outputCoSpineBCore output leaf select noTwo).1
    let target := output.word.target leaf.1
    let transported := trace.stateTransport raw
    let fixed := definition73RestrictFixedPhase d target.incidence transported.1
    let star := (definition73RestrictStarPhase d target.incidence transported.1, transported.2)
    ENNReal.ofReal (Real.exp (-(beta / 5) *
      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-(beta / 20) *
        ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)) *
        ∏ terminal : TerminalComponent tree,
          ENNReal.ofReal (Real.exp (-(beta / 10) *
            ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
              ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
              ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2))) := by
  intro trace tree target transported fixed star
  with_reducible exact (@realGaussianAllocation_toENNReal (TerminalComponent tree)
    (terminalComponentFintype tree) beta
    (∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(raw.1 edge).2‖ ^ 2)
    (∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(raw.1 edge).2‖ ^ 2)
    (fun terminal : TerminalComponent tree =>
      (∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
        ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2) -
        ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
          ‖((terminalState tree d fixed star terminal).1 edge).2‖ ^ 2)
    (word_terminal_gaussian_with_original_end_reserve_coSpineB
      output leaf select noTwo input.presentations raw regular
        (beta / 5) (div_nonneg betaNonnegative (by norm_num))))

end

end Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitudeB
