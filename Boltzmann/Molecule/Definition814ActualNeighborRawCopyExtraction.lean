module

public import Boltzmann.Molecule.Definition814OriginalChainBranchResidual
public import Boltzmann.Molecule.Definition814OverlapFactorCompatibility
public import Boltzmann.Molecule.Definition73RawLocalFactorIntegral
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Extract one actual original-bond copy factor from a true raw O step

Locked source: Definition 7.3 (7.4), Remark 7.7 and Proposition 8.14
(8.5), printed pages 64--67 and 71--74. The complete relevant context
was reread and the page-73 formulas inspected visually.

An actual internal neighbor of an original maximal ov-segment determines
one original O atom AND one of its two ordered serial branches. The
selected upper-bond phase is integrated against the literal translated
residual Dirac rooted at the SAME original lower-bond phase. This copy
integral is placed outside the remaining actual radial-time integral.
The other branch remains a genuine copy factor, the incoming flux occurs
exactly once, and the complete original state update is retained inside
the SAME arbitrary measurable future observable.

The local kernel is the existing strict-regular raw atom kernel. Its
radial measure is neither ordinary time volume nor assumed unit mass.
No extra incoming-contact, positive-dimension or positive-radius premise
is introduced. This is one actual forward raw-step extraction, not a
global reordering of dependent radial measures or the independent full
star-operator identity. A second consumed branch at the same atom must
not introduce a second radial or flux factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.ActualNeighborRawCopyExtraction

open Classical MeasureTheory ProbabilityTheory OriginalChainBranchResidual
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (segment : M.OvSegment) (index : Neighbor segment)

local notation "coordinate" => neighborCoordinate hpath presentations segment index
local notation "presentation" => presentations coordinate.1
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M

/-- The other ORIGINAL bottom-edge phase, with the actual serial branch
complement, rather than an independently supplied spectator phase. -/
def neighborOtherIncoming (state : State) : PhasePoint d :=
  state.1 (branchBottomEdge presentations (coordinate.1, !coordinate.2))

/-- Insert the selected bond and other branch in their actual original
ordered slots, and write the SAME signed time into the actual O atom. -/
def neighborUpdatedState (state : State) (upper other : PhasePoint d) (time : ℝ) : State :=
  (presentations coordinate.1).updateAllEdgePhaseTimeState state
    ((if coordinate.2 then (other, upper) else (upper, other)), time)

/-- On the two actual incoming phases, the reindexed update is exactly the
original serial O update, not merely an agreement on the selected bond. -/
theorem neighborUpdatedState_at_incoming (state : State) (time : ℝ) :
    neighborUpdatedState hpath presentations segment index state
        (state.1 (lowerBond segment index).val.val)
        (neighborOtherIncoming hpath presentations segment index state) time =
      (presentations coordinate.1).updateAllEdgePhaseTimeState state
        ((presentations coordinate.1).incomingPhasePair state.1, time) := by
  have bottom := (neighborCoordinate_spec hpath presentations segment index).2.1
  dsimp only [neighborUpdatedState, neighborOtherIncoming]
  rw [← bottom]
  cases branch : coordinate.2 <;>
    simp [branchBottomEdge, branch,
      RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair]

/-- Every output writes the extracted variable at the literal ORIGINAL
upper bond identified by the internal-neighbor theorem. -/
theorem neighborUpdatedState_upperBond (state : State)
    (upper other : PhasePoint d) (time : ℝ) :
    (neighborUpdatedState hpath presentations segment index state upper other time).1
        (upperBond segment index).val.val = upper := by
  have top := (neighborCoordinate_spec hpath presentations segment index).2.2
  rw [← top]
  cases branch : coordinate.2 with
  | false =>
      simpa [neighborUpdatedState, branchTopEdge, branch,
        RawIncidence.Definition73AtomBranchPresentation.updateAllEdgePhaseTimeState] using
        (presentations coordinate.1).updateOutgoingAllEdgePhase_apply_first hpath state.1 (upper, other)
  | true =>
      simp [neighborUpdatedState, branchTopEdge, branch,
        RawIncidence.Definition73AtomBranchPresentation.updateAllEdgePhaseTimeState]

/-- The selected-copy extraction retains the actual signed event clock. -/
theorem neighborUpdatedState_time (state : State)
    (upper other : PhasePoint d) (time : ℝ) :
    (neighborUpdatedState hpath presentations segment index state upper other time).2
        coordinate.1 = time :=
  (presentations coordinate.1).updateAllEdgePhaseTimeState_time_self state _

/-- Every unrelated original clock remains unchanged by this actual write. -/
theorem neighborUpdatedState_other_time (state : State)
    (upper other : PhasePoint d) (time : ℝ) (atom : M.Atom)
    (different : atom ≠ coordinate.1) :
    (neighborUpdatedState hpath presentations segment index state upper other time).2 atom =
      state.2 atom :=
  (presentations coordinate.1).updateAllEdgePhaseTimeState_time_of_ne state _ different

/-- Every edge outside the original atom's actual output support is kept;
the test below therefore still observes the complete original state. -/
theorem neighborUpdatedState_other_edge (state : State)
    (upper other : PhasePoint d) (time : ℝ) (edge : M.Edge)
    (outside : edge ∉ (presentations coordinate.1).outgoingEdgeSupport) :
    (neighborUpdatedState hpath presentations segment index state upper other time).1 edge =
      state.1 edge :=
  (presentations coordinate.1).updateAllEdgePhaseTimeState_phase_apply_of_not_mem state _ edge outside

/-- Extract precisely one ACTUAL original internal bond-copy coordinate
from the true raw O atom kernel. The real radial-time law, single incoming
flux, other original serial copy, and SAME full-state test all remain.
Only the vector-copy Diracs are evaluated in the proof; the radial-time
measure is not replaced, normalized, or moved to a different input pair. -/
theorem lintegral_neighborRawStep_extract_copy
    (epsilon : ℝ) (state : State) {F : State → ℝ≥0∞} (hF : Measurable F) :
    let incoming := (presentations coordinate.1).incomingPhasePair state.1
    (∫⁻ final, F final ∂(presentations coordinate.1).definition73RawAtomStateKernel epsilon state) =
      ∫⁻ upper, ∫⁻ time,
        definition73IncomingFlux epsilon (time, incoming) *
          ∫⁻ other, F (neighborUpdatedState hpath presentations segment index
            state upper other time)
            ∂definition814SerialResidualDirac
              (neighborOtherIncoming hpath presentations segment index state)
          ∂definition73RadialTimeMeasure
            (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon
          ∂definition814SerialResidualDirac (state.1 (lowerBond segment index).val.val) := by
  dsimp only
  rw [(presentations coordinate.1).lintegral_definition73RawAtomStateKernel_eq_localFactors epsilon state hF]
  simp_rw [lintegral_definition814SerialResidualDirac]
  apply lintegral_congr
  intro time
  rw [(neighborCoordinate_spec hpath presentations segment index).1,
    lintegral_definition73FluxVectorKernel, neighborUpdatedState_at_incoming]
  rfl

/-- An actual finite future raw word may be retained inside the SAME test.
It acts after this actual O step, with all shared original state coordinates
and clocks passed into it. No future-weight measurability or normalization
is assumed: measurability follows from the existing kernel integral API. -/
theorem lintegral_neighborRawStep_future_extract_copy
    (future : List M.Atom) (epsilon : ℝ) (state : State)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    let continuation := definition73ForwardKernelComposition
      (future.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon)
    let incoming := (presentations coordinate.1).incomingPhasePair state.1
    (∫⁻ final, F final
      ∂(continuation ∘ₖ (presentations coordinate.1).definition73RawAtomStateKernel epsilon) state) =
      ∫⁻ upper, ∫⁻ time,
        definition73IncomingFlux epsilon (time, incoming) *
          ∫⁻ other, ∫⁻ final, F final
            ∂continuation (neighborUpdatedState hpath presentations segment index
              state upper other time)
            ∂definition814SerialResidualDirac
              (neighborOtherIncoming hpath presentations segment index state)
          ∂definition73RadialTimeMeasure
            (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon
          ∂definition814SerialResidualDirac (state.1 (lowerBond segment index).val.val) := by
  dsimp only
  rw [Kernel.lintegral_comp _ _ _ hF]
  exact lintegral_neighborRawStep_extract_copy hpath presentations segment index
    epsilon state hF.lintegral_kernel

end

end Boltzmann.Molecule.RawIncidence.OvSegment.ActualNeighborRawCopyExtraction
