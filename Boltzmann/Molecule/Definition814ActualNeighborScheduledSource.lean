module

public import Boltzmann.Molecule.Definition814ActualNeighborRawCopyExtraction
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure

/-!
# Actual scheduled source with an original consumed O branch exposed

Locked source: Definition 7.3, Proposition 7.5, and Proposition 8.14,
printed pages 64--67 and 72--74, read in their complete contexts.
The original neighbor atom is located by the EXISTING schedule inverse.
Its actual prefix and suffix contain precisely the original preceding and
following atoms. The selected copy factor is exposed inside the actual
regular joint source, not an arbitrarily supplied replacement measure.

The complete future kernel remains inside the same observable. Its mass
is neither one nor independent of the intermediate state. The true
radial-time measure and the other original O branch remain at that state,
and the original flux occurs once per atom. This is one original atom
occurrence, even when both of its branches belong to the consumed mask.
No global class-wise exchange of the coupled radial measures is asserted.
All real radii, natural dimensions and measurable nonnegative tests remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.ActualNeighborScheduledSource

open Classical MeasureTheory ProbabilityTheory OriginalChainBranchResidual
open ActualNeighborRawCopyExtraction
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

-- Match the existing regular source's derived finite bottom carrier.
attribute [local instance 2000] Fintype.ofFinite

private theorem forward_append {State : Type*} [MeasurableSpace State]
    (before after : List (Kernel State State)) :
    definition73ForwardKernelComposition (before ++ after) =
      definition73ForwardKernelComposition after ∘ₖ
        definition73ForwardKernelComposition before := by
  induction after using List.reverseRecOn with
  | nil => simp
  | append_singleton after next ih =>
      rw [← List.append_assoc,
        definition73ForwardKernelComposition_append_singleton,
        definition73ForwardKernelComposition_append_singleton, ih,
        Kernel.comp_assoc]

private theorem forward_cons {State : Type*} [MeasurableSpace State]
    (next : Kernel State State) (after : List (Kernel State State)) :
    definition73ForwardKernelComposition (next :: after) =
      definition73ForwardKernelComposition after ∘ₖ next := by
  have h := forward_append [next] after
  simpa [definition73ForwardKernelComposition] using h

/-- Split at the actual inverse schedule index, not a supplied occurrence
or an alternative enumeration of the same atoms. -/
theorem actualSchedule_split (schedule : M.Definition73AtomLinearization)
    (atom : M.Atom) :
    (List.ofFn schedule.atomAt).take (schedule.indexOf atom).val ++
        atom :: (List.ofFn schedule.atomAt).drop ((schedule.indexOf atom).val + 1) =
      List.ofFn schedule.atomAt := by
  have bound : (schedule.indexOf atom).val < (List.ofFn schedule.atomAt).length := by
    simp
  have read : (List.ofFn schedule.atomAt)[(schedule.indexOf atom).val]'bound = atom := by
    simp
  have split := List.take_append_drop (schedule.indexOf atom).val
    (List.ofFn schedule.atomAt)
  rw [List.drop_eq_getElem_cons bound, read] at split
  exact split

local notation "State" => Definition73AllEdgeRealAssociatedVariables d M

/-- Exact complete raw word: the original prefix supplies the input to the
one selected atom, and the full original future stays inside its weight. -/
theorem lintegral_actualWord_extract_neighbor
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (segment : M.OvSegment) (index : Neighbor segment)
    (before after : List M.Atom) (epsilon : ℝ) (initial : State)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    let coordinate := neighborCoordinate hpath presentations segment index
    let continuation := definition73ForwardKernelComposition
      (after.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon)
    (∫⁻ final, F final ∂definition73ForwardKernelComposition
      ((before ++ coordinate.1 :: after).map fun atom =>
        (presentations atom).definition73RawAtomStateKernel epsilon) initial) =
      ∫⁻ middle,
        let incoming := (presentations coordinate.1).incomingPhasePair middle.1
        ∫⁻ upper, ∫⁻ time,
          definition73IncomingFlux epsilon (time, incoming) *
            ∫⁻ other, ∫⁻ final, F final
              ∂continuation (neighborUpdatedState hpath presentations segment index
                middle upper other time)
              ∂definition814SerialResidualDirac
                (neighborOtherIncoming hpath presentations segment index middle)
            ∂definition73RadialTimeMeasure
              (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon
            ∂definition814SerialResidualDirac (middle.1 (lowerBond segment index).val.val)
        ∂definition73ForwardKernelComposition
          (before.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon)
          initial := by
  dsimp only
  rw [List.map_append, List.map_cons, forward_append, forward_cons,
    Kernel.lintegral_comp _ _ _ hF]
  apply lintegral_congr
  intro middle
  exact lintegral_neighborRawStep_future_extract_copy
    hpath presentations segment index after epsilon middle hF

/-- The EXISTING regular joint measure has this exact original-neighbor
factor integral, with actual prefix/suffix and original all-bottom volume.
No substitute source, extra factorization or future-mass premise is used. -/
theorem lintegral_actualRegularSource_extract_neighbor
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (segment : M.OvSegment) (index : Neighbor segment) (epsilon : ℝ)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    let coordinate := neighborCoordinate hpath presentations segment index
    let before := (List.ofFn schedule.atomAt).take (schedule.indexOf coordinate.1).val
    let after := (List.ofFn schedule.atomAt).drop ((schedule.indexOf coordinate.1).val + 1)
    let continuation := definition73ForwardKernelComposition
      (after.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon)
    (∫⁻ final, F final ∂schedule.definition73ScheduledRegularJointMeasure
      presentations epsilon) =
      ∫⁻ bottom, ∫⁻ middle,
        let incoming := (presentations coordinate.1).incomingPhasePair middle.1
        ∫⁻ upper, ∫⁻ time,
          definition73IncomingFlux epsilon (time, incoming) *
            ∫⁻ other, ∫⁻ final, F final
              ∂continuation (neighborUpdatedState hpath presentations segment index
                middle upper other time)
              ∂definition814SerialResidualDirac
                (neighborOtherIncoming hpath presentations segment index middle)
            ∂definition73RadialTimeMeasure
              (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon
            ∂definition814SerialResidualDirac (middle.1 (lowerBond segment index).val.val)
        ∂definition73ForwardKernelComposition
          (before.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon)
          (definition73BottomSeed bottom)
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  dsimp only
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon hF]
  apply lintegral_congr
  intro bottom
  rw [schedule.definition73RawBottomBoundaryKernel_apply]
  have result := lintegral_actualWord_extract_neighbor hpath presentations segment index
    ((List.ofFn schedule.atomAt).take
      (schedule.indexOf (neighborCoordinate hpath presentations segment index).1).val)
    ((List.ofFn schedule.atomAt).drop
      ((schedule.indexOf (neighborCoordinate hpath presentations segment index).1).val + 1))
    epsilon (definition73BottomSeed bottom) hF
  simpa only [actualSchedule_split] using result

end

end Boltzmann.Molecule.RawIncidence.OvSegment.ActualNeighborScheduledSource
