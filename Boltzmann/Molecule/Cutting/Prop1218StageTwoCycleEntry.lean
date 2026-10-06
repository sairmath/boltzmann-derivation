module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLinearSource

/-!
# Entry conditions at a cycle of the original census trace

An occurrence follows only the existing census constructors and retains
their cycle and contact data. It is a proposition about those constructors,
not a new execution or a function extracting data from a proof. The proof
index is not claimed to distinguish unique histories under proof irrelevance.

The original initial no-single condition propagates forward because each
cycle ends with its actual single-component trace. The original whole-list
cut confinement passes to each cycle and to its same preSingle prefix.
Its exact endpoint then forces the entire good closure into the fixed
original large carrier. The selected anchor's actual component lies there
as well. No new region, Run, contact assignment, or numerical certificate is
chosen, and no current canonicality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Locate a cycle and its contact data through existing census constructors.
The relation permits direct use at every original cons, without asserting
that its proof index determines a unique decomposition or history. -/
inductive proposition1218StageTwoCensusOccurrence (M : RawIncidence)
    (U : M.proposition1217UD) :
    ∀ {S₀ T₀ : Finset M.Atom}
      {allSteps : List (Finset M.Atom × Finset M.Atom)},
      M.proposition1218StageTwoCensusTrace U S₀ allSteps T₀ →
      ∀ {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)},
        M.proposition1218StageTwoRegionCycleTrace U S steps T →
        M.proposition1218StageTwoCycleRemoteCharge U S steps T → Prop
  | here {S next T : Finset M.Atom}
      {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps next)
      (data : M.proposition1218StageTwoCycleRemoteCharge U S steps next)
      (positive : 1 ≤ data.preSingle.thirtyThreeACount)
      (census : M.proposition1218StageTwoCycleCensus U S steps next data)
      (tail : M.proposition1218StageTwoCensusTrace U next rest T) :
      proposition1218StageTwoCensusOccurrence M U
        (.cons cycle data positive census tail) cycle data
  | there {S₀ next T₀ : Finset M.Atom}
      {headSteps rest : List (Finset M.Atom × Finset M.Atom)}
      (headCycle : M.proposition1218StageTwoRegionCycleTrace U S₀ headSteps next)
      (headData : M.proposition1218StageTwoCycleRemoteCharge U S₀ headSteps next)
      (headPositive : 1 ≤ headData.preSingle.thirtyThreeACount)
      (headCensus : M.proposition1218StageTwoCycleCensus U S₀ headSteps next headData)
      (tail : M.proposition1218StageTwoCensusTrace U next rest T₀)
      {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
      {cycle : M.proposition1218StageTwoRegionCycleTrace U S steps T}
      {data : M.proposition1218StageTwoCycleRemoteCharge U S steps T}
      (occurrence : proposition1218StageTwoCensusOccurrence M U tail cycle data) :
      proposition1218StageTwoCensusOccurrence M U
        (.cons headCycle headData headPositive headCensus tail) cycle data

/-- Natural entry and cut-range conclusions for the located original cycle.
The source trace and its original whole-list bounds produce these fields. -/
structure proposition1218StageTwoCycleOccurrenceContext (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) : Prop where
  entryNoSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
    (M.proposition1218StageTwoLargeCarrier U.state U.lower)
  cutsH : ∀ sa ∈ steps,
    sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower

/-- The existing single-component trace finishes with its recorded no-single
condition, independently of how many components it has removed. -/
theorem p1218_singleComponentsTrace_noSingle
    {U : M.proposition1217UD} {H S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoSingleComponentsTrace U H S steps T) :
    M.proposition1218StageTwoNoSingleComponents T (U.lower ∩ T) H := by
  induction trace with
  | nil done => exact done
  | cons _ _ _ _ _ _ ih => exact ih

/-- The same data's original suffix supplies the next cycle's no-single
condition on the fixed original large carrier. -/
theorem p1218_cycleRemoteCharge_final_noSingle
    {U : M.proposition1217UD} {S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) :
    M.proposition1218StageTwoNoSingleComponents T (U.lower ∩ T)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower) :=
  p1218_singleComponentsTrace_noSingle data.singlesTrace

/-- Actual confinement of the same prefix and its exact endpoint force all
of its good closure into the original H, including its selected region. -/
theorem p1218_cycleRemoteCharge_closure_subset_largeCarrier
    {U : M.proposition1217UD} {S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region ⊆
      M.proposition1218StageTwoLargeCarrier U.state U.lower := by
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  have regionLower : data.region ⊆ U.lower ∩ S :=
    data.selection.region.subsetLarge.trans (p1218_componentHull_subset S (U.lower ∩ S) _)
  have closureState :
      M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region ⊆ S :=
    (p1218_goodClosure_subset (S := S) regionLower).trans Finset.inter_subset_right
  have prefixCuts : ∀ sa ∈ data.preSingle.steps, sa.2 ⊆ H := by
    intro sa member
    apply cutsH sa
    exact data.pieces.symm ▸ List.mem_append_left data.singles.steps member
  have outside : data.preSingle.remaining \ H = data.preSingle.start \ H :=
    p1218_remaining_outside H data.preSingle.start data.preSingle.steps prefixCuts
  have same :
      (S \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region) \ H =
        S \ H :=
    (congrArg (fun X => X \ H) data.prefixEnd).symm.trans
      (outside.trans (congrArg (fun X => X \ H) data.prefixStart))
  intro a member
  by_contra notInH
  have initial : a ∈ S \ H := Finset.mem_sdiff.mpr ⟨closureState member, notInH⟩
  have survives : a ∈
      (S \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region) \ H :=
    same.symm ▸ initial
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp survives).1).2 member

/-- The selected anchor's actual cycle-entry component stays in the
original H, using component monotonicity on the same restricted state. -/
theorem p1218_cycleRemoteCharge_component_subset_largeCarrier
    {U : M.proposition1217UD} {S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) data.anchor ⊆
      M.proposition1218StageTwoLargeCarrier U.state U.lower := by
  have closure := p1218_cycleRemoteCharge_closure_subset_largeCarrier data cutsH
  have region := (p1218_subset_goodClosure S (U.lower ∩ S) data.region).trans closure
  exact p1218_currentComponent_subset_largeCarrier data.subset
    (region data.selection.anchor_mem)

/-- Propagate the original entry condition and cut range to a located
cycle. Every tail receives its own preceding data's actual suffix result. -/
theorem p1218_censusOccurrence_context
    {U : M.proposition1217UD} {S₀ T₀ : Finset M.Atom}
    {allSteps : List (Finset M.Atom × Finset M.Atom)}
    {trace : M.proposition1218StageTwoCensusTrace U S₀ allSteps T₀}
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    {cycle : M.proposition1218StageTwoRegionCycleTrace U S steps T}
    {data : M.proposition1218StageTwoCycleRemoteCharge U S steps T}
    (occurrence : M.proposition1218StageTwoCensusOccurrence U trace cycle data)
    (initial : M.proposition1218StageTwoNoSingleComponents S₀ (U.lower ∩ S₀)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cuts : ∀ sa ∈ allSteps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoCycleOccurrenceContext U S steps T data := by
  revert initial cuts
  induction occurrence with
  | here =>
      intro initial cuts
      exact ⟨initial, fun sa member => cuts sa (List.mem_append_left _ member)⟩
  | there _ headData _ _ _ _ ih =>
      intro _ cuts
      exact ih (p1218_cycleRemoteCharge_final_noSingle headData)
        (fun sa member => cuts sa (List.mem_append_right _ member))

end Boltzmann.Molecule.RawIncidence
