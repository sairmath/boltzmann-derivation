module

public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionCountsLocal

/-!
# Global exact counts after the initial closure

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
page 186. Counts are obtained by composing the actual phase executors,
not by postulating a global count invariant. The plan's two/three counts
are computed from original closure cardinalities and insertion lengths.
Its qualified closure order is not silently identified with the printed
global-lowest instruction. Physical goodness remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Exact two/three/four/A counts and elementary status for the same
complete actual execution, through its terminal singleton growth phase. -/
theorem Section15GrowthExecutionPlan.actual_profile
    {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A : Finset M.Atom}
    (plan : M.Section15GrowthExecutionPlan h A)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X h A ∪ A))
      (Finset.univ \ (M.section15X h A ∪ A))).ToyCutIncidenceMap data.incidence) :
    Section15GrowthOutputProfile
      (plan.actual path acyclic allC full top bottom noTwo data wf stateMap).outputs
      plan.twoCount plan.threeCount 0 plan.activeCount := by
  induction plan generalizing data with
  | finish added growth =>
      have shapes := growth.singleton_actual_threes path acyclic allC full top bottom noTwo
        data wf stateMap
      exact section15Growth_profile_of_threes _ added.length shapes.1 shapes.2
  | @active A B added growth w m activation tail ih =>
      let paired := growth.paired_actual path acyclic allC full top bottom noTwo activation
        data wf stateMap
      let cleanup := M.section15ClosureCutAfterPartner h acyclic allC top bottom w activation
        paired.remainder paired.remainderWellFormed paired.stateMap
      have first := growth.paired_actual_profile path acyclic allC full top bottom noTwo
        w activation data wf stateMap
      have middleShapes := M.section15ClosureCutAfterPartner_spec h path acyclic allC full
        top bottom w activation paired.remainder paired.remainderWellFormed paired.stateMap
      have middle : Section15GrowthOutputProfile cleanup.outputs
          ((M.section15X h B).card - 1) 0 0 0 :=
        section15Growth_profile_of_twos _ _ middleShapes.1
          (fun output member => (middleShapes.2.2.1 output member).1)
      have last := ih cleanup.remainder cleanup.remainderWellFormed cleanup.stateMap
      have combined := first.append (middle.append last)
      simpa only [Section15GrowthExecutionPlan.actual, Section15GrowthExecutionPlan.twoCount,
        Section15GrowthExecutionPlan.threeCount, Section15GrowthExecutionPlan.activeCount,
        Nat.zero_add, Nat.add_zero] using combined

end
end Boltzmann.Molecule.RawIncidence
