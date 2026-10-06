module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoCyclePotential

/-!
# The potential bound along the original census trace

Each recorded cycle already bounds its actual potential drop by the pair
count of its original complete step list. Its actual single-component
suffix supplies the next cycle's no-single condition. The original cut
range restricts to each head and tail, so induction on the same census
trace adds these bounds and cancels the intermediate potentials.

The lower carrier is always the original lower layer intersected with
the displayed whole state. No run, region or contact data is reselected,
and no numerical bound for an individual cycle is a caller premise.
This is the actual large-carrier phase estimate in the existing restricted
marked-component convention, not a completed quantitative Stage 2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Telescope the source-derived cycle bounds along the original census.
The same head data's actual D supplies the tail entry condition, and the
literal list append supplies the actual total pair count. -/
theorem p1218_censusTrace_potential_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoCensusTrace U S steps T)
    (initial : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoPotential S (U.lower ∩ S) -
        M.proposition1218StageTwoPotential T (U.lower ∩ T) ≤
      ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ) := by
  revert initial cutsH
  induction trace with
  | nil _ =>
      intro _ _
      simp
  | @cons S next T head rest cycle data _ _ _ ih =>
      intro initial cutsH
      have headCuts : ∀ sa ∈ head,
          sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower :=
        fun sa member => cutsH sa (List.mem_append_left rest member)
      have tailCuts : ∀ sa ∈ rest,
          sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower :=
        fun sa member => cutsH sa (List.mem_append_right head member)
      have headBound := p1218_cycleRemoteCharge_potential_steps_bound hpath hacyclic
        hreg htop hbottom hnoTwo hbond forest hno data
        (p1218_regionCycle_ready cycle) initial headCuts
      have tailBound := ih (p1218_cycleRemoteCharge_final_noSingle data) tailCuts
      simp only [List.countP_append, Nat.cast_add]
      linarith

end Boltzmann.Molecule.RawIncidence
