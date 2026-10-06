module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveOldMarksSurvival
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOldMarkedComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvInsert
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoCyclePotential

/-!
# The actual upper cycle marked and potential estimates

The same prefix and component suffix preserve all old marks outside the
original good closure. The final marked set adds exactly the surviving new
boundary atoms, all of actual degree three. The old quotient cover and the
proved insertion bound give (13.11). Combining it with the exact ordinary
component balance cancels the boundary count and gives the potential bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The marked estimate and potential comparison belong to these same
actual upper traces; no marked-set or numerical certificate is an input. -/
theorem p1218_stageFive_cycle_potential_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S₀ seeds S A T : Finset M.Atom} {a : M.Atom}
    {singleSteps : List (Finset M.Atom × Finset M.Atom)}
    (subset : S ⊆ S₀)
    (member : a ∈ M.proposition1218StageTwoComponentHull S₀ S₀ seeds ∩ S)
    (forest : M.IsForestIn hbond S)
    (region : A ⊆ M.proposition1218StageTwoLowerComponent S S a)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (nonempty : A.Nonempty)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S S
      (M.proposition1218StageTwoComponentHull S₀ S₀ seeds))
    (R : M.proposition1217Run) (start : R.start = S)
    (phases : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅)
    (singles : M.proposition1218StageFiveSingleComponentsTrace S₀
      (M.proposition1218StageTwoComponentHull S₀ S₀ seeds) R.remaining singleSteps T) :
    M.proposition1218OvComponentNumber S (M.proposition1218StageTwoDegreeThree S S) ≤
      M.proposition1218OvComponentNumber T (M.proposition1218StageTwoDegreeThree T T) +
      (M.proposition1218StageTwoGoodComponents S S A).card +
      2 * (M.proposition1218StageFiveBoundarySurvivors S A).card ∧
    M.proposition1218StageTwoPotential S S - M.proposition1218StageTwoPotential T T ≤
      1 / 5 + ((M.proposition1218StageTwoGoodComponents S S A).card : ℝ) / 10 := by
  classical
  have ordinary := (p1218_stageFive_cycle_component_budget path acyclic regular top bottom
    noTwo hbond subset member forest region connected nonempty noTop terminal noSingle
    R start phases exhausted singles).2.2.2
  obtain ⟨_, degrees, finalMarks⟩ := p1218_stageFive_cycle_marked_survival path acyclic regular
    top bottom noTwo hbond subset member forest region connected nonempty noTop terminal noSingle
    R start phases exhausted singles
  have prefixSubset := (p1218_stageFive_regionTrace_actions path acyclic regular top bottom
    noTwo phases noTop).2.1
  have finalSubset := (p1218_stageFive_singleTrace_remaining_subset singles).trans prefixSubset
  have old := p1218_goodClosure_oldComponentNumber_le (S := S) (T := T) (L := S) (A := A) finalSubset
  have merged := p1218_ovComponentNumber_union_degreeThree path regular T
    (M.proposition1218StageTwoDegreeThree S S \ M.proposition1218StageTwoGoodClosure S S A)
    (M.proposition1218StageFiveBoundarySurvivors S A) degrees
  rw [← finalMarks] at merged
  have marked : M.proposition1218OvComponentNumber S (M.proposition1218StageTwoDegreeThree S S) ≤
      M.proposition1218OvComponentNumber T (M.proposition1218StageTwoDegreeThree T T) +
      (M.proposition1218StageTwoGoodComponents S S A).card +
      2 * (M.proposition1218StageFiveBoundarySurvivors S A).card := by omega
  refine ⟨marked, ?_⟩
  have ordinaryReal : ((M.proposition1218StageTwoLowerComponents S S).card : ℝ) +
      ((M.proposition1218StageFiveBoundarySurvivors S A).card : ℝ) =
      ((M.proposition1218StageTwoLowerComponents T T).card : ℝ) + 1 := by
    exact_mod_cast ordinary
  have markedReal : (M.proposition1218OvComponentNumber S
      (M.proposition1218StageTwoDegreeThree S S) : ℝ) ≤
      (M.proposition1218OvComponentNumber T (M.proposition1218StageTwoDegreeThree T T) : ℝ) +
      ((M.proposition1218StageTwoGoodComponents S S A).card : ℝ) +
      2 * ((M.proposition1218StageFiveBoundarySurvivors S A).card : ℝ) := by
    exact_mod_cast marked
  unfold proposition1218StageTwoPotential
  linarith

end Boltzmann.Molecule.RawIncidence
