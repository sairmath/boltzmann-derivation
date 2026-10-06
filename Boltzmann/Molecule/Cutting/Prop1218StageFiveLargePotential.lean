module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveCyclePotential
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveLinearBudget
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveLargeLoop

/-!
# The actual upper cycle bound telescopes on the same fixed-hull trace

Every recorded upper cycle supplies its actual region prefix and component
suffix. Its potential drop is bounded by its own prefix pair count, hence
by the pair count of its literal full list. Its own suffix supplies the
next no-single and upper terminal conditions. Induction over the original
LargeTrace adds these bounds and cancels the intermediate potentials.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The same cycle supplies the exact entry geometry required by its successor. -/
theorem p1218_stageFive_regionCycle_geometry
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {S₀ H S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveRegionCycleTrace S₀ H S steps T)
    (noTop : M.NoCTopFixedEndIn S S) :
    T ⊆ S ∧ M.NoCTopFixedEndIn T T ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      M.proposition1218StageTwoNoSingleComponents T T H := by
  cases trace with
  | mk _ _ _ _ _ _ _ phases _ terminal _ singles =>
      obtain ⟨_, prefixSubset, prefixNoTop⟩ := p1218_stageFive_regionTrace_actions
        path acyclic regular top bottom noTwo phases noTop
      obtain ⟨finalNoTop, finalTerminal⟩ := p1218_stageFive_singleTrace_geometry
        path acyclic regular top bottom noTwo singles prefixNoTop terminal
      exact ⟨(p1218_stageFive_singleTrace_remaining_subset singles).trans prefixSubset,
        finalNoTop, finalTerminal, p1218_stageFive_singleTrace_noSingle singles⟩

/-- The complete actual cycle's potential drop is paid by its literal 33A pieces. -/
theorem p1218_stageFive_regionCycle_potential_steps_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S₀ seeds S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)} (forest : M.IsForestIn hbond S₀)
    (trace : M.proposition1218StageFiveRegionCycleTrace S₀
      (M.proposition1218StageTwoComponentHull S₀ S₀ seeds) S steps T)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S S
      (M.proposition1218StageTwoComponentHull S₀ S₀ seeds)) :
    M.proposition1218StageTwoPotential S S - M.proposition1218StageTwoPotential T T ≤
      ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ) := by
  classical
  cases trace with
  | @mk A a P Q subset member region connected closed marks pStart phases exhausted _ _ singles =>
      have currentForest := M.opt1_isForestIn_of_subset hbond subset forest
      have inside : A ⊆ S := region.trans (p1218_lowerComponent_subset S S a)
      have markedNonempty : (A ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty := by
        apply Finset.card_pos.mp
        rw [marks]
        decide
      obtain ⟨b, marked⟩ := markedNonempty
      have nonempty : A.Nonempty := ⟨b, (Finset.mem_inter.mp marked).1⟩
      have potential := (p1218_stageFive_cycle_potential_bound path acyclic regular top bottom
        noTwo hbond subset member currentForest region connected nonempty noTop terminal noSingle
        P pStart phases exhausted singles).2
      have paid := p1218_stageFive_region_goodCount_paid path acyclic regular top bottom noTwo
        hbond currentForest inside connected closed marks noTop terminal P pStart phases exhausted
      have larger : P.thirtyThreeACount ≤ (P.steps ++ Q.steps).countP
          (fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) := by
        rw [List.countP_append]
        exact Nat.le_add_right _ _
      have largerReal : (P.thirtyThreeACount : ℝ) ≤
          (((P.steps ++ Q.steps).countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ) := by
        exact_mod_cast larger
      exact (potential.trans paid).trans largerReal

/-- Telescope source-derived cycle bounds on the original actual LargeTrace.
Every successor condition is read from the preceding actual cycle. -/
theorem p1218_stageFive_largeTrace_potential_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S₀ seeds S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)} (forest : M.IsForestIn hbond S₀)
    (trace : M.proposition1218StageFiveLargeTrace S₀
      (M.proposition1218StageTwoComponentHull S₀ S₀ seeds) S steps T)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S S
      (M.proposition1218StageTwoComponentHull S₀ S₀ seeds)) :
    M.proposition1218StageTwoPotential S S - M.proposition1218StageTwoPotential T T ≤
      ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ) := by
  induction trace with
  | nil _ => simp
  | cons cycle _ ih =>
      have headBound := p1218_stageFive_regionCycle_potential_steps_bound path acyclic regular
        top bottom noTwo hbond forest cycle noTop terminal noSingle
      obtain ⟨_, nextNoTop, nextTerminal, nextNoSingle⟩ :=
        p1218_stageFive_regionCycle_geometry path acyclic regular top bottom noTwo cycle noTop
      have tailBound := ih nextNoTop nextTerminal nextNoSingle
      simp only [List.countP_append, Nat.cast_add]
      linarith

end Boltzmann.Molecule.RawIncidence
