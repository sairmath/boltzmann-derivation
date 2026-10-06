module

public import Boltzmann.Estimates.Prop1215ActualZeroComponentMark
public import Boltzmann.Estimates.Prop1215ActualOneAttachmentMark
public import Boltzmann.Molecule.Cutting.Prop1215CurrentZeroCleanup

/-!
# Actual zero-Four cleanup and its strong lower-component alternative

The literal terminal partition supplies actual zero-attachment marks.
Construct one current-component DOWN cleanup and use its same survivor
degrees to prove the one-attachment marks. Every remaining lower component
has two attachments or one attachment and a degree-three atom. Keep every
step, source component, retained port form and degree of that same run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Actual terminal band data construct their own zero-Four suffix and
strong current-component alternative, without an Opt1Geometry premise. -/
theorem q1215_actual_boundary_strong_cleanup
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) (C : M.Opt1Setup) (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (S : Finset M.Atom) (inside : S ⊆ C.band \ C.isolated)
    (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (noBottom : M.NoCBottomFixedEndIn S (C.downSet S)) :
    ∃ P : M.proposition1217Run,
      P.start = S ∧ P.remaining ⊆ S ∧ C.upSet S ⊆ P.remaining ∧
      M.NoCBottomFixedEndIn P.remaining (C.downSet S ∩ P.remaining) ∧
      (∀ a ∈ C.downSet S ∩ P.remaining, M.degreeIn P.remaining a ≠ 2) ∧
      (∀ K ∈ M.proposition1218StageTwoLowerComponents P.remaining (C.downSet S ∩ P.remaining),
        2 ≤ (M.udIntactBondsBetween C.hbond P.remaining K (C.upSet S)).card ∨
          (M.udIntactBondsBetween C.hbond P.remaining K (C.upSet S)).card = 1 ∧
            ∃ n ∈ K, M.degreeIn P.remaining n = 3) ∧
      P.fourCount = 0 ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ p : M.Port, M.portAtom p ∈ P.remaining → M.portForm P.remaining p = M.portForm S p) ∧
      (∀ n ∈ P.remaining, M.degreeIn P.remaining n = M.degreeIn S n) ∧
      (∀ sa ∈ P.steps, ∃ K ∈ M.proposition1218StageTwoLowerComponents S (C.downSet S),
        (M.udIntactBondsBetween C.hbond S K (C.upSet S)).card = 0 ∧ sa.2 ⊆ K) := by
  let U := q1215_option1_terminal_partition C S
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b :=
    q1215_actual_downSet_not_parent_upSet C zetaOrdered middle ordered
      (inside.trans Finset.sdiff_subset)
  have lowerTerminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2 := by
    intro a lower
    exact terminal a (proposition1217_lower_subset_state U lower)
  have marks : ∀ a ∈ U.lower,
      (M.udIntactBondsBetween C.hbond U.state
        (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0 →
      ∃ n ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a,
        M.degreeIn U.state n = 3 := by
    intro a lower zero
    exact q1215_actual_zero_component_has_degreeThree path acyclic regular top bottom
      zetaOrdered middle inside terminal noBottom lower zero
  obtain ⟨P, start, subset, keep, finalBottom, finalTerminal, positive, four,
    shapes, forms, degrees, origin⟩ := q1215_currentZeroCleanup_exists path acyclic regular top bottom
      noTwo C.hbond U noReverse noBottom lowerTerminal marks
  refine ⟨P, start, subset, keep, finalBottom, finalTerminal, ?_, four, shapes, forms, degrees, origin⟩
  intro K member
  by_cases two : 2 ≤ (M.udIntactBondsBetween C.hbond P.remaining K (C.upSet S)).card
  · exact Or.inl two
  · have pos := positive K member
    have one : (M.udIntactBondsBetween C.hbond P.remaining K (C.upSet S)).card = 1 := by
      change 0 < (M.udIntactBondsBetween C.hbond P.remaining K (C.upSet S)).card at pos
      omega
    obtain ⟨a, lower, component⟩ :=
      (p1218_mem_lowerComponents P.remaining (C.downSet S ∩ P.remaining) K).mp member
    subst K
    exact Or.inr ⟨one, q1215_actual_one_attachment_has_degreeThree path acyclic regular top bottom
      zetaOrdered middle (inside.trans Finset.sdiff_subset) terminal noBottom subset degrees lower one⟩

end Boltzmann.HardSphere
