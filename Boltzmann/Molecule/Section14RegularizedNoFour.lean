module

public import Boltzmann.Molecule.Section14RootSegmentComponents
public import Boltzmann.Molecule.Section14RegularizedDown
public import Boltzmann.Molecule.Cutting.Prop122Down

/-!
# Point 5: no four-piece in the actual regularized DOWN run

Every output component has a produced degree-three atom. The existing
DOWN theorem says that a four-piece could only be cut when every surviving
atom has degree four. An original degree-three witness either survives
(and degree cannot increase), or the path to it crosses a broken segment
(and gives a surviving degree at most three). Both alternatives contradict
that theorem. Thus the complete physical-input run contains only 2, 3 and
33A elementary pieces; all three forbidden types in (14.30) are absent.
The good-piece lower bound remains a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

private theorem section14_no_four_step
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (components : ∀ atom : M.Atom, ∃ witness : M.Atom, M.OvConnected atom witness ∧ M.degree witness = 3)
    {st next : RawIncidence.DownState M} {A : Finset M.Atom}
    (step : M.DownStep st A next) (invariant : M.DownInvariant st) (mono : M.MonoDownProperty st) :
    ¬ M.PieceIsFour st.remaining A := by
  intro four
  have allFour := M.downStep_allDegreeFour_of_pieceIsFour path acyclic regular top bottom step invariant mono four
  obtain ⟨atom, atoms, _⟩ := four
  have member := M.downMem_remaining_of_mem_cut step invariant
    (show atom ∈ A by rw [atoms]; exact Finset.mem_singleton_self _)
  obtain ⟨witness, route, degree⟩ := components atom
  by_cases survives : witness ∈ st.remaining
  · have loss := M.degreeIn_add_card_newlyFixedPortsAt path regular (Finset.subset_univ st.remaining) survives
    rw [M.degreeIn_univ_eq_degree path acyclic, degree, allFour witness survives] at loss
    omega
  · obtain ⟨inside, inState, outside, outState, adjacent⟩ :=
      M.exists_boundary_of_ovConnected route member survives
    obtain ⟨port, owner, inSegment⟩ := M.exists_port_mem_segmentAtoms_of_ovAdjacent adjacent
    have low := M.degreeIn_le_three_of_broken path top bottom owner
      (fun intact => outState (intact inSegment))
    rw [allFour inside inState] at low
    omega

namespace LabeledMolecule

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- No step of any actual regularized DOWN execution produces a four-piece,
including when regularization disconnected the original molecule. -/
theorem section14RegularizedData_down_not_four
    (noLinks : M.data.incidence.linkCount = 0)
    {fin st next : RawIncidence.DownState
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence}
    {A : Finset (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.Atom}
    (occurs : (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.d122a_DownStepOccursIn
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.initialDownState fin st A next) :
    ¬ (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.PieceIsFour st.remaining A := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  have path := Section14RootSegment.incidence_linePathWellFormed Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic Root (Boundary).wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have top : output.AtomsHaveTwoTopPorts := (Boundary).wellFormed.atomsHaveTwoTopPorts
  have bottom : output.AtomsHaveTwoBottomPorts := (Boundary).wellFormed.atomsHaveTwoBottomPorts
  obtain ⟨invariant, mono⟩ := output.monoDownProperty_downReaches path acyclic regular top bottom occurs.1
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
    (output.monoDownProperty_initialDownState
      (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1)
  exact section14_no_four_step output path acyclic regular top bottom
    (M.section14RegularizedData_component_has_degree_three uniqueRoot connected hasAtom noLinks)
    occurs.2.1 invariant mono

/-- On the concrete regularization of the original physically realized
input, a complete DOWN execution has none of the three forbidden shapes
33B, 4 or 44 from (14.30). No good-piece count is asserted here. -/
theorem section14RegularizedData_physical_down_allowed_shapes
    (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ fin : RawIncidence.DownState output,
      output.DownReaches output.initialDownState fin ∧ fin.remaining = ∅ ∧
      ∀ (st : RawIncidence.DownState output) (A : Finset output.Atom)
        (next : RawIncidence.DownState output),
        output.d122a_DownStepOccursIn output.initialDownState fin st A next → A.Nonempty →
        (output.PieceIsTwo st.remaining A ∨ output.PieceIsThree st.remaining A ∨
          output.PieceIsThirtyThreeA st.remaining A) ∧ output.PieceIsElementary st.remaining A ∧
        ¬ output.PieceIsThirtyThreeB st.remaining A ∧ ¬ output.PieceIsFour st.remaining A ∧
        ¬ output.PieceIsFortyFour st.remaining A := by
  obtain ⟨fin, run, done, shapes⟩ := M.section14RegularizedData_physical_down_run
    uniqueRoot connected hasAtom noLinks reduction presentations regular
  refine ⟨fin, run, done, ?_⟩
  intro st A next occurs nonempty
  obtain ⟨shape, elementary, no44, no33B⟩ := shapes st A next occurs nonempty
  have no4 := M.section14RegularizedData_down_not_four uniqueRoot connected hasAtom noLinks occurs
  refine ⟨?_, elementary, no33B, no4, no44⟩
  rcases shape with two | three | four | pair
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact False.elim (no4 four)
  · exact Or.inr (Or.inr pair)

end LabeledMolecule
end
end Boltzmann.Molecule
