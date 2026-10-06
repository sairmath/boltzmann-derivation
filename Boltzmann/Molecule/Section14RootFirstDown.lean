module

public import Boltzmann.Molecule.Section14RegularizedPairCreator

/-!
# Begin the actual DOWN execution with the original root atom

The root atom is highest among the initial degree-three atoms, because
all initial fixed ports lie on its original particle line. Two initially
fixed degree-three atoms cannot be cut as a pair, by the established
original NoTwo argument. Thus choosing the root and cutting it singly is
an actual legal DOWN prefix. This is needed to supply an earlier free
reference when a later pair still has an initial root fixed end.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
local notation "rootAtom" => M.section14RootAtom uniqueRoot connected hasAtom

/-- The original root atom is an admissible highest degree-three choice
in the concrete regularized output, including when that output disconnected. -/
theorem section14RegularizedData_root_highest_three (noLinks : M.data.incidence.linkCount = 0) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    output.IsHighestIn (Finset.univ.filter fun atom => output.degreeIn Finset.univ atom = 3) rootAtom := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  have path := Section14RootSegment.incidence_linePathWellFormed Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic Root (Boundary).wellFormed.parentAcyclic
  obtain ⟨rootPort, atRoot, _rootSide, rootEdge⟩ :=
    (M.data.incidence.edgeAtAtomOnSide_iff _ _ _).mp
      (M.section14RootAtom_spec uniqueRoot connected hasAtom).1
  have edgeAtRoot : (Boundary).data.incidence.portEdge rootPort = Root.1.1 :=
    rootEdge.trans (M.section14RootBoundary_root_top uniqueRoot connected hasAtom).symm
  have rootDegree := Section14RootSegment.incidence_degree_three_of_port_on_original_root_segment
    Root (Boundary).wellFormed.linePathWellFormed
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) (Boundary).wellFormed.parentAcyclic
    (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts rootPort
    (edgeAtRoot.symm ▸ (Boundary).data.incidence.sameMaximalOvSegment_refl Root.1.1)
  change output.degree (M.data.incidence.portAtom rootPort) = 3 at rootDegree
  rw [atRoot, ← output.degreeIn_univ_eq_degree path acyclic] at rootDegree
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootDegree⟩, ?_⟩
  intro atom member above
  have degree := (Finset.mem_filter.mp member).2
  change output.degreeIn Finset.univ atom = 3 at degree
  have count := output.degreeIn_add_card_fixedPortsIn
    (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts Finset.univ atom
  have card : (output.fixedPortsIn Finset.univ atom).card = 1 := by omega
  obtain ⟨port, fixedMember⟩ := Finset.card_pos.mp (by omega : 0 < (output.fixedPortsIn Finset.univ atom).card)
  obtain ⟨owner, fixed⟩ := (output.mem_fixedPortsIn _ _ _).mp fixedMember
  rw [output.portForm_univ] at fixed
  have same := (Section14RootSegment.incidence_fixed_port_on_original_root_segment Root
    (Boundary).wellFormed.linePathWellFormed (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom)
    port fixed).2
  have line : M.data.incidence.lineOfEdge (M.data.incidence.portEdge port) = M.section14RootLine uniqueRoot :=
    ((Boundary).data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm.trans
      ((Boundary).wellFormed.lineEndWellFormed.lineOfEdge_topEndOf (M.section14RootLine uniqueRoot))
  have descendant := (M.section14RootAtom_spec uniqueRoot connected hasAtom).2 atom ⟨port, owner, line⟩
  have originalAbove : M.data.incidence.Precedes rootAtom atom :=
    Relation.TransGen.mono (fun parent child step =>
      (M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom parent child).mp
        (Section14RootSegment.raw_parent_original Root parent child step)) _ _ above
  rcases (M.data.incidence.isDescendant_iff_eq_or_precedes atom rootAtom).mp descendant with equal | below
  · rw [equal] at originalAbove
    exact M.wellFormed.parentAcyclic.precedes_irrefl _ originalAbove
  · exact M.wellFormed.parentAcyclic.precedes_asymm originalAbove below

/-- The actual physical input admits a legal initial DOWN choice followed
by a singleton root cut. The initial pair alternative is disproved using
its already established new-fixed-port requirement. -/
theorem section14RegularizedData_physical_root_first_steps
    (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ chosen after : RawIncidence.DownState output,
      output.DownStep output.initialDownState ∅ chosen ∧
      chosen.remaining = Finset.univ ∧
      output.DownStep chosen {rootAtom} after ∧ after.remaining = Finset.univ.erase rootAtom ∧
      output.degreeIn chosen.remaining rootAtom = 3 := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  have path := Section14RootSegment.incidence_linePathWellFormed Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic Root (Boundary).wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have top : output.AtomsHaveTwoTopPorts := (Boundary).wellFormed.atomsHaveTwoTopPorts
  have bottom : output.AtomsHaveTwoBottomPorts := (Boundary).wellFormed.atomsHaveTwoBottomPorts
  have noTwo := M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks
    (reduction.noTwoOvSegments_of_regularContact presentations contacts)
  have highest := M.section14RegularizedData_root_highest_three uniqueRoot connected hasAtom noLinks
  have degree : output.degreeIn Finset.univ rootAtom = 3 := (Finset.mem_filter.mp highest.1).2
  let chosen : RawIncidence.DownState output := ⟨Finset.univ, output.ancestorsIn Finset.univ rootAtom, {rootAtom}⟩
  have choice : output.DownStep output.initialDownState ∅ chosen := by
    refine RawIncidence.DownStep.chooseDegThree (M := output)
      (st := output.initialDownState) (n := rootAtom) rfl ?_ highest
    intro atom _
    change output.degreeIn Finset.univ atom ≠ 2
    have bounds := (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).2 atom
    rw [← output.degreeIn_univ_eq_degree path acyclic] at bounds
    rcases bounds with bounds | bounds <;> omega
  have invariant : output.DownInvariant output.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := output.monoDownProperty_initialDownState
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1
  have chosenInv := choice.downInvariant invariant
  have chosenMono := output.monoDownProperty_step path acyclic regular top bottom choice invariant mono
  have lowest : output.IsLowestIn chosen.focus rootAtom := by
    refine ⟨output.mem_ancestorsIn_self (Finset.mem_univ _), ?_⟩
    intro atom member below
    rcases (output.mem_ancestorsIn _ _ _).mp member with ⟨_, equal | above⟩
    · subst atom; exact acyclic.precedes_irrefl _ below
    · exact acyclic.precedes_asymm above below
  have noPair : ¬ (output.degreeIn chosen.remaining rootAtom = 3 ∧
      output.HasDegThreeOvNeighbour chosen.remaining rootAtom) := by
    rintro ⟨rootThree, partner, alive, different, partnerThree, adjacent⟩
    have step := RawIncidence.DownStep.cutPair lowest rootThree alive different partnerThree adjacent
    have shape := output.d122a_downStep_pieceShape path acyclic regular top bottom noTwo
      step chosenInv chosenMono (Finset.insert_nonempty _ _)
    have pair : output.PieceIsThirtyThreeA chosen.remaining {rootAtom, partner} := by
      rcases shape with two | three | four | pair
      · have one := output.card_eq_one_of_pieceIsTwo two
        rw [Finset.card_pair different.symm] at one; omega
      · have one := output.card_eq_one_of_pieceIsThree three
        rw [Finset.card_pair different.symm] at one; omega
      · have one := output.card_eq_one_of_pieceIsFour four
        rw [Finset.card_pair different.symm] at one; omega
      · exact pair
    obtain ⟨atom, _, port, newPort⟩ :=
      M.section14RegularizedData_physical_pair_has_new_fixed_port uniqueRoot connected hasAtom noLinks
        reduction presentations contacts pair
    obtain ⟨_, notFixed, fixed⟩ := (output.mem_newlyFixedPortsAt _ _ _ _).mp newPort
    exact notFixed fixed
  exact ⟨chosen, _, choice, rfl, RawIncidence.DownStep.cutSingle lowest noPair, rfl, degree⟩

end
end Boltzmann.Molecule.LabeledMolecule
