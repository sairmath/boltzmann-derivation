module

public import Boltzmann.Molecule.Definition818ActualCreatedFixedOrigin
public import Boltzmann.Molecule.Definition83GeneralCutInheritedEnds

/-!
# The omitted endpoint behind a reached new free end


Proposition 9.9, printed page 95, first excludes inherited original ends
and internal simple-pair free members. On the EXISTING general-cut edge
carrier, the remaining free edge is either the selected top boundary or
the downward edge of the last selected atom. The corresponding original
top or bottom endpoint is proved unselected. Its actual FixedCopy and
literal original port are constructed, including their opposite sides.

The phase readers below retain their exact original bond labels. No
diagonal, source law, all-C condition, fullness, or contraction is assumed.
In the singleton-lowest case the reached top boundary is exactly the
existing incoming-bond anchor, so equality with the endpoint fixed copy
is unconditional. It is NOT identified with an external bottom edge.
For other source assignments the two displayed original bond velocities
need not coincide: the original O-serial equations are the remaining
local input to that equality. The subsequent C step uses (9.109) as a
two-velocity isometry, not an equality across a C atom. No exploration
termination, global energy accounting, Y-volume or physical cut law is
claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutReachedFreeEndpoint

open Classical
open Definition812OrderedCut
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath GeneralCutInheritedEnds
open GeneralCutAnchors GeneralCutFixedData GeneralCutPhaseReader
open OriginalPortBridge OriginalCutIncidence
open MoleculeData.GeneralCutData

noncomputable section

private theorem ordered_free_endpoint_cases {q : ℕ}
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (output : Output A nonempty)
    (free : EdgeFormData.edgeForm A nonempty (Sum.inl output) = .nonemptyEnd .free)
    (notInternal : ∀ internal : InternalUnselected A,
      output ≠ Sum.inr (Sum.inr internal)) :
    (∃ boundary : TopBoundary A nonempty,
      output = Sum.inr (Sum.inl boundary) ∧ (0 : Fin (q + 1)) ∉ A) ∨
    (∃ down : SelectedDown A, output = Sum.inl down ∧
      (∀ atom ∈ A, atom.val ≤ down.val.val) ∧ Fin.last q ∉ A) := by
  classical
  rcases output with down | boundary | internal
  · have noLater : ¬ (Arity.selectedBelow A down.val).Nonempty :=
      (Arity.selectedDownForm_free_iff A down).mp free
    have maximal (atom : Fin (q + 1)) (member : atom ∈ A) :
        atom.val ≤ down.val.val := by
      by_contra notLe
      exact noLater ⟨atom, Finset.mem_filter.mpr ⟨member, by omega⟩⟩
    have bottomOmitted : Fin.last q ∉ A := by
      intro member
      have bound := maximal (Fin.last q) member
      have below := down.property.2
      simp only [Fin.val_last] at bound
      omega
    exact Or.inr ⟨down, rfl, maximal, bottomOmitted⟩
  · have topOmitted : (0 : Fin (q + 1)) ∉ A := by
      intro member
      have bound := anchor_le A nonempty member
      have positive := boundary.property
      simp only [Fin.val_zero] at bound
      omega
    exact Or.inl ⟨boundary, rfl, topOmitted⟩
  · exact False.elim (notInternal internal rfl)

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)

private theorem endpoint_copy_original_port
    (edgeClass : AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass) :
    let segment := canonicalOriginalSegment hp edgeClass.val
    let A := affectedSelectedIndices hp ha selection edgeClass
    let nonempty := affectedSelectedIndices_nonempty hp ha selection edgeClass
    let port := (orderedOriginalBondPortEquiv hp segment
      (Incidence.fixedCopyPort A nonempty copy)).val
    (Whole).portEdge port = generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inr copy⟩) ∧
      (M).portAtom port = (atomBondCountIndexEquiv hp ha segment
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) copy.val).val ∧
      (M).portAtom port ∉ selection ∧
      (M).portSide port = if copy.val.val < (bondEdgesHighToLow segment).length
        then .bottom else .top := by
  classical
  let segment := canonicalOriginalSegment hp edgeClass.val
  let A := affectedSelectedIndices hp ha selection edgeClass
  let nonempty := affectedSelectedIndices_nonempty hp ha selection edgeClass
  let ordered := Incidence.fixedCopyPort A nonempty copy
  let original := orderedOriginalBondPortEquiv hp segment ordered
  have incident : (Whole).portEdge original.val = generalCutEdgeNaming hp ha selection
      (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    change (generalCutRaw hp ha selection).portEdge original.val = _
    rw [generalCutRaw_portEdge_affected hp ha selection ⟨edgeClass, original⟩]
    apply congrArg (generalCutEdgeNaming hp ha selection)
    apply congrArg Sum.inr
    apply congrArg (fun edge => Sigma.mk edgeClass edge)
    change originalBondCutPortEdge hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass)
      selection (affectedClass_selected_nonempty hp selection edgeClass)
      (orderedOriginalBondPortEquiv hp segment ordered) = Sum.inr copy
    rw [originalBondCutPortEdge_apply_ordered]
    exact Incidence.portEdge_fixedCopyPort A nonempty copy
  have orderedAtom : ordered.val.1 = copy.val :=
    (EdgeFormData.fixedCopy_orientation A nonempty copy).2.2.1
  have atomRead : (M).portAtom original.val =
      (atomBondCountIndexEquiv hp ha segment
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) copy.val).val := by
    rw [orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass), orderedAtom]
  have omitted : (M).portAtom original.val ∉ selection := by
    rw [atomRead]
    intro member
    exact copy.property ((mem_originalSelectedIndices hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass)
      selection copy.val).mpr member)
  have sideRead : (M).portSide original.val =
      if copy.val.val < (bondEdgesHighToLow segment).length then .bottom else .top := by
    rw [orderedOriginalBondPortEquiv_side]
    exact (EdgeFormData.fixedCopy_orientation A nonempty copy).2.2.2
  exact ⟨incident, atomRead, omitted, sideRead⟩

/-- A reached actual free edge which is neither inherited nor an internal
simple-pair member has a constructed omitted endpoint copy. Both original
velocity labels are explicit; their equality is not postulated. -/
theorem reached_free_endpoint_cases
    (edge : (Whole).Edge) (free : (Whole).edgeForm edge = .nonemptyEnd .free)
    (nonoriginal : ∀ original : ↥(M).endEdges,
      edge ≠ generalCutRetainedEnd hp ha selection original)
    (notInternal : ∀ (edgeClass : AffectedOriginalClass hp selection)
      (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)),
      edge ≠ generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩)) :
    ∃ edgeClass : AffectedOriginalClass hp selection,
      let A := affectedSelectedIndices hp ha selection edgeClass
      let nonempty := affectedSelectedIndices_nonempty hp ha selection edgeClass
      let segment := canonicalOriginalSegment hp edgeClass.val
      ∃ (output : Output A nonempty) (copy : AffectedFixedCopy hp ha selection edgeClass)
        (port : (M).Port),
        edge = generalCutEdgeNaming hp ha selection
          (Sum.inr ⟨edgeClass, Sum.inl output⟩) ∧
        (Whole).portEdge port = generalCutEdgeNaming hp ha selection
          (Sum.inr ⟨edgeClass, Sum.inr copy⟩) ∧
        (M).portAtom port = (atomBondCountIndexEquiv hp ha segment
          (canonicalOriginalSegment_isMaximal hp edgeClass.val)
          (affectedClass_atoms_nonempty hp selection edgeClass) copy.val).val ∧
        (M).portAtom port ∉ selection ∧
        ((∃ boundary : TopBoundary A nonempty,
          output = Sum.inr (Sum.inl boundary) ∧ copy.val = 0 ∧ (M).portSide port = .bottom) ∨
         (∃ down : SelectedDown A, output = Sum.inl down ∧
          (∀ atom ∈ A, atom.val ≤ down.val.val) ∧
          copy.val = Fin.last (bondEdgesHighToLow segment).length ∧ (M).portSide port = .top)) ∧
        ∀ (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d M),
          (generalCutPhaseReader hp ha selection d source edge).2 =
            (source (((originalBondOutputEquiv hp ha segment
              (canonicalOriginalSegment_isMaximal hp edgeClass.val)
              (affectedClass_atoms_nonempty hp selection edgeClass)
              selection (affectedClass_selected_nonempty hp selection edgeClass)).symm
                output).val.val)).2 ∧
          (generalCutPhaseReader hp ha selection d source ((Whole).portEdge port)).2 =
            (source (affectedAnchorBond hp ha selection edgeClass).val.val).2 := by
  classical
  obtain ⟨named, rfl⟩ := (generalCutEdgeNaming hp ha selection).surjective edge
  rcases named with original | ⟨edgeClass, output | copy⟩
  · have originalFree : (M).edgeForm original.val = .nonemptyEnd .free := by
      change (generalCutRaw hp ha selection).edgeForm
        (generalCutEdgeNaming hp ha selection (Sum.inl original)) = _ at free
      rwa [generalCutRaw_untouched_edgeForm] at free
    have member : original.val ∈ (M).endEdges :=
      ((M).mem_endEdges original.val).mpr (Or.inl originalFree)
    apply False.elim
    apply nonoriginal ⟨original.val, member⟩
    unfold generalCutRetainedEnd
    apply congrArg (generalCutEdgeNaming hp ha selection)
    apply congrArg Sum.inl
    exact Subtype.ext rfl
  · have localFree : EdgeFormData.edgeForm
        (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass)
        (Sum.inl output) = .nonemptyEnd .free := by
      change (generalCutRaw hp ha selection).edgeForm
        (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inl output⟩)) = _ at free
      rw [generalCutRaw_edgeForm_named] at free
      exact free
    have excluded (internal : InternalUnselected
        (affectedSelectedIndices hp ha selection edgeClass)) :
        output ≠ Sum.inr (Sum.inr internal) := by
      intro equal
      apply notInternal edgeClass internal
      exact congrArg (fun value => generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl value⟩)) equal
    rcases ordered_free_endpoint_cases
      (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass)
      output localFree excluded with ⟨boundary, equal, omitted⟩ |
        ⟨down, equal, maximal, omitted⟩
    · let copy : AffectedFixedCopy hp ha selection edgeClass := ⟨0, omitted⟩
      let port := (orderedOriginalBondPortEquiv hp
        (canonicalOriginalSegment hp edgeClass.val)
        (Incidence.fixedCopyPort
          (affectedSelectedIndices hp ha selection edgeClass)
          (affectedSelectedIndices_nonempty hp ha selection edgeClass) copy)).val
      have facts := endpoint_copy_original_port data wellFormed selection edgeClass copy
      have side : (M).portSide port = .bottom := by
        have below : copy.val.val <
            (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length :=
          affectedOriginalBondCount_positive hp ha selection edgeClass
        exact facts.2.2.2.trans (ite_eq_left below)
      refine ⟨edgeClass, output, copy, port, rfl, facts.1, facts.2.1,
        facts.2.2.1, Or.inl ⟨boundary, equal, rfl, side⟩, ?_⟩
      intro d source
      constructor
      · exact congrArg Prod.snd
          (generalCutPhaseReader_named_nonfixed hp ha selection d source edgeClass output)
      · rw [facts.1]
        exact congrArg Prod.snd
          (generalCutPhaseReader_named_new_fixed hp ha selection d source edgeClass copy)
    · let copy : AffectedFixedCopy hp ha selection edgeClass :=
        ⟨Fin.last (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length, omitted⟩
      let port := (orderedOriginalBondPortEquiv hp
        (canonicalOriginalSegment hp edgeClass.val)
        (Incidence.fixedCopyPort
          (affectedSelectedIndices hp ha selection edgeClass)
          (affectedSelectedIndices_nonempty hp ha selection edgeClass) copy)).val
      have facts := endpoint_copy_original_port data wellFormed selection edgeClass copy
      have side : (M).portSide port = .top := by
        have notBelow : ¬ copy.val.val <
            (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length :=
          Nat.lt_irrefl _
        exact facts.2.2.2.trans (ite_eq_right notBelow)
      refine ⟨edgeClass, output, copy, port, rfl, facts.1, facts.2.1,
        facts.2.2.1, Or.inr ⟨down, equal, maximal, rfl, side⟩, ?_⟩
      intro d source
      constructor
      · exact congrArg Prod.snd
          (generalCutPhaseReader_named_nonfixed hp ha selection d source edgeClass output)
      · rw [facts.1]
        exact congrArg Prod.snd
          (generalCutPhaseReader_named_new_fixed hp ha selection d source edgeClass copy)
  · change (generalCutRaw hp ha selection).edgeForm
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) = _ at free
    rw [generalCutRaw_edgeForm_named] at free
    change EdgeForm.nonemptyEnd .fixed = .nonemptyEnd .free at free
    cases free

/-- When the selected minimum is the lowest original atom, the selected
carrier is exactly that singleton. The existing top-boundary reader and
each endpoint-copy reader both equal the actual incoming original bond.
No assertion about an external bottom edge at that atom is made. -/
theorem singleton_lowest_endpoint_copy_reads_incoming_anchor
    (edgeClass : AffectedOriginalClass hp selection)
    (noDown : ¬ (affectedHighestSelected hp ha selection edgeClass).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length)
    (boundary : TopBoundary
      (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass)) :
    affectedSelectedIndices hp ha selection edgeClass =
      {Fin.last (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length} ∧
    ∀ (copy : AffectedFixedCopy hp ha selection edgeClass) (d : ℕ)
      (source : Definition73AllEdgePhaseConfiguration d M),
      generalCutPhaseReader hp ha selection d source
          (generalCutEdgeNaming hp ha selection
            (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inl boundary))⟩)) =
        source (affectedAnchorBond hp ha selection edgeClass).val.val ∧
      generalCutPhaseReader hp ha selection d source
          (generalCutEdgeNaming hp ha selection
            (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inl boundary))⟩)) =
        generalCutPhaseReader hp ha selection d source
          (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) := by
  have outputEq : Sum.inr (Sum.inl boundary) =
      affectedAnchorOutput hp ha selection edgeClass := by
    rcases boundary with ⟨value, positive⟩
    cases value
    simp only [affectedAnchorOutput, dite_eq_right noDown]
  refine ⟨affectedSelectedIndices_singleton_of_no_down hp ha selection edgeClass noDown, ?_⟩
  intro copy d source
  have freeRead : generalCutPhaseReader hp ha selection d source
      (generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inl boundary))⟩)) =
      source (affectedAnchorBond hp ha selection edgeClass).val.val := by
    rw [generalCutPhaseReader_named_nonfixed, outputEq,
      ← originalBondOutputEquiv_affectedAnchorBond, Equiv.symm_apply_apply]
  exact ⟨freeRead, freeRead.trans
    (generalCutPhaseReader_named_new_fixed hp ha selection d source edgeClass copy).symm⟩

end

end Boltzmann.Molecule.GeneralCutReachedFreeEndpoint
