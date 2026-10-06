module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSiteReverse

/-!
# Fixed copies at unselected collision endpoints of an affected segment

Locked arXiv:2408.07818v3, Definitions 8.3 and 8.12 (printed pp. 68–72).

In the ordered cut model of one affected maximal ov-segment (atoms high to
low, bond `i` joining atoms `i` and `i + 1`), assume every unselected atom of
the molecule is a collision atom. Then:

* `twoSite_unselected_endpoint`: no unselected atom is internal to the
  segment (its top port would carry a nonfixed internal output, whereas
  `twoSite_affected_fixed` makes it a fixed copy);
* `twoSite_bond_not_both_unselected`: no original bond of the class has two
  unselected endpoints;
* `twoSite_top_structure`: if an affected TOP port is at an unselected atom,
  the bottom port of its original bond is at a selected atom, carries a FREE
  bottom end of the whole cut, and that end is the whole-cut star copy of the
  bond (the nearest-selected output of Definition 8.12(3));
* `twoSite_bottom_structure`: if an affected BOTTOM port is at an unselected
  atom, the top port of its original bond is at the highest selected atom and
  carries the whole-cut star copy of the bond (the top free boundary).

Nonclaims: no statement for unselected oscillator atoms; no measure, law or
estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutStarData RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.OriginalPortBridge RawIncidence.OvSegment.OriginalCutIncidence
open Definition812OrderedCut Definition812OrderedCut.PortIndex

noncomputable section

/-! ## The ordered nearest-selected output of one bond -/

/-- A bond whose upper atom is selected is assigned the selected downward
output of that atom. -/
theorem twoSite_toOutput_selected_upper {q : ℕ} (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (bond : Fin q) (selected : bond.castSucc ∈ A) :
    toOutput A nonempty bond = Sum.inl ⟨bond.castSucc, selected, bond.isLt⟩ := by
  have notHigher : ¬ bond.val < (anchor A nonempty).val := by
    have minimum := anchor_le A nonempty selected
    simp only [Fin.val_castSucc] at minimum
    omega
  rw [toOutput, dite_eq_right notHigher, dite_eq_left selected]

/-- The bond just above the highest selected atom is assigned the top free
boundary. -/
theorem twoSite_toOutput_above_anchor {q : ℕ} (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (bond : Fin q)
    (reaches : bond.val + 1 = (anchor A nonempty).val) :
    toOutput A nonempty bond = Sum.inr (Sum.inl ⟨(), by omega⟩) := by
  have higher : bond.val < (anchor A nonempty).val := by omega
  rw [toOutput, dite_eq_left higher, dite_eq_left reaches]

section Ordered

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)

/-- The actual whole-cut edge at an ordered bond port of an affected class. -/
theorem twoSite_ordered_port_read (edgeClass : AffectedOriginalClass hp selection)
    (port : Incidence.OrderedPort
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length) :
    (Whole).portEdge
        (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val) port).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Incidence.portEdge
          (affectedSelectedIndices hp ha selection edgeClass)
          (affectedSelectedIndices_nonempty hp ha selection edgeClass) port⟩) := by
  let original := orderedOriginalBondPortEquiv hp
    (canonicalOriginalSegment hp edgeClass.val) port
  change (generalCutRaw hp ha selection).portEdge original.val = _
  rw [generalCutRaw_portEdge_affected hp ha selection ⟨edgeClass, original⟩]
  apply congrArg (generalCutEdgeNaming hp ha selection)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk edgeClass edge)
  exact originalBondCutPortEdge_apply_ordered hp ha _
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp selection edgeClass) selection
    (affectedClass_selected_nonempty hp selection edgeClass) port

/-- **No unselected collision atom is internal to an affected segment.** -/
theorem twoSite_unselected_endpoint
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (edgeClass : AffectedOriginalClass hp selection)
    (index : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1))
    (unselected : index ∉ affectedSelectedIndices hp ha selection edgeClass)
    (positive : 0 < index.val)
    (internal : index.val < (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length) :
    False := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let ordered : Incidence.OrderedPort (bondEdgesHighToLow segment).length :=
    Incidence.topPort index positive
  let original := orderedOriginalBondPortEquiv hp segment ordered
  have atomEq : data.incidence.portAtom original.val =
      (atomBondCountIndexEquiv hp ha segment (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) index).val :=
    orderedOriginalBondPortEquiv_atom hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) ordered
  have originalUnselected : data.incidence.portAtom original.val ∉ selection := by
    rw [atomEq]
    intro chosen
    exact unselected ((mem_originalSelectedIndices hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) selection index).mpr chosen)
  have affected := originalPortAffected_of_block hp selection ⟨edgeClass, original⟩
  have fixed := twoSite_affected_fixed data wf selection allC original.val originalUnselected
    affected
  rw [twoSite_ordered_port_read data wf selection edgeClass ordered,
    Incidence.portEdge_unselected_internal_top _ _ index unselected positive internal] at fixed
  change (generalCutRaw hp ha selection).edgeForm (generalCutEdgeNaming hp ha selection _) = _
    at fixed
  rw [generalCutRaw_edgeForm_named] at fixed
  exact orderedOutput_not_fixed (affectedSelectedIndices hp ha selection edgeClass)
    (affectedSelectedIndices_nonempty hp ha selection edgeClass)
    (Sum.inr (Sum.inr ⟨index, positive, internal, unselected⟩)) fixed

/-- **No original bond of an affected class has two unselected endpoints.** -/
theorem twoSite_bond_not_both_unselected
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length)
    (upper : bond.castSucc ∉ affectedSelectedIndices hp ha selection edgeClass)
    (lower : bond.succ ∉ affectedSelectedIndices hp ha selection edgeClass) : False := by
  have bound := bond.isLt
  have lowerEnd : bond.val + 1 =
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length := by
    by_contra notEnd
    apply twoSite_unselected_endpoint data wf selection allC edgeClass bond.succ lower
    · simp only [Fin.val_succ]
      omega
    · simp only [Fin.val_succ]
      omega
  have upperEnd : bond.val = 0 := by
    by_contra notEnd
    apply twoSite_unselected_endpoint data wf selection allC edgeClass bond.castSucc upper
    · simp only [Fin.val_castSucc]
      omega
    · simp only [Fin.val_castSucc]
      omega
  obtain ⟨index, member⟩ := affectedSelectedIndices_nonempty hp ha selection edgeClass
  have indexBound := index.isLt
  rcases Nat.lt_or_ge index.val 1 with small | large
  · have equal : index = bond.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rw [equal] at member
    exact upper member
  · have equal : index = bond.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [equal] at member
    exact lower member

/-- Every affected original port is the port, on its own side, of an indexed
original bond of its own class. -/
theorem twoSite_affected_port_index (port : data.incidence.Port)
    (affected : OriginalPortAffected hp selection port) :
    ∃ bond : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp
        (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port)))).length,
      (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp
        (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port)))
        (bondPortIndexEquiv _ (bond, data.incidence.portSide port))).val = port := by
  let segment := canonicalOriginalSegment hp
    (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port))
  let localPort := affectedPortInCanonicalSegment hp selection port affected
  let ordered := (orderedOriginalBondPortEquiv hp segment).symm localPort
  let coordinates := (bondPortIndexEquiv _).symm ordered
  refine ⟨coordinates.1, ?_⟩
  have back : bondPortIndexEquiv _ coordinates = ordered := Equiv.apply_symm_apply _ _
  have sideEq : coordinates.2 = data.incidence.portSide port := by
    have read := bondPortIndexEquiv_side _ coordinates.1 coordinates.2
    change (bondPortIndexEquiv _ coordinates).val.2 = coordinates.2 at read
    rw [back] at read
    rw [← read]
    exact orderedOriginalBondPortEquiv_symm_side hp segment localPort
  have pair : (coordinates.1, data.incidence.portSide port) = coordinates := by
    rw [← sideEq]
  rw [pair, back]
  change (orderedOriginalBondPortEquiv hp segment
    ((orderedOriginalBondPortEquiv hp segment).symm localPort)).val = port
  rw [Equiv.apply_symm_apply]
  rfl

/-- The whole-cut star copy of an original bond of an affected class. -/
theorem twoSite_bond_label (edgeClass : AffectedOriginalClass hp selection)
    (bond : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length)
    (star : Definition73StarEdge data.incidence)
    (named : star.val = (bondIndexEquiv (canonicalOriginalSegment hp edgeClass.val) bond).val.val) :
    ((generalCutStarEdgeEquiv hp ha selection).symm star).val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass,
        Sum.inl (toOutput (affectedSelectedIndices hp ha selection edgeClass)
          (affectedSelectedIndices_nonempty hp ha selection edgeClass) bond)⟩) := by
  have label : star = generalCutStarEdgeEquiv hp ha selection
      (generalCutStarNamedEquiv hp ha selection
        ⟨Sum.inr ⟨edgeClass, (affectedBondNonfixedEquiv hp ha selection edgeClass
          (bondIndexEquiv (canonicalOriginalSegment hp edgeClass.val) bond)).val⟩,
          (affectedBondNonfixedEquiv hp ha selection edgeClass
            (bondIndexEquiv (canonicalOriginalSegment hp edgeClass.val) bond)).property⟩) := by
    apply Subtype.ext
    rw [generalCutStarEdgeEquiv_affected_original hp ha selection edgeClass
      (bondIndexEquiv (canonicalOriginalSegment hp edgeClass.val) bond)]
    exact named
  rw [label, Equiv.symm_apply_apply, generalCutStarNamedEquiv_val]
  apply congrArg (generalCutEdgeNaming hp ha selection)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk edgeClass edge)
  rw [affectedBondNonfixedEquiv_val]
  apply congrArg Sum.inl
  simp only [originalBondOutputEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Core of `twoSite_top_structure`, at the indexed bond of the port. -/
theorem twoSite_top_core
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length)
    (port : data.incidence.Port) (unselected : data.incidence.portAtom port ∉ selection)
    (read : (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
      (bondPortIndexEquiv _ (bond, .top))).val = port) :
    ∃ lower : data.incidence.Port,
      data.incidence.portEdge lower = data.incidence.portEdge port ∧
      data.incidence.portSide lower = .bottom ∧
      data.incidence.portAtom lower ∈ selection ∧
      (Whole).edgeForm ((Whole).portEdge lower) = .nonemptyEnd .free ∧
      ∀ star : Definition73StarEdge data.incidence,
        star.val = data.incidence.portEdge port →
          ((generalCutStarEdgeEquiv hp ha selection).symm star).val = (Whole).portEdge lower := by
  have bound := bond.isLt
  have portEdge : data.incidence.portEdge port =
      (bondIndexEquiv (canonicalOriginalSegment hp edgeClass.val) bond).val.val := by
    have edge := orderedOriginalBondPortEquiv_edge hp (canonicalOriginalSegment hp edgeClass.val)
      bond .top
    rw [read] at edge
    exact edge
  have portAtom : data.incidence.portAtom port =
      (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) bond.succ).val := by
    have atom := orderedOriginalBondPortEquiv_atom hp ha (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) (bondPortIndexEquiv _ (bond, .top))
    rw [read] at atom
    exact atom
  have lowerUnselected : bond.succ ∉ affectedSelectedIndices hp ha selection edgeClass := by
    intro chosen
    apply unselected
    rw [portAtom]
    exact (mem_originalSelectedIndices hp ha _ _ _ selection _).mp chosen
  have upperSelected : bond.castSucc ∈ affectedSelectedIndices hp ha selection edgeClass := by
    by_contra notChosen
    exact twoSite_bond_not_both_unselected data wf selection allC edgeClass bond notChosen
      lowerUnselected
  have lastBond : bond.val + 1 =
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length := by
    by_contra notLast
    apply twoSite_unselected_endpoint data wf selection allC edgeClass bond.succ lowerUnselected
    · simp only [Fin.val_succ]
      omega
    · simp only [Fin.val_succ]
      omega
  have lowerEdge : data.incidence.portEdge (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .bottom))).val =
      data.incidence.portEdge port := by
    rw [portEdge]
    exact orderedOriginalBondPortEquiv_edge hp _ bond .bottom
  have lowerSide : data.incidence.portSide (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .bottom))).val =
      .bottom := by
    rw [orderedOriginalBondPortEquiv_side]
    exact bondPortIndexEquiv_side _ bond .bottom
  have lowerAtom : data.incidence.portAtom (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .bottom))).val =
      (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) bond.castSucc).val :=
    orderedOriginalBondPortEquiv_atom hp ha _ _ _ _
  have lowerSelected : data.incidence.portAtom (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .bottom))).val ∈
      selection := by
    rw [lowerAtom]
    exact (mem_originalSelectedIndices hp ha _ _ _ selection _).mp upperSelected
  have wholeEdge : (Whole).portEdge (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .bottom))).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inl ⟨bond.castSucc, upperSelected, bond.isLt⟩)⟩) := by
    rw [twoSite_ordered_port_read data wf selection edgeClass]
    exact congrArg (fun output => generalCutEdgeNaming hp ha selection
      (Sum.inr ⟨edgeClass, output⟩))
      (Incidence.portEdge_selected_bottom _ _ bond.castSucc upperSelected bond.isLt)
  have noLater : ¬ (Arity.selectedBelow (affectedSelectedIndices hp ha selection edgeClass)
      bond.castSucc).Nonempty := by
    rintro ⟨other, member⟩
    have facts := Finset.mem_filter.mp member
    have otherBound := other.isLt
    have later := facts.2
    simp only [Fin.val_castSucc] at later
    have equal : other = bond.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [equal] at facts
    exact lowerUnselected facts.1
  refine ⟨_, lowerEdge, lowerSide, lowerSelected, ?_, ?_⟩
  · rw [wholeEdge]
    change (generalCutRaw hp ha selection).edgeForm (generalCutEdgeNaming hp ha selection _) = _
    rw [generalCutRaw_edgeForm_named]
    exact (Arity.selectedDownForm_free_iff (affectedSelectedIndices hp ha selection edgeClass)
      ⟨bond.castSucc, upperSelected, bond.isLt⟩).mpr noLater
  · intro star named
    rw [twoSite_bond_label data wf selection edgeClass bond star (named.trans portEdge),
      twoSite_toOutput_selected_upper _ _ bond upperSelected, wholeEdge]

/-- **The fixed copy of an unselected TOP port.** The bottom port of the
original bond is at a selected atom, carries a free bottom end of the whole
cut, and that end is the whole-cut star copy of the bond. -/
theorem twoSite_top_structure
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (port : data.incidence.Port) (unselected : data.incidence.portAtom port ∉ selection)
    (top : data.incidence.portSide port = .top)
    (affected : OriginalPortAffected hp selection port) :
    ∃ lower : data.incidence.Port,
      data.incidence.portEdge lower = data.incidence.portEdge port ∧
      data.incidence.portSide lower = .bottom ∧
      data.incidence.portAtom lower ∈ selection ∧
      (Whole).edgeForm ((Whole).portEdge lower) = .nonemptyEnd .free ∧
      ∀ star : Definition73StarEdge data.incidence,
        star.val = data.incidence.portEdge port →
          ((generalCutStarEdgeEquiv hp ha selection).symm star).val = (Whole).portEdge lower := by
  obtain ⟨bond, read⟩ := twoSite_affected_port_index data wf selection port affected
  rw [top] at read
  exact twoSite_top_core data wf selection allC
    ⟨data.incidence.maximalOvSegmentOf (data.incidence.portEdge port), affected.2⟩ bond port
    unselected read

/-- Core of `twoSite_bottom_structure`, at the indexed bond of the port. -/
theorem twoSite_bottom_core
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : Fin (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length)
    (port : data.incidence.Port) (unselected : data.incidence.portAtom port ∉ selection)
    (read : (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
      (bondPortIndexEquiv _ (bond, .bottom))).val = port) :
    ∃ upper : data.incidence.Port,
      data.incidence.portEdge upper = data.incidence.portEdge port ∧
      data.incidence.portSide upper = .top ∧
      data.incidence.portAtom upper ∈ selection ∧
      ∀ star : Definition73StarEdge data.incidence,
        star.val = data.incidence.portEdge port →
          ((generalCutStarEdgeEquiv hp ha selection).symm star).val = (Whole).portEdge upper := by
  have bound := bond.isLt
  have portEdge : data.incidence.portEdge port =
      (bondIndexEquiv (canonicalOriginalSegment hp edgeClass.val) bond).val.val := by
    have edge := orderedOriginalBondPortEquiv_edge hp (canonicalOriginalSegment hp edgeClass.val)
      bond .bottom
    rw [read] at edge
    exact edge
  have portAtom : data.incidence.portAtom port =
      (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) bond.castSucc).val := by
    have atom := orderedOriginalBondPortEquiv_atom hp ha (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) (bondPortIndexEquiv _ (bond, .bottom))
    rw [read] at atom
    exact atom
  have upperUnselected : bond.castSucc ∉ affectedSelectedIndices hp ha selection edgeClass := by
    intro chosen
    apply unselected
    rw [portAtom]
    exact (mem_originalSelectedIndices hp ha _ _ _ selection _).mp chosen
  have lowerSelected : bond.succ ∈ affectedSelectedIndices hp ha selection edgeClass := by
    by_contra notChosen
    exact twoSite_bond_not_both_unselected data wf selection allC edgeClass bond upperUnselected
      notChosen
  have anchorEq : (anchor (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass)).val = bond.val + 1 := by
    have upperBound := anchor_le (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass) lowerSelected
    simp only [Fin.val_succ] at upperBound
    by_contra notEqual
    have different : (anchor (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass)).val ≠ bond.val := by
      intro equal
      apply upperUnselected
      have same : anchor (affectedSelectedIndices hp ha selection edgeClass)
          (affectedSelectedIndices_nonempty hp ha selection edgeClass) = bond.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc]; omega)
      rw [← same]
      exact anchor_mem _ _
    apply twoSite_unselected_endpoint data wf selection allC edgeClass bond.castSucc
      upperUnselected
    · simp only [Fin.val_castSucc]
      omega
    · simp only [Fin.val_castSucc]
      omega
  have positive : 0 < (anchor (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass)).val := by omega
  have upperEdge : data.incidence.portEdge (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .top))).val =
      data.incidence.portEdge port := by
    rw [portEdge]
    exact orderedOriginalBondPortEquiv_edge hp _ bond .top
  have upperSide : data.incidence.portSide (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .top))).val =
      .top := by
    rw [orderedOriginalBondPortEquiv_side]
    exact bondPortIndexEquiv_side _ bond .top
  have upperAtom : data.incidence.portAtom (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .top))).val =
      (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp selection edgeClass) bond.succ).val :=
    orderedOriginalBondPortEquiv_atom hp ha _ _ _ _
  have upperSelected : data.incidence.portAtom (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .top))).val ∈
      selection := by
    rw [upperAtom]
    exact (mem_originalSelectedIndices hp ha _ _ _ selection _).mp lowerSelected
  have orderedEq : (bondPortIndexEquiv _ (bond, .top) :
      Incidence.OrderedPort (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length) =
      Incidence.topPort (anchor (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass)) positive := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change bond.val + 1 = (anchor (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass)).val
      omega
    · rfl
  have wholeEdge : (Whole).portEdge (orderedOriginalBondPortEquiv hp
      (canonicalOriginalSegment hp edgeClass.val) (bondPortIndexEquiv _ (bond, .top))).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inl ⟨(), positive⟩))⟩) := by
    rw [twoSite_ordered_port_read data wf selection edgeClass, orderedEq]
    exact congrArg (fun output => generalCutEdgeNaming hp ha selection
      (Sum.inr ⟨edgeClass, output⟩)) (Incidence.portEdge_anchor_top _ _ positive)
  refine ⟨_, upperEdge, upperSide, upperSelected, ?_⟩
  intro star named
  rw [twoSite_bond_label data wf selection edgeClass bond star (named.trans portEdge),
    twoSite_toOutput_above_anchor _ _ bond anchorEq.symm, wholeEdge]

/-- **The fixed copy of an unselected BOTTOM port.** The top port of the
original bond is at the highest selected atom and carries the whole-cut star
copy of the bond (the top free boundary). -/
theorem twoSite_bottom_structure
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (port : data.incidence.Port) (unselected : data.incidence.portAtom port ∉ selection)
    (bottom : data.incidence.portSide port = .bottom)
    (affected : OriginalPortAffected hp selection port) :
    ∃ upper : data.incidence.Port,
      data.incidence.portEdge upper = data.incidence.portEdge port ∧
      data.incidence.portSide upper = .top ∧
      data.incidence.portAtom upper ∈ selection ∧
      ∀ star : Definition73StarEdge data.incidence,
        star.val = data.incidence.portEdge port →
          ((generalCutStarEdgeEquiv hp ha selection).symm star).val = (Whole).portEdge upper := by
  obtain ⟨bond, read⟩ := twoSite_affected_port_index data wf selection port affected
  rw [bottom] at read
  exact twoSite_bottom_core data wf selection allC
    ⟨data.incidence.maximalOvSegmentOf (data.incidence.portEdge port), affected.2⟩ bond port
    unselected read

end Ordered

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
