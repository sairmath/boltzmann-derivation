module

public import Boltzmann.Molecule.ActualExplorationFrontier

/-!
# An internal omitted simple pair routes to its own fixed copy


The route retains the actual affected class and the SAME strictly internal
omitted atom index. Its free member is at the original top port and its
fixed member at the original bottom port of that atom. Distinct internal
members have distinct fixed targets, and those targets cannot be endpoint
copies in ActualExplorationFrontier.EndpointRoute.

The phase reader does not identify arbitrary source velocities: the free
member reads its nearest-selected original bond label, whereas its fixed
copy reads the chosen original bond anchor. Equality is proved here from
the literal ORIGINAL O-serial velocity-copy equations along the segment.
No position diagonal, target readback, all-C hypothesis, fullness or
source-measure identity is assumed. Applying this to the printed selected
exploration still requires those original local equations on the traversed
O stretches. Singleton-lowest-C endpoint anchors are not internal copies
and are not identified with external bottom inputs.

All edge carriers remain the actual complete general-cut carriers. This
one-cut result does not remove empty components, assume anchor injectivity,
or claim the tree-wide consume-once C-pair contraction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualInternalCopyRoute

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutAnchors GeneralCutFixedData GeneralCutPhaseReader
open OriginalPortBridge OriginalCutIncidence
open MoleculeData.GeneralCutData ActualExplorationFrontier

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)

/-- The literal free member of a class-tagged internal omitted simple pair. -/
def internalFreeEdge
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    (Whole).Edge :=
  generalCutEdgeNaming hp ha selection
    (Sum.inr ⟨entry.1, Sum.inl (Sum.inr (Sum.inr entry.2))⟩)

/-- The target is that SAME omitted atom's fixed-copy identity, not the
shared anchor identity used to evaluate its phase. -/
def internalFixedCopy
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    Definition73FixedEdge Whole := by
  let copy : AffectedFixedCopy hp ha selection entry.1 :=
    ⟨entry.2.val, entry.2.property.2.2⟩
  exact ⟨generalCutEdgeNaming hp ha selection (Sum.inr ⟨entry.1, Sum.inr copy⟩),
    ((Whole).mem_fixedEndEdges _).mpr
      (generalCutRaw_edgeForm_named hp ha selection (Sum.inr ⟨entry.1, Sum.inr copy⟩))⟩

private theorem ordered_port_readback
    (edgeClass : AffectedOriginalClass hp selection)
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
    (affectedClass_atoms_nonempty hp selection edgeClass)
    selection (affectedClass_selected_nonempty hp selection edgeClass) port

/-- Exact original collision-side and atom readback. The internal free
edge is top, its own fixed copy bottom, at the SAME omitted original atom. -/
theorem internal_pair_original_ports
    (edgeClass : AffectedOriginalClass hp selection)
    (internal : InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    let segment := canonicalOriginalSegment hp edgeClass.val
    let top := (orderedOriginalBondPortEquiv hp segment
      (Incidence.topPort internal.val internal.property.1)).val
    let bottom := (orderedOriginalBondPortEquiv hp segment
      (Incidence.bottomPort internal.val internal.property.2.1)).val
    (Whole).edgeForm (internalFreeEdge data wellFormed selection ⟨edgeClass, internal⟩) =
        .nonemptyEnd .free ∧
      (Whole).portEdge top = internalFreeEdge data wellFormed selection ⟨edgeClass, internal⟩ ∧
      (Whole).portEdge bottom =
        (internalFixedCopy data wellFormed selection ⟨edgeClass, internal⟩).val ∧
      (M).portSide top = .top ∧ (M).portSide bottom = .bottom ∧
      (M).portAtom top = (M).portAtom bottom ∧ (M).portAtom top ∉ selection := by
  dsimp only
  refine ⟨generalCutRaw_edgeForm_named hp ha selection _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ordered_port_readback, Incidence.portEdge_unselected_internal_top
      (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass)
      internal.val internal.property.2.2 internal.property.1 internal.property.2.1]
    rfl
  · rw [ordered_port_readback, Incidence.portEdge_unselected_bottom
      (affectedSelectedIndices hp ha selection edgeClass)
      (affectedSelectedIndices_nonempty hp ha selection edgeClass)
      internal.val internal.property.2.2 internal.property.2.1]
    rfl
  · exact orderedOriginalBondPortEquiv_side hp _ _
  · exact orderedOriginalBondPortEquiv_side hp _ _
  · exact (orderedOriginalBondPortEquiv_atom hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) _).trans
        (orderedOriginalBondPortEquiv_atom hp ha _
          (canonicalOriginalSegment_isMaximal hp edgeClass.val)
          (affectedClass_atoms_nonempty hp selection edgeClass)
          (Incidence.bottomPort internal.val internal.property.2.1)).symm
  · rw [orderedOriginalBondPortEquiv_atom hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass)]
    intro member
    exact internal.property.2.2 ((mem_originalSelectedIndices hp ha _
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass)
      selection internal.val).mpr member)

/-- The constructed own-copy route is injective across all actual
affected classes and every internal omitted atom in each class. -/
theorem internalFixedCopy_injective :
    Function.Injective (internalFixedCopy data wellFormed selection) := by
  intro first second equal
  rcases first with ⟨class₁, internal₁⟩
  rcases second with ⟨class₂, internal₂⟩
  have named := congrArg Subtype.val equal
  have tagged := Sum.inr.inj ((generalCutEdgeNaming hp ha selection).injective named)
  have sameClass : class₁ = class₂ := congrArg Sigma.fst tagged
  subst class₂
  have localEqual := eq_of_heq (Sigma.mk.inj tagged).2
  have copyEqual := Sum.inr.inj localEqual
  have indexEqual : internal₁.val = internal₂.val :=
    congrArg (fun copy : AffectedFixedCopy hp ha selection class₁ => copy.val) copyEqual
  have internalEqual : internal₁ = internal₂ := Subtype.ext indexEqual
  subst internal₂
  rfl

/-- Internal-copy targets and eligible endpoint-copy targets are disjoint
by their actual indices, even when their source anchor phases coincide. -/
theorem internalFixedCopy_not_endpoint_route
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass))
    (reached : (Whole).Edge) :
    ¬ EndpointRoute data wellFormed selection reached
      (internalFixedCopy data wellFormed selection entry).val := by
  intro route
  rcases entry with ⟨edgeClass, internal⟩
  obtain ⟨otherClass, _output, copy, _reachedRead, copyRead, endpoint⟩ := route
  have tagged := Sum.inr.inj ((generalCutEdgeNaming hp ha selection).injective copyRead)
  have sameClass : edgeClass = otherClass := congrArg Sigma.fst tagged
  subst otherClass
  have localEqual := eq_of_heq (Sigma.mk.inj tagged).2
  have copyEqual := Sum.inr.inj localEqual
  have indexEqual : internal.val = copy.val := congrArg Subtype.val copyEqual
  rcases endpoint with ⟨_boundary, _outputRead, atTop⟩ |
    ⟨_down, _outputRead, _maximal, atBottom⟩
  · have impossible := congrArg Fin.val (indexEqual.trans atTop)
    have positive := internal.property.1
    simp only [Fin.val_zero] at impossible
    omega
  · have impossible := congrArg Fin.val (indexEqual.trans atBottom)
    have bounded := internal.property.2.1
    simp only [Fin.val_last] at impossible
    omega

private theorem original_bond_velocity_eq {d : ℕ}
    (source : Definition73AllEdgePhaseConfiguration d (M))
    (oCopy : ∀ lower upper : (M).Edge, (M).OSerialNext lower upper →
      (source lower).2 = (source upper).2)
    (segment : (M).OvSegment) (first second : OriginalBond segment) :
    (source first.val.val).2 = (source second.val.val).2 := by
  have firstSame := segment.sameMaximalOvSegment_firstEdge_of_mem
    ((mem_bondsInSegment segment first.val).mp first.property)
  have secondSame := segment.sameMaximalOvSegment_firstEdge_of_mem
    ((mem_bondsInSegment segment second.val).mp second.property)
  have same := (M).sameMaximalOvSegment_trans
    ((M).sameMaximalOvSegment_symm firstSame) secondSame
  generalize firstLabel : first.val.val = firstEdge at same ⊢
  generalize secondLabel : second.val.val = secondEdge at same ⊢
  clear firstLabel secondLabel
  induction same with
  | refl => rfl
  | tail _ step ih =>
      apply ih.trans
      rcases step with forward | backward
      · exact oCopy _ _ forward
      · exact (oCopy _ _ backward).symm

/-- Exact source velocity transport under the ORIGINAL O-serial copy
equations. Both reader labels are original bonds of the SAME segment;
their equality is derived rather than assumed on the target cut. -/
theorem internal_velocity_eq_of_original_oSerial_copy {d : ℕ}
    (source : Definition73AllEdgePhaseConfiguration d (M))
    (oCopy : ∀ lower upper : (M).Edge, (M).OSerialNext lower upper →
      (source lower).2 = (source upper).2)
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass)) :
    (generalCutPhaseReader hp ha selection d source
      (internalFreeEdge data wellFormed selection entry)).2 =
    (generalCutPhaseReader hp ha selection d source
      (internalFixedCopy data wellFormed selection entry).val).2 := by
  rcases entry with ⟨edgeClass, internal⟩
  change (generalCutPhaseReader hp ha selection d source
      (generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩))).2 =
    (generalCutPhaseReader hp ha selection d source
      (generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inr
          (⟨internal.val, internal.property.2.2⟩ : AffectedFixedCopy hp ha selection edgeClass)⟩))).2
  rw [generalCutPhaseReader_named_nonfixed, generalCutPhaseReader_named_new_fixed]
  exact original_bond_velocity_eq data source oCopy _ _ _

end

end Boltzmann.Molecule.ActualInternalCopyRoute
