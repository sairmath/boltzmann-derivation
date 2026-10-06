module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition814TerminalFreeFixedEndsAreTop

/-!
# Literal inherited fixed ends in the oriented two-atom cut

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the oriented j=2 finite-carrier prerequisite for (9.26).

This bounded subset proves the COMPLETE free-output fixed-end singleton:
when the original fixed ends are F.bottom0 and one specified G.top slot,
cutting F free leaves precisely its literal inherited bottom0 fixed. The
proof decodes every actual free fixed edge, excludes all new copies by
their proved nonfree allocation, and excludes the G inherited end by its
literal incident G port. The chosen target presentation is the existing
same-port construction, not an independently aligned presentation.

The specified inherited G top is also proved fixed in the actual fixed
output. These inherited-end conclusions do not need a no-empty, all-C or
regularity premise: any empty components remain in the actual carriers
and cannot masquerade as fixed ends. They therefore apply, in particular,
to the explicit no-empty oriented two-atom/single-bond setting of C940.

Still separate is the NEW G bond-copy top's fixed status, and hence the
complete fixed-output fixed-iff-top statement. That step needs the actual
one-bond ordered-port analysis, not an assumed output classification or an
all-C substitution. No source law, native measure identity, general 33A
orientation symmetry, or full (9.26) claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedTwoAtomFixedEnds

open Classical
open RawIncidence.OvSegment
open GeneralCutRaw GeneralCutLinePath GeneralCutFixedData GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open TerminalFreeFixedEndsAreTop

noncomputable section

private theorem target_slot_edge_decode
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    {atom : target.incidence.Atom}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val) :
    (∀ slot : Fin 2,
      (restriction.edgeEquiv.symm
        ((restriction.targetAtomBranchPresentation original).bottomEdgeAtSlot slot)).val =
          source.incidence.portEdge (original.bottomPortAtSlot slot)) ∧
    (∀ slot : Fin 2,
      (restriction.edgeEquiv.symm
        ((restriction.targetAtomBranchPresentation original).topEdgeAtSlot slot)).val =
          source.incidence.portEdge (original.topPortAtSlot slot)) := by
  let presentation := restriction.targetAtomBranchPresentation original
  have inverseEdge (port : target.incidence.Port) :
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).val =
        source.incidence.portEdge (restriction.portEquiv.symm port).val := by
    have mapped := restriction.portEdge_map (restriction.portEquiv.symm port)
    have inverse := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      ComponentRestrictionPort.edge] using inverse
  have direct := restriction.targetAtomBranchPresentation_source_direct original
  constructor
  · intro slot
    fin_cases slot
    · exact (inverseEdge presentation.bottomFirst).trans
        (congrArg source.incidence.portEdge direct.1)
    · exact (inverseEdge presentation.bottomSecond).trans
        (congrArg source.incidence.portEdge direct.2.1)
  · intro slot
    fin_cases slot
    · exact (inverseEdge presentation.topFirst).trans
        (congrArg source.incidence.portEdge direct.2.2.1)
    · exact (inverseEdge presentation.topSecond).trans
        (congrArg source.incidence.portEdge direct.2.2.2)

/-- Every actual free-output fixed end is exactly the inherited first
bottom slot. Empty edges are retained and excluded by fixed edge form,
not removed from the output carrier. No all-C restriction is used. -/
theorem free_output_fixed_iff_bottom_zero
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (atom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (edge : (generalCutOutputData data wellFormed {F} true).incidence.Edge) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations atom
    edge ∈ (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges ↔
      edge = presentation.bottomEdgeAtSlot 0 := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
  let restriction := generalCutOutputRealization data wellFormed {F} true
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed {F} true atom).val
  have originalAtom_eq : originalAtom = F :=
    Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wellFormed {F} true atom).property)
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp ha {F} presentations
  let presentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations atom
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let named := generalCutEdgeNaming hp ha {F}
    (Sum.inl (originalFixedUntouched hp {F} firstFixed))
  have originalForm : data.incidence.edgeForm firstFixed.val = .nonemptyEnd .fixed :=
    (data.incidence.mem_fixedEndEdges _).mp firstFixed.property
  have first_nonbond : data.incidence.edgeForm
      (data.incidence.portEdge (presentations F).bottomFirst) ≠ .bond := by
    change data.incidence.edgeForm firstFixed.val ≠ .bond
    rw [originalForm]
    simp
  have bottom_decode :
      (generalCutOutputEdgeEquiv data wellFormed {F} true
        (presentation.bottomEdgeAtSlot 0)).val = named := by
    have decoded := (target_slot_edge_decode restriction
      (wholePresentations originalAtom)).1 (0 : Fin 2)
    change (generalCutOutputEdgeEquiv data wellFormed {F} true
      (presentation.bottomEdgeAtSlot 0)).val =
        (generalCutRaw hp ha {F}).portEdge (presentations originalAtom).bottomFirst at decoded
    rw [originalAtom_eq] at decoded
    exact decoded.trans (generalCutRaw_inherited_portEdge hp ha {F}
      (presentations F).bottomFirst first_nonbond)
  have namedForm : (generalCutData data wellFormed {F}).incidence.edgeForm named =
      .nonemptyEnd .fixed :=
    (generalCutRaw_untouched_edgeForm hp ha {F}
      (originalFixedUntouched hp {F} firstFixed)).trans originalForm
  have bottomFixed : presentation.bottomEdgeAtSlot 0 ∈
      (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges := by
    apply ((generalCutOutputData data wellFormed {F} true).incidence.mem_fixedEndEdges _).mpr
    rw [← generalCutOutputEdgeEquiv_edgeForm data wellFormed {F} true,
      bottom_decode]
    exact namedForm
  change edge ∈ (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges ↔
    edge = presentation.bottomEdgeAtSlot 0
  constructor
  · intro fixed
    let wholeEdge := (generalCutOutputEdgeEquiv data wellFormed {F} true edge).val
    have wholeFixed : wholeEdge ∈ (generalCutData data wellFormed {F}).incidence.fixedEndEdges :=
      (generalCutOutputEdgeEquiv_fixed_iff data wellFormed {F} true edge).mp fixed
    have wholeFree : GeneralCutEdgeFree data wellFormed {F} wholeEdge :=
      of_decide_eq_true (generalCutOutputEdgeEquiv_allocation data wellFormed {F} true edge)
    obtain ⟨original, inherited⟩ := generalCut_free_fixed_inherited
      data wellFormed {F} wholeEdge wholeFixed wholeFree
    rcases (fixed_shape original.val).mp original.property with first | second
    · have same : original = firstFixed := Subtype.ext first
      rw [same] at inherited
      apply (generalCutOutputEdgeEquiv data wellFormed {F} true).injective
      apply Subtype.ext
      exact inherited.symm.trans bottom_decode.symm
    · let port := (presentations G).topPortAtSlot other
      have originalIncident : data.incidence.portEdge port = original.val := second.symm
      have wholeIncident : (generalCutData data wellFormed {F}).incidence.portEdge port =
          wholeEdge := by
        rw [← inherited]
        exact (generalCutRaw_untouched_fiber hp ha {F}
          (originalFixedUntouched hp {F} original) port).mpr originalIncident
      have selected := wholeFree port wholeIncident
      have owner := ((data.incidence.mem_topPortsAt G port).mp
        ((presentations G).topPortAtSlot_mem other)).1
      rw [owner] at selected
      exact False.elim (different (Finset.mem_singleton.mp selected).symm)
  · rintro rfl
    exact bottomFixed

/-- The inherited fixed top at G remains fixed in the actual fixed output
and in its exact transported ordered presentation. This does not classify
the other, newly created bond-copy top. -/
theorem fixed_output_inherited_top_fixed
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (originalFixed : (presentations G).topEdgeAtSlot other ∈ data.incidence.fixedEndEdges)
    (atom : (generalCutOutputData data wellFormed {F} false).incidence.Atom) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations atom
    presentation.topEdgeAtSlot other ∈
      (generalCutOutputData data wellFormed {F} false).incidence.fixedEndEdges := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
  let restriction := generalCutOutputRealization data wellFormed {F} false
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed {F} false atom).val
  have originalAtom_eq : originalAtom = G := by
    have absent := of_decide_eq_false
      (generalCutOutputAtomEquiv data wellFormed {F} false atom).property
    rcases exhaustive originalAtom with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp ha {F} presentations
  let presentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations atom
  have originalForm : data.incidence.edgeForm
      ((presentations G).topEdgeAtSlot other) = .nonemptyEnd .fixed :=
    (data.incidence.mem_fixedEndEdges _).mp originalFixed
  have nonbond : data.incidence.edgeForm
      (data.incidence.portEdge ((presentations G).topPortAtSlot other)) ≠ .bond := by
    rw [← RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot, originalForm]
    simp
  have decoded := (target_slot_edge_decode restriction (wholePresentations originalAtom)).2 other
  change (generalCutOutputEdgeEquiv data wellFormed {F} false
      (presentation.topEdgeAtSlot other)).val =
    (generalCutRaw hp ha {F}).portEdge ((presentations originalAtom).topPortAtSlot other) at decoded
  rw [originalAtom_eq] at decoded
  change presentation.topEdgeAtSlot other ∈
    (generalCutOutputData data wellFormed {F} false).incidence.fixedEndEdges
  apply ((generalCutOutputData data wellFormed {F} false).incidence.mem_fixedEndEdges _).mpr
  rw [← generalCutOutputEdgeEquiv_edgeForm data wellFormed {F} false, decoded]
  exact (generalCutRaw_inherited_portForm hp ha {F}
    ((presentations G).topPortAtSlot other) nonbond).trans originalForm

end

end Boltzmann.Molecule.OrientedTwoAtomFixedEnds
