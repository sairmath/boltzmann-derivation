module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomFixedEnds
public import Boltzmann.Molecule.Definition814TerminalFixedComplementTopInheritance
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# The actual new fixed bond copy in the oriented two-atom cut

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the literal j=2 carrier prerequisite for (9.26).

The unique ORIGINAL bond bounds every canonical affected segment by one
bond. The existing ordered incidence therefore makes every unselected
affected port fixed, also for mixed C/O molecules. This proves the new G
top copy is fixed, and, with the literal original two-fixed-end shape,
classifies ALL fixed-output fixed ends as exactly its top ends.

No all-C, output-classification or measure premise is used. Original empty
edges need not be excluded for this conclusion: the actual allocation puts
every empty edge in the free output. They are not deleted. The separate
no-empty hypothesis in C940 remains relevant to its bottom-slot shape.
No native cut identity, general 33A orientation reduction or (9.26)
measure-composition claim is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedTwoAtomBondFixed

open Classical
open RawIncidence.OvSegment
open AffectedSegmentPorts OriginalPortBridge OriginalCutIncidence OriginalCutArity
open GeneralCutRaw GeneralCutArity GeneralCutLinePath GeneralCutSelection
open GeneralCutOriginalFactors Definition812OrderedCut
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors

noncomputable section

private theorem ordered_unselected_port_fixed {q : ℕ} (bound : q ≤ 1)
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (port : Incidence.OrderedPort q) (unselected : port.val.1 ∉ A) :
    EdgeFormData.edgeForm A nonempty (Incidence.portEdge A nonempty port) =
      .nonemptyEnd .fixed := by
  rcases port with ⟨⟨atom, side⟩, valid⟩
  cases side with
  | bottom =>
    change EdgeFormData.edgeForm A nonempty
      (Incidence.portEdge A nonempty (Incidence.bottomPort atom valid)) = _
    rw [Incidence.portEdge_unselected_bottom A nonempty atom unselected valid]
    rfl
  | top =>
    have positive : 0 < atom.val := valid
    have notBounded : ¬ atom.val < q := by omega
    change EdgeFormData.edgeForm A nonempty
      (Incidence.portEdge A nonempty (Incidence.topPort atom valid)) = _
    rw [Incidence.portEdge_unselected_bottom_endpoint_top A nonempty atom
      unselected positive notBounded]
    rfl

private theorem affected_unselected_port_fixed_of_uniqueBond
    {M : RawIncidence} (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (bond : M.Edge)
    (uniqueBond : ∀ edge : M.Edge, M.edgeForm edge = .bond → edge = bond)
    (edgeClass : AffectedOriginalClass hpath selection)
    (port : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val))
    (unselected : M.portAtom port.val ∉ selection) :
    originalBondCutEdgeForm hpath hacyclic
        (canonicalOriginalSegment hpath edgeClass.val)
        (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
        (affectedClass_atoms_nonempty hpath selection edgeClass)
        selection (affectedClass_selected_nonempty hpath selection edgeClass)
        (affectedClassPortEdge hpath hacyclic selection edgeClass port) =
      .nonemptyEnd .fixed := by
  let segment := canonicalOriginalSegment hpath edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hpath edgeClass.val
  let nonemptyAtoms := affectedClass_atoms_nonempty hpath selection edgeClass
  let selected := affectedClass_selected_nonempty hpath selection edgeClass
  let A := originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection
  let nonempty := originalSelectedIndices_nonempty hpath hacyclic segment hmax
    nonemptyAtoms selection selected
  let ordered := (orderedOriginalBondPortEquiv hpath segment).symm port
  have bound : (bondEdgesHighToLow segment).length ≤ 1 := by
    rw [length_bondEdgesHighToLow]
    apply Finset.card_le_one.mpr
    intro first _ second _
    apply Subtype.ext
    exact (uniqueBond first.val first.property).trans
      (uniqueBond second.val second.property).symm
  have unselectedIndex : ordered.val.1 ∉ A := by
    intro member
    have originalMember := (mem_originalSelectedIndices hpath hacyclic segment hmax
      nonemptyAtoms selection ordered.val.1).mp member
    rw [orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax
      nonemptyAtoms port] at originalMember
    exact unselected originalMember
  change EdgeFormData.edgeForm A nonempty (Incidence.portEdge A nonempty ordered) = _
  exact ordered_unselected_port_fixed bound A nonempty ordered unselectedIndex

/-- The actual unselected side of the unique original bond has fixed form.
Mixed selection is witnessed by two literal original ports, not assumed as
an output classification. No restriction on atom kinds is needed. -/
theorem unselected_bond_port_fixed_of_uniqueBond
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom) (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (selectedPort port : data.incidence.Port)
    (form : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (sameEdge : data.incidence.portEdge selectedPort = data.incidence.portEdge port)
    (selected : data.incidence.portAtom selectedPort ∈ selection)
    (unselected : data.incidence.portAtom port ∉ selection) :
    (generalCutData data wellFormed selection).incidence.edgeForm
      ((generalCutData data wellFormed selection).incidence.portEdge port) =
        .nonemptyEnd .fixed := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, incident⟩ :=
    (generalCutEdgeNaming hp ha selection).surjective
      ((generalCutData data wellFormed selection).incidence.portEdge port)
  · have originalIncident :=
      (generalCutRaw_untouched_fiber hp ha selection untouched port).mp incident.symm
    have originalForm : data.incidence.edgeForm untouched.val = .bond := by
      rw [← originalIncident]
      exact form
    have selectedIncident := sameEdge.trans originalIncident
    exact False.elim (unselected ((untouchedOriginalBond_port_selection_iff hp selection
      untouched originalForm selectedPort port selectedIncident originalIncident).mp selected))
  · obtain ⟨localPort, samePort, localIncident⟩ :=
      (generalCutRaw_affected_fiber hp ha selection edgeClass localEdge port).mp incident.symm
    rw [← incident]
    change (generalCutRaw hp ha selection).edgeForm
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩)) = _
    rw [generalCutRaw_edgeForm_named]
    change originalBondCutEdgeForm hp ha
      (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass)
      selection (affectedClass_selected_nonempty hp selection edgeClass) localEdge = _
    rw [← localIncident]
    exact affected_unselected_port_fixed_of_uniqueBond hp ha selection bond uniqueBond
      edgeClass localPort (by simpa only [samePort] using unselected)

private theorem target_top_edge_decode
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    {atom : target.incidence.Atom}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val) (slot : Fin 2) :
    (restriction.edgeEquiv.symm
      ((restriction.targetAtomBranchPresentation original).topEdgeAtSlot slot)).val =
        source.incidence.portEdge (original.topPortAtSlot slot) := by
  let presentation := restriction.targetAtomBranchPresentation original
  have inverseEdge (port : target.incidence.Port) :
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).val =
        source.incidence.portEdge (restriction.portEquiv.symm port).val := by
    have mapped := restriction.portEdge_map (restriction.portEquiv.symm port)
    have inverse := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      ComponentRestrictionPort.edge] using inverse
  have direct := restriction.targetAtomBranchPresentation_source_direct original
  fin_cases slot
  · exact (inverseEdge presentation.topFirst).trans
      (congrArg source.incidence.portEdge direct.2.2.1)
  · exact (inverseEdge presentation.topSecond).trans
      (congrArg source.incidence.portEdge direct.2.2.2)

/-- The specified original G top bond becomes fixed in the ACTUAL fixed
output, in its existing transported ordered presentation. -/
theorem fixed_output_bond_top_fixed
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot slot = bond)
    (atom : (generalCutOutputData data wellFormed {F} false).incidence.Atom) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations atom
    presentation.topEdgeAtSlot slot ∈
      (generalCutOutputData data wellFormed {F} false).incidence.fixedEndEdges := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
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
  have decoded := target_top_edge_decode (generalCutOutputRealization data wellFormed {F} false)
    (wholePresentations originalAtom) slot
  change (generalCutOutputEdgeEquiv data wellFormed {F} false
      (presentation.topEdgeAtSlot slot)).val =
    (generalCutRaw hp ha {F}).portEdge ((presentations originalAtom).topPortAtSlot slot) at decoded
  rw [originalAtom_eq] at decoded
  change presentation.topEdgeAtSlot slot ∈
    (generalCutOutputData data wellFormed {F} false).incidence.fixedEndEdges
  apply ((generalCutOutputData data wellFormed {F} false).incidence.mem_fixedEndEdges _).mpr
  rw [← generalCutOutputEdgeEquiv_edgeForm data wellFormed {F} false, decoded]
  apply unselected_bond_port_fixed_of_uniqueBond data wellFormed {F} bond uniqueBond
    ((presentations F).bottomPortAtSlot 1) ((presentations G).topPortAtSlot slot)
  · change data.incidence.edgeForm ((presentations G).topEdgeAtSlot slot) = .bond
    rw [secondBond, bondForm]
  · exact firstBond.trans secondBond.symm
  · exact Finset.mem_singleton.mpr
      (((data.incidence.mem_bottomPortsAt F _).mp
        ((presentations F).bottomPortAtSlot_mem 1)).1)
  · rw [((data.incidence.mem_topPortsAt G _).mp
      ((presentations G).topPortAtSlot_mem slot)).1]
    simpa only [Finset.mem_singleton] using Ne.symm different

private theorem original_G_port_fixed_iff_top
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot other : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot slot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (port : data.incidence.Port) (owner : data.incidence.portAtom port = G) :
    (generalCutData data wellFormed {F}).incidence.edgeForm
      ((generalCutData data wellFormed {F}).incidence.portEdge port) = .nonemptyEnd .fixed ↔
        data.incidence.portSide port = .top := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
  by_cases isBond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond
  · have incident := uniqueBond _ isBond
    have fixed := unselected_bond_port_fixed_of_uniqueBond data wellFormed {F} bond uniqueBond
      ((presentations F).bottomPortAtSlot 1) port isBond (firstBond.trans incident.symm)
      (Finset.mem_singleton.mpr (((data.incidence.mem_bottomPortsAt F _).mp
        ((presentations F).bottomPortAtSlot_mem 1)).1))
      (by simpa only [owner, Finset.mem_singleton] using Ne.symm different)
    have top : data.incidence.portSide port = .top := by
      cases side : data.incidence.portSide port with
      | top => rfl
      | bottom =>
        have pMember := (data.incidence.mem_portsOfEdgeOnSide bond .bottom port).mpr
          ⟨incident, side⟩
        have fMember := (data.incidence.mem_portsOfEdgeOnSide bond .bottom
          ((presentations F).bottomPortAtSlot 1)).mpr
          ⟨firstBond, ((data.incidence.mem_bottomPortsAt F _).mp
            ((presentations F).bottomPortAtSlot_mem 1)).2⟩
        have same := (Finset.card_le_one_iff.mp
          (le_of_eq (hp.bondOrientation.bottomPort_card bond bondForm))) pMember fMember
        have atomEq := congrArg data.incidence.portAtom same
        rw [owner, ((data.incidence.mem_bottomPortsAt F _).mp
          ((presentations F).bottomPortAtSlot_mem 1)).1] at atomEq
        exact False.elim (different atomEq.symm)
    exact ⟨fun _ => top, fun _ => fixed⟩
  · change (generalCutRaw hp ha {F}).edgeForm
        ((generalCutRaw hp ha {F}).portEdge port) = .nonemptyEnd .fixed ↔
      data.incidence.portSide port = .top
    rw [generalCutRaw_inherited_portForm hp ha {F} port isBond]
    constructor
    · intro fixed
      rcases (fixed_shape _).mp ((data.incidence.mem_fixedEndEdges _).mpr fixed) with first | second
      · have same := data.incidence.nonemptyEnd_unique_port hp fixed rfl first.symm
        have atomEq := congrArg data.incidence.portAtom same
        change data.incidence.portAtom port = data.incidence.portAtom (presentations F).bottomFirst at atomEq
        rw [owner, ((data.incidence.mem_bottomPortsAt F _).mp
          (presentations F).bottomFirst_mem).1] at atomEq
        exact False.elim (different atomEq.symm)
      · have same := data.incidence.nonemptyEnd_unique_port hp fixed rfl second.symm
        exact (congrArg data.incidence.portSide same).trans
          (((data.incidence.mem_topPortsAt G _).mp
            ((presentations G).topPortAtSlot_mem other)).2)
    · intro top
      have otherFixed := (data.incidence.mem_fixedEndEdges _).mp
        ((fixed_shape ((presentations G).topEdgeAtSlot other)).mpr (Or.inr rfl))
      have distinctSlots : slot ≠ other := by
        intro equal
        have incompatible := otherFixed
        rw [← equal, secondBond, bondForm] at incompatible
        contradiction
      obtain ⟨index, samePort⟩ : ∃ index : Fin 2, port = (presentations G).topPortAtSlot index := by
        rcases (presentations G).top_exhaustive port
            ((data.incidence.mem_topPortsAt G port).mpr ⟨owner, top⟩) with first | second
        · exact ⟨0, first⟩
        · exact ⟨1, second⟩
      have indexCases : index = slot ∨ index = other := by
        omega
      rcases indexCases with first | second
      · exfalso
        apply isBond
        rw [samePort, first]
        change data.incidence.edgeForm ((presentations G).topEdgeAtSlot slot) = .bond
        rw [secondBond, bondForm]
      · rw [samePort, second]
        exact otherFixed

/-- Complete fixed-output classification for the literal oriented j=2
geometry. Empty components are preserved by the construction; none can
occur on the fixed side. Atom kinds and original fixed-end orientations
are unchanged. -/
theorem fixed_output_fixed_iff_top
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot other : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot slot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (edge : (generalCutOutputData data wellFormed {F} false).incidence.Edge) :
    edge ∈ (generalCutOutputData data wellFormed {F} false).incidence.fixedEndEdges ↔
      (generalCutOutputData data wellFormed {F} false).incidence.IsTopEnd edge := by
  let output := generalCutOutputData data wellFormed {F} false
  let restriction := generalCutOutputRealization data wellFormed {F} false
  have hpath := (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  have portIff (port : output.incidence.Port) :
      output.incidence.edgeForm (output.incidence.portEdge port) = .nonemptyEnd .fixed ↔
        output.incidence.portSide port = .top := by
    let original := (generalCutOutputPortEquiv data wellFormed {F} false port).val
    have owner : data.incidence.portAtom original = G := by
      have absent := of_decide_eq_false
        (generalCutOutputPortEquiv data wellFormed {F} false port).property
      rcases exhaustive (data.incidence.portAtom original) with first | second
      · exact False.elim (absent (Finset.mem_singleton.mpr first))
      · exact second
    have inverseEdge :
        (generalCutOutputEdgeEquiv data wellFormed {F} false
          (output.incidence.portEdge port)).val =
        (generalCutData data wellFormed {F}).incidence.portEdge original := by
      change (restriction.edgeEquiv.symm (output.incidence.portEdge port)).val =
        (generalCutData data wellFormed {F}).incidence.portEdge
          (restriction.portEquiv.symm port).val
      have mapped := restriction.portEdge_map (restriction.portEquiv.symm port)
      have inverse := congrArg (fun value => (restriction.edgeEquiv.symm value).val) mapped
      simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
        ComponentRestrictionPort.edge] using inverse
    have side : output.incidence.portSide port = data.incidence.portSide original := by
      change output.incidence.portSide port =
        (generalCutData data wellFormed {F}).incidence.portSide
          (restriction.portEquiv.symm port).val
      have mapped := restriction.portSide_map (restriction.portEquiv.symm port)
      simpa only [Equiv.apply_symm_apply] using mapped
    rw [← generalCutOutputEdgeEquiv_edgeForm data wellFormed {F} false, inverseEdge, side]
    exact original_G_port_fixed_iff_top data wellFormed F G different presentations slot other
      bond bondForm uniqueBond firstBond secondBond fixed_shape original owner
  have notEmpty : output.incidence.edgeForm edge ≠ .emptyEnd := by
    intro empty
    have nonfree := of_decide_eq_false
      (generalCutOutputEdgeEquiv_allocation data wellFormed {F} false edge)
    apply nonfree
    apply generalCutEdgeFree_of_emptyEnd data wellFormed {F}
    exact (generalCutOutputEdgeEquiv_edgeForm data wellFormed {F} false edge).trans empty
  change edge ∈ output.incidence.fixedEndEdges ↔ output.incidence.IsTopEnd edge
  constructor
  · intro fixed
    have form := (output.incidence.mem_fixedEndEdges edge).mp fixed
    have nonempty : (output.incidence.portsOfEdge edge).Nonempty := by
      apply Finset.card_pos.mp
      rw [hpath.nonemptyEndArity edge .fixed form]
      decide
    obtain ⟨port, member⟩ := nonempty
    have incident := (output.incidence.mem_portsOfEdge edge port).mp member
    exact (output.incidence.isTopEnd_iff edge).mpr
      ⟨(output.incidence.mem_endEdges edge).mpr (Or.inr (Or.inl form)),
        Or.inr ⟨port, member, (portIff port).mp (by rw [incident]; exact form)⟩⟩
  · intro top
    rcases ((output.incidence.isTopEnd_iff edge).mp top).2 with empty | ⟨port, member, side⟩
    · exact False.elim (notEmpty empty)
    · apply (output.incidence.mem_fixedEndEdges edge).mpr
      have incident := (output.incidence.mem_portsOfEdge edge port).mp member
      rw [← incident]
      exact (portIff port).mpr side

end

end Boltzmann.Molecule.OrientedTwoAtomBondFixed
