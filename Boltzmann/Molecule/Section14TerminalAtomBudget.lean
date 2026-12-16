module

public import Boltzmann.Molecule.Section14TreeClassEmbedding
public import Boltzmann.Molecule.Section14RootSegmentInput
public import Boltzmann.Molecule.ActualTerminalAtomPartition

/-!
# Actual Section 14 terminals have atoms and are counted by original atoms

The original exact-T component clause and an actual atom exclude empty
edges. Root marking, Point 4 and both literal cut outputs preserve that
fact. Every canonical complete-component leaf has an edge, hence a real
atom. The actual atom-partition equivalence gives an injection back into
the original atom carrier. Consumer: unselected-terminal factors in
(14.28)/P6.1; no empty-phase volume is normalized or silently omitted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ComponentRestrictionConstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutLayers
open Section14RootSegment
noncomputable section

private theorem cut_noEmpty (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge) :
    (generalCutOutputData data wf selection side).incidence.edgeForm edge ≠ .emptyEnd := by
  intro empty
  let whole := generalCutOutputEdgeEquiv data wf selection side edge
  have wholeEmpty : (generalCutData data wf selection).incidence.edgeForm whole.val = .emptyEnd :=
    (generalCutOutputEdgeEquiv_edgeForm data wf selection side edge).trans empty
  obtain ⟨original, originalEmpty, _⟩ := generalCut_emptyEnd_inherited
    wf.linePathWellFormed wf.parentAcyclic selection whole.val wholeEmpty
  exact noEmpty original originalEmpty

private theorem zero_has_no_edges (data : MoleculeData) (wf : data.WellFormed)
    (zero : data.incidence.atomCount = 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    IsEmpty data.incidence.Edge := by
  letI : IsEmpty data.incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    have bounded := atom.val.isLt
    omega
  refine ⟨fun edge => ?_⟩
  have ports : (data.incidence.portsOfEdge edge).Nonempty := by
    apply Finset.card_pos.mp
    cases form : data.incidence.edgeForm edge with
    | bond => rw [wf.bondsHaveTwoPorts edge form]; exact Nat.zero_lt_succ 1
    | nonemptyEnd status => rw [wf.nonemptyEndsHaveOnePort edge status form]; exact Nat.zero_lt_one
    | emptyEnd => exact False.elim (noEmpty edge form)
  obtain ⟨port, _⟩ := ports
  exact isEmptyElim (data.incidence.portAtom port)

private theorem original_noEmpty
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom) :
    ∀ edge : M.data.incidence.Edge, M.data.incidence.edgeForm edge ≠ .emptyEnd := by
  obtain ⟨atom⟩ := hasAtom
  obtain ⟨port, portMember⟩ := Finset.card_pos.mp
    (show 0 < (M.data.incidence.bottomPortsAt atom).card by
      rw [M.wellFormed.atomsHaveTwoBottomPorts atom]; norm_num)
  let component := HardSphere.definition57ExactComponentOfLine M (M.section14RootLine member.2.2.2.1)
  have atComponent : atom ∈ M.data.incidence.moleculeComponentAtoms component := by
    apply (M.data.incidence.mem_moleculeComponentAtoms component atom).mpr
    refine ⟨M.data.incidence.portEdge port, .bottom, ?_, port, portMember, rfl⟩
    exact (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed _ _ rfl).trans (section14_exact_T_connected member _).symm
  intro edge
  apply AtomBearingComponentNoEmpty.edge_ne_empty_of_atom_mem_component
    M.data.incidence M.wellFormed.linePathWellFormed.emptyEndArity component atom atComponent edge
  exact (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    M.wellFormed.linePathWellFormed _ _ rfl).trans (section14_exact_T_connected member _).symm

private theorem regularized_noEmpty
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd := by
  intro data
  let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
  have boundaryNoEmpty (edge : boundary.data.incidence.Edge) : boundary.data.incidence.edgeForm edge ≠ .emptyEnd := by
    change (if edge ∈ ({(M.wellFormed.lineEndWellFormed.topEndOf
      (M.section14RootLine member.2.2.2.1)).val} : Finset M.data.incidence.Edge)
      then EdgeForm.nonemptyEnd .fixed else
      match M.data.incidence.edgeForm edge with
      | .nonemptyEnd _ => .nonemptyEnd .free
      | form => form) ≠ .emptyEnd
    split_ifs
    · decide
    · cases form : M.data.incidence.edgeForm edge with
      | bond => decide
      | nonemptyEnd status => exact EdgeForm.noConfusion
      | emptyEnd => exact False.elim (original_noEmpty M member hasAtom edge form)
  let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
  intro edge
  change (raw root).edgeForm edge ≠ .emptyEnd
  obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
  · rw [raw_edgeForm_named]
    exact boundaryNoEmpty original.val
  · rw [raw_edgeForm_named]
    cases side with
    | bottom => exact EdgeForm.noConfusion
    | top => exact EdgeForm.noConfusion

private theorem terminal_positive
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) →
      ∀ terminal : TerminalComponent tree, 0 < (terminalData tree terminal).incidence.atomCount := by
  induction tree with
  | leaf data wf =>
    intro noEmpty component
    let realization := canonicalComponentRestrictionRealization wf {component}
    have targetNoEmpty (edge : (componentRestrictionData data wf {component}).incidence.Edge) :
        (componentRestrictionData data wf {component}).incidence.edgeForm edge ≠ .emptyEnd := by
      let original := realization.edgeEquiv.symm edge
      have form := realization.edgeForm_map original
      have same : (componentRestrictionData data wf {component}).incidence.edgeForm edge =
          data.incidence.edgeForm original.val := by
        simpa only [original, Equiv.apply_symm_apply] using form
      rw [same]
      exact noEmpty original.val
    by_contra notPositive
    have zero : (componentRestrictionData data wf {component}).incidence.atomCount = 0 := by
      change ¬ 0 < (componentRestrictionData data wf {component}).incidence.atomCount at notPositive
      omega
    letI := zero_has_no_edges _ realization.targetWellFormed zero targetNoEmpty
    obtain ⟨edge, owner⟩ := Quotient.exists_rep component
    let retained : ComponentRestrictionEdge data {component} :=
      ⟨edge, (data.mem_edgesInMoleculeComponents_iff {component} edge).mpr
        (Finset.mem_singleton.mpr owner)⟩
    exact isEmptyElim (realization.edgeEquiv retained)
  | @cut data wf selection free fixed ihFree ihFixed =>
    intro noEmpty terminal
    cases terminal with
    | inl terminal => exact ihFree (cut_noEmpty data wf noEmpty selection true) terminal
    | inr terminal => exact ihFixed (cut_noEmpty data wf noEmpty selection false) terminal

/-- The actual root-regularized exact-T tree has no zero-atom terminals,
and its complete terminal count is at most the original number of atoms. -/
theorem section14_regularized_terminal_atom_budget
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)
    (tree : CutTree
      (M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1)
      (M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
        hasAtom member.2.2.1 (member.1.trans member.2.1.symm))) :
    (∀ terminal : TerminalComponent tree, 0 < (terminalData tree terminal).incidence.atomCount) ∧
      Fintype.card (TerminalComponent tree) ≤ M.data.incidence.atomCount := by
  have positive := terminal_positive tree (regularized_noEmpty M member hasAtom)
  refine ⟨positive, ?_⟩
  have inhabited (terminal : TerminalComponent tree) : Nonempty (terminalData tree terminal).incidence.Atom := by
    apply Fintype.card_pos_iff.mp
    simpa only [Identity.card] using positive terminal
  let selected : TerminalComponent tree → M.data.incidence.Atom := fun terminal =>
    terminalAtomSigmaEquiv tree ⟨terminal, Classical.choice (inhabited terminal)⟩
  have injective : Function.Injective selected := by
    intro first second equal
    exact congrArg Sigma.fst ((terminalAtomSigmaEquiv tree).injective equal)
  simpa only [Identity.card] using Fintype.card_le_of_injective selected injective

/-- In the actual Section 14 producer's elementary-or-zero conclusion,
the zero branch is impossible. All terminal factors are elementary and
their total number is bounded by the original atom count. -/
theorem section14_regularized_terminal_elementary
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)
    (tree : CutTree
      (M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1)
      (M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
        hasAtom member.2.2.1 (member.1.trans member.2.1.symm)))
    (shape : ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0) :
    (∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ) ∧
      Fintype.card (TerminalComponent tree) ≤ M.data.incidence.atomCount := by
  have budget := section14_regularized_terminal_atom_budget M member hasAtom tree
  refine ⟨?_, budget.2⟩
  intro terminal
  rcases shape terminal with elementary | zero
  · exact elementary
  · exact False.elim ((Nat.ne_of_gt (budget.1 terminal)) zero)

end
end Boltzmann.Molecule
