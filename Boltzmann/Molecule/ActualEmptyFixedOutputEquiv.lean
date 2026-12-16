module

public import Boltzmann.Molecule.Definition814TerminalCutSchedule
public import Boltzmann.Molecule.Definition814TerminalFixedLine
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularState
public import Boltzmann.Molecule.Definition73BackwardPrefixRestriction
public import Boltzmann.Molecule.ActualNormalCNativeState

/-!
# Geometry of the actual fixed output of an empty cut

The empty selection affects no maximal segment.  Its intermediate raw cut
therefore retains every original edge, port, atom and old line.  Genuine
bottom-end uniqueness proves that serial-component relining is a bijection,
not merely a projection.  If the original incidence has no empty edge, all
actual cut components are fixed, and the canonical fixed output is exactly
isomorphic to the original incidence through its existing decoders.

The original-rank output schedule and the existing ordered presentations
are retained.  This file supplies geometric input for backward-prefix
restriction; it does not assert a kernel or measure transport identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyFixedOutputEquiv

open Classical
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule TerminalFixedLine
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open BackwardPrefixSuccessor

noncomputable section

private theorem empty_not_affected {M : RawIncidence}
    (path : M.LinePathWellFormed) (edgeClass : M.MaximalOvSegment) :
    ¬ OriginalClassAffected path ∅ edgeClass := by
  rintro ⟨⟨atom, _, selected⟩, _⟩
  exact Finset.notMem_empty atom selected

private def emptyCarrierEquiv {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) :
    GeneralCutEdgeCarrier path acyclic ∅ ≃ M.Edge where
  toFun
    | .inl edge => edge.val
    | .inr block => False.elim (empty_not_affected path block.1.val block.1.property)
  invFun edge := .inl ⟨edge, fun affected => empty_not_affected path _ affected.2⟩
  left_inv entry := by
    cases entry with
    | inl edge => rfl
    | inr block => exact False.elim (empty_not_affected path _ block.1.property)
  right_inv _ := rfl

private def emptyRawIso {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) :
    RawIncidenceIso (generalCutRaw path acyclic ∅) M where
  atomEquiv := Equiv.refl _
  edgeEquiv := (generalCutEdgeEquiv path acyclic ∅).trans (emptyCarrierEquiv path acyclic)
  portEquiv := Equiv.refl _
  lineEquiv := Equiv.refl _
  linkEquiv := Equiv.refl _
  atomKind_map _ := rfl
  edgeForm_map edge := by
    obtain ⟨entry, rfl⟩ := (generalCutEdgeNaming path acyclic ∅).surjective edge
    cases entry with
    | inl original =>
        calc
          _ = M.edgeForm original.val :=
            congrArg (fun entry => M.edgeForm (emptyCarrierEquiv path acyclic entry))
              ((generalCutEdgeNaming path acyclic ∅).symm_apply_apply (Sum.inl original))
          _ = _ := (generalCutRaw_edgeForm_named path acyclic ∅ (Sum.inl original)).symm
    | inr block => exact False.elim (empty_not_affected path _ block.1.property)
  portEdge_map port := by
    have untouched : ¬ OriginalPortAffected path ∅ port :=
      fun affected => empty_not_affected path _ affected.2
    change M.portEdge port = emptyCarrierEquiv path acyclic
      (generalCutEdgeEquiv path acyclic ∅ ((generalCutRaw path acyclic ∅).portEdge port))
    rw [generalCutRaw_portEdge_untouched path acyclic ∅ port untouched]
    exact (congrArg (emptyCarrierEquiv path acyclic)
      ((generalCutEdgeNaming path acyclic ∅).symm_apply_apply
        (Sum.inl ⟨M.portEdge port, untouched⟩))).symm
  portAtom_map _ := rfl
  portSide_map _ := rfl
  lineOfEdge_map edge := by
    obtain ⟨entry, rfl⟩ := (generalCutEdgeNaming path acyclic ∅).surjective edge
    cases entry with
    | inl original =>
        calc
          _ = M.lineOfEdge original.val :=
            congrArg (fun entry => M.lineOfEdge (emptyCarrierEquiv path acyclic entry))
              ((generalCutEdgeNaming path acyclic ∅).symm_apply_apply (Sum.inl original))
          _ = _ := (generalCutRaw_lineOfEdge_named path acyclic ∅ (Sum.inl original)).symm
    | inr block => exact False.elim (empty_not_affected path _ block.1.property)

private def relineLineEquiv (M : RawIncidence)
    (oldEnds : M.LineEndWellFormed) (newEnds : M.toyCutReline.LineEndWellFormed) :
    M.toyCutReline.Line ≃ M.Line where
  toFun := M.toyCutRelineOldLine
  invFun line := M.toyCutReline.lineOfEdge (oldEnds.bottomEndOf line).val
  left_inv line := by
    have owner := M.toyCutRelineOldLine_lineOfEdge (newEnds.bottomEndOf line).val
    rw [newEnds.lineOfEdge_bottomEndOf] at owner
    have sameEnd : oldEnds.bottomEndOf (M.toyCutRelineOldLine line) =
        newEnds.bottomEndOf line := by
      rw [owner]
      exact oldEnds.bottomEndOf_lineOfEdge (newEnds.bottomEndOf line)
    change M.toyCutReline.lineOfEdge (oldEnds.bottomEndOf (M.toyCutRelineOldLine line)).val = line
    rw [sameEnd, newEnds.lineOfEdge_bottomEndOf]
  right_inv line := by
    rw [M.toyCutRelineOldLine_lineOfEdge, oldEnds.lineOfEdge_bottomEndOf]

private def relineIso (M : RawIncidence)
    (oldEnds : M.LineEndWellFormed) (newEnds : M.toyCutReline.LineEndWellFormed) :
    RawIncidenceIso M.toyCutReline M where
  atomEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  portEquiv := Equiv.refl _
  lineEquiv := relineLineEquiv M oldEnds newEnds
  linkEquiv := Equiv.refl _
  atomKind_map _ := rfl
  edgeForm_map _ := rfl
  portEdge_map _ := rfl
  portAtom_map _ := rfl
  portSide_map _ := rfl
  lineOfEdge_map edge := (M.toyCutRelineOldLine_lineOfEdge edge).symm

/-- The whole empty cut retains all primitive original incidence fields,
including empty edges when present.  Only the output allocation below
requires the no-empty-edge premise. -/
def emptyWholeIso (data : MoleculeData) (wf : data.WellFormed) :
    RawIncidenceIso (generalCutData data wf ∅).incidence data.incidence :=
  (relineIso (generalCutRaw wf.linePathWellFormed wf.parentAcyclic ∅)
    ((emptyRawIso wf.linePathWellFormed wf.parentAcyclic).symm.lineEndWellFormed
      wf.lineEndWellFormed)
    (generalCutData_wellFormed data wf ∅).lineEndWellFormed).trans
      (emptyRawIso wf.linePathWellFormed wf.parentAcyclic)

private theorem empty_not_free (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (edge : (generalCutData data wf ∅).incidence.Edge) :
    ¬ GeneralCutEdgeFree data wf ∅ edge := by
  intro free
  have ports : ((generalCutData data wf ∅).incidence.portsOfEdge edge).Nonempty := by
    apply Finset.card_pos.mp
    cases form : (generalCutData data wf ∅).incidence.edgeForm edge with
    | bond =>
        rw [(generalCutData_wellFormed data wf ∅).bondsHaveTwoPorts edge form]
        exact Nat.zero_lt_succ 1
    | nonemptyEnd status =>
        rw [(generalCutData_wellFormed data wf ∅).nonemptyEndsHaveOnePort edge status form]
        exact Nat.zero_lt_one
    | emptyEnd =>
        exact False.elim (noEmpty ((emptyWholeIso data wf).edgeEquiv edge)
          ((emptyWholeIso data wf).edgeForm_map edge |>.trans form))
  obtain ⟨port, member⟩ := ports
  exact Finset.notMem_empty _ (free port
    (((generalCutData data wf ∅).incidence.mem_portsOfEdge edge port).mp member))

/-- With no original empty edge, every actual whole-cut component is fixed.
This follows from port arity, not from the number of retained atoms. -/
theorem empty_fixed_components (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    generalCutOutputComponents data wf ∅ false = Finset.univ := by
  ext component
  obtain ⟨edge, same⟩ := Quotient.exists_rep component
  change (generalCutData data wf ∅).incidence.moleculeComponentOfEdge edge = component at same
  rw [← same, generalCutOutput_component_mem_iff]
  simp [empty_not_free data wf noEmpty edge]

private def totalRestrictionIso {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (r : ComponentRestrictionRealization source target components)
    (total : components = Finset.univ) : RawIncidenceIso target.incidence source.incidence := by
  have atoms : ∀ atom, atom ∈ source.atomsInMoleculeComponents components := by
    intro atom
    rw [total, source.mem_atomsInMoleculeComponents_iff]
    let pair := source.incidence.bottomPortPair r.sourceWellFormed.atomsHaveTwoBottomPorts atom
    exact ⟨source.incidence.portEdge pair.first, .bottom, Finset.mem_univ _,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
  have edges : ∀ edge, edge ∈ source.edgesInMoleculeComponents components := by
    intro edge
    simp [total, MoleculeData.EdgeInMoleculeComponents]
  have ports : ∀ port, port ∈ source.portsInMoleculeComponents components := by
    intro port
    simp [total, MoleculeData.PortInMoleculeComponents, MoleculeData.EdgeInMoleculeComponents]
  have lines : ∀ line, line ∈ source.linesInMoleculeComponents
      r.sourceWellFormed.lineEndWellFormed components := by
    intro line
    simp [total, MoleculeData.LineInMoleculeComponents]
  have links : ∀ link, link ∈ source.initialLinksInternalToMoleculeComponents components := by
    intro link
    simp [total, MoleculeData.InitialLinkInternalToMoleculeComponents,
      MoleculeData.EdgeInMoleculeComponents]
  refine
    { atomEquiv := r.atomEquiv.symm.trans (Equiv.subtypeUnivEquiv atoms)
      edgeEquiv := r.edgeEquiv.symm.trans (Equiv.subtypeUnivEquiv edges)
      portEquiv := r.portEquiv.symm.trans (Equiv.subtypeUnivEquiv ports)
      lineEquiv := r.lineEquiv.symm.trans (Equiv.subtypeUnivEquiv lines)
      linkEquiv := r.linkEquiv.symm.trans (Equiv.subtypeUnivEquiv links)
      atomKind_map := ?_
      edgeForm_map := ?_
      portEdge_map := ?_
      portAtom_map := ?_
      portSide_map := ?_
      lineOfEdge_map := ?_ }
  · intro atom
    exact (r.atomKind_map (r.atomEquiv.symm atom)).symm.trans
      (congrArg target.incidence.atomKind (r.atomEquiv.apply_symm_apply atom))
  · intro edge
    exact (r.edgeForm_map (r.edgeEquiv.symm edge)).symm.trans
      (congrArg target.incidence.edgeForm (r.edgeEquiv.apply_symm_apply edge))
  · intro port
    change source.incidence.portEdge (r.portEquiv.symm port).val =
      (r.edgeEquiv.symm (target.incidence.portEdge port)).val
    have same : (r.portEquiv.symm port).edge =
        r.edgeEquiv.symm (target.incidence.portEdge port) := by
      apply r.edgeEquiv.injective
      rw [← r.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  · intro port
    change source.incidence.portAtom (r.portEquiv.symm port).val =
      (r.atomEquiv.symm (target.incidence.portAtom port)).val
    have same : (r.portEquiv.symm port).atom =
        r.atomEquiv.symm (target.incidence.portAtom port) := by
      apply r.atomEquiv.injective
      rw [← r.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  · intro port
    exact (r.portSide_map (r.portEquiv.symm port)).symm.trans
      (congrArg target.incidence.portSide (r.portEquiv.apply_symm_apply port))
  · intro edge
    change source.incidence.lineOfEdge (r.edgeEquiv.symm edge).val =
      (r.lineEquiv.symm (target.incidence.lineOfEdge edge)).val
    have same : (r.edgeEquiv.symm edge).line r.sourceWellFormed =
        r.lineEquiv.symm (target.incidence.lineOfEdge edge) := by
      apply r.lineEquiv.injective
      rw [← r.lineOfEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same

/-- Exact fixed-output to original incidence isomorphism through the
existing component-restriction and cut-edge decoders. -/
def emptyFixedIso (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    RawIncidenceIso (generalCutOutputData data wf ∅ false).incidence data.incidence :=
  (totalRestrictionIso (generalCutOutputRealization data wf ∅ false)
    (empty_fixed_components data wf noEmpty)).trans (emptyWholeIso data wf)

/-- The isomorphism reads the exact original atom from the existing output
equivalence, not an arbitrary same-cardinality carrier. -/
theorem emptyFixedIso_atom (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (atom : (generalCutOutputData data wf ∅ false).incidence.Atom) :
    (emptyFixedIso data wf noEmpty).atomEquiv atom =
      (generalCutOutputAtomEquiv data wf ∅ false atom).val := rfl

/-- Every port is the same literal original port after actual decoding. -/
theorem emptyFixedIso_port (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (port : (generalCutOutputData data wf ∅ false).incidence.Port) :
    (emptyFixedIso data wf noEmpty).portEquiv port =
      ((generalCutOutputRealization data wf ∅ false).portEquiv.symm port).val := rfl

/-- The edge bijection factors through the SAME actual whole-cut edge
decoder already used by output-state restriction. -/
theorem emptyFixedIso_edge (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (edge : (generalCutOutputData data wf ∅ false).incidence.Edge) :
    (emptyWholeIso data wf).edgeEquiv.symm ((emptyFixedIso data wf noEmpty).edgeEquiv edge) =
      (generalCutOutputEdgeEquiv data wf ∅ false edge).val := by
  change (emptyWholeIso data wf).edgeEquiv.symm
    ((emptyWholeIso data wf).edgeEquiv
      ((generalCutOutputRealization data wf ∅ false).edgeEquiv.symm edge).val) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The bijective line map is the previously proved old-owner reader. -/
theorem emptyFixedIso_line (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (line : (generalCutOutputData data wf ∅ false).incidence.Line) :
    (emptyFixedIso data wf noEmpty).lineEquiv line =
      outputOldLine data wf ∅ false line := rfl

/-- Existing STAR and fixed-end coordinates keep their original roles. -/
theorem emptyFixedIso_edge_roles (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (edge : (generalCutOutputData data wf ∅ false).incidence.Edge) :
    ((emptyFixedIso data wf noEmpty).edgeEquiv edge ∈ data.incidence.starEdges ↔
      edge ∈ (generalCutOutputData data wf ∅ false).incidence.starEdges) ∧
    ((emptyFixedIso data wf noEmpty).edgeEquiv edge ∈ data.incidence.fixedEndEdges ↔
      edge ∈ (generalCutOutputData data wf ∅ false).incidence.fixedEndEdges) := by
  simp [RawIncidence.mem_starEdges, RawIncidence.mem_fixedEndEdges,
    (emptyFixedIso data wf noEmpty).edgeForm_map]

private def emptyFixedAtomEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf ∅ false).incidence.Atom ≃ data.incidence.Atom :=
  (generalCutOutputAtomEquiv data wf ∅ false).trans (Equiv.subtypeUnivEquiv (by simp))

theorem emptyFixed_atomCount (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf ∅ false).incidence.atomCount = data.incidence.atomCount := by
  simpa only [Identity.card] using Fintype.card_congr (emptyFixedAtomEquiv data wf)

/-- The existing output schedule with the SAME original ranks. -/
def emptyFixedSchedule (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) :
    (generalCutOutputData data wf ∅ false).incidence.Definition73AtomLinearization :=
  generalCutOutputSchedule data wf ∅ false (originalRankWholeCutSchedule data wf ∅ schedule)

private theorem emptyFixedSchedule_originalIndex
    (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (position : Fin (generalCutOutputData data wf ∅ false).incidence.atomCount) :
    (schedule.indexOf (generalCutOutputAtomEquiv data wf ∅ false
      ((emptyFixedSchedule data wf schedule).atomAt position)).val).val = position.val := by
  let enumerated := ((emptyFixedSchedule data wf schedule).atomAt.trans
    (emptyFixedAtomEquiv data wf)).trans schedule.atomAt.symm
  have increasing : StrictMono enumerated := by
    intro first second before
    have ordered := generalCutOutputSchedule_rank_strictMono data wf ∅ false
      (originalRankWholeCutSchedule data wf ∅ schedule) before
    change ((schedule.indexOf (generalCutOutputAtomEquiv data wf ∅ false
      ((emptyFixedSchedule data wf schedule).atomAt first)).val).val : ℝ) <
      ((schedule.indexOf (generalCutOutputAtomEquiv data wf ∅ false
        ((emptyFixedSchedule data wf schedule).atomAt second)).val).val : ℝ) at ordered
    change (schedule.indexOf (generalCutOutputAtomEquiv data wf ∅ false
      ((emptyFixedSchedule data wf schedule).atomAt first)).val).val <
      (schedule.indexOf (generalCutOutputAtomEquiv data wf ∅ false
        ((emptyFixedSchedule data wf schedule).atomAt second)).val).val
    exact_mod_cast ordered
  let ordered : Fin (generalCutOutputData data wf ∅ false).incidence.atomCount ≃o
      Fin data.incidence.atomCount :=
    { toEquiv := enumerated, map_rel_iff' := increasing.le_iff_le }
  have same : ordered = Fin.castOrderIso (emptyFixed_atomCount data wf) := Subsingleton.elim _ _
  exact congrArg (fun equiv => (equiv position).val) same

/-- All original atoms occur at the SAME numerical indices in the actual
fixed-output schedule, including when the atom carrier is empty. -/
theorem emptyFixedSchedule_originalAtom
    (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (position : Fin (generalCutOutputData data wf ∅ false).incidence.atomCount) :
    (generalCutOutputAtomEquiv data wf ∅ false
      ((emptyFixedSchedule data wf schedule).atomAt position)).val =
        schedule.atomAt (Fin.cast (emptyFixed_atomCount data wf) position) := by
  apply schedule.indexOf_injective
  apply Fin.ext
  rw [schedule.indexOf_atomAt]
  exact emptyFixedSchedule_originalIndex data wf schedule position

/-- The existing original-to-whole and whole-to-output presentation
constructors retain all four ordered ports. -/
def emptyFixedPresentations (data : MoleculeData) (wf : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    (generalCutOutputData data wf ∅ false).incidence.Definition73AtomBranchPresentationFamily :=
  generalCutOutputBranchPresentationFamily data wf ∅ false
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic ∅
      presentations)

/-- All four ordered ports of that existing family are retained literally
under the incidence isomorphism. -/
theorem emptyFixedPresentations_ports
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (generalCutOutputData data wf ∅ false).incidence.Atom) :
    let target := emptyFixedPresentations data wf presentations atom
    let original := presentations ((emptyFixedIso data wf noEmpty).atomEquiv atom)
    (emptyFixedIso data wf noEmpty).portEquiv target.bottomFirst = original.bottomFirst ∧
      (emptyFixedIso data wf noEmpty).portEquiv target.bottomSecond = original.bottomSecond ∧
      (emptyFixedIso data wf noEmpty).portEquiv target.topFirst = original.topFirst ∧
      (emptyFixedIso data wf noEmpty).portEquiv target.topSecond = original.topSecond := by
  exact (generalCutOutputRealization data wf ∅ false).targetAtomBranchPresentation_source_direct
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic ∅
      presentations (generalCutOutputAtomEquiv data wf ∅ false atom).val)

/-- Exact ordered-owner premise for backward-prefix restriction, with no
new schedule, presentation, owner-alignment or source-measure assumption. -/
theorem emptyFixed_prefix_owners
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (position : Fin (generalCutOutputData data wf ∅ false).incidence.atomCount) :
    let owners := actualBottomOwnerPair (emptyFixedSchedule data wf schedule)
      (emptyFixedPresentations data wf presentations) position
    ((emptyFixedIso data wf noEmpty).lineEquiv owners.1,
      (emptyFixedIso data wf noEmpty).lineEquiv owners.2) =
      actualBottomOwnerPair schedule presentations
        (Fin.cast (emptyFixed_atomCount data wf) position) := by
  have owners := outputOldLine_originalPresentation_bottomOwners data wf ∅ false
    presentations ((emptyFixedSchedule data wf schedule).atomAt position)
  dsimp only at owners
  rw [emptyFixedSchedule_originalAtom data wf schedule] at owners
  simpa only [emptyFixedIso_line, emptyFixedPresentations, actualBottomOwnerPair] using owners

/-- Exact atom-kind premise at the SAME full-length original index. -/
theorem emptyFixed_prefix_kind
    (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (position : Fin (generalCutOutputData data wf ∅ false).incidence.atomCount) :
    data.incidence.atomKind (schedule.atomAt (Fin.cast (emptyFixed_atomCount data wf) position)) =
      (generalCutOutputData data wf ∅ false).incidence.atomKind
        ((emptyFixedSchedule data wf schedule).atomAt position) := by
  rw [generalCutOutput_atomKind]
  change data.incidence.atomKind (schedule.atomAt (Fin.cast (emptyFixed_atomCount data wf) position)) =
    data.incidence.atomKind (generalCutOutputAtomEquiv data wf ∅ false
      ((emptyFixedSchedule data wf schedule).atomAt position)).val
  rw [emptyFixedSchedule_originalAtom data wf schedule]

/-- For the actual normal-C fixed child, the geometric no-empty premise is
already proved by its actual cut allocation; it is not a new consumer input. -/
def actualNormalFixed_emptyFixedIso (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) :
    RawIncidenceIso
      (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) false)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false) ∅ false).incidence
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence :=
  emptyFixedIso (generalCutOutputData data wf (Finset.univ.erase site) false)
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
    (ActualNormalCNativeState.fixed_noEmpty data wf site)

end

end Boltzmann.Molecule.ActualEmptyFixedOutputEquiv
