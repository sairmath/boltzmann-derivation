module

public import Boltzmann.Molecule.ActualTerminalOriginalForms
public import Boltzmann.Molecule.ActualTerminalCutClass
public import Boltzmann.Molecule.ActualNestedConsumedMask

/-!
# A specified copied boundary belongs to an actually split original class

The terminal native copy factor needs the SAME original split-class carrier,
not merely an unspecified earlier coordinate. Reflect incident atoms through
the actual cut and all terminal embeddings. The two nonempty ends of each
creation event lie in strictly ordered terminals; their original atoms prove
that this very original class is split. No split/alignment premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCreatedClassSplit

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalClassReflection ActualTerminalAllEdgeOrigin ActualTerminalOriginalForms
open ActualTerminalAtomPartition ActualCreatedEventOrigin ActualTerminalStarOrigin
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualComponentCarrierPartition

noncomputable section

theorem cut_segmentAtoms_reflect {M : RawIncidence}
    (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic) (selection : Finset M.Atom)
    (edge : (generalCutIncidence hp ha selection).Edge) (atom : M.Atom)
    (member : atom ∈ (generalCutIncidence hp ha selection).segmentAtoms edge) :
    atom ∈ M.segmentAtoms (ActualCutClassReflection.originalEdge hp ha selection edge) := by
  obtain ⟨port, atAtom, same⟩ :=
    ((generalCutIncidence hp ha selection).mem_segmentAtoms edge atom).mp member
  apply (M.mem_segmentAtoms _ atom).mpr
  refine ⟨port, atAtom, ?_⟩
  apply (M.maximalOvSegmentEdges_eq_iff _ _).mp
  exact congrArg Subtype.val
    ((ActualCutClassReflection.originalEdge_class hp ha selection edge).trans
      ((ActualCutClassReflection.originalClass_eq_of_same hp ha selection same).trans
        (ActualCutClassReflection.originalClass_port hp ha selection port)))

theorem child_segmentAtoms_reflect (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge)
    (atom : (generalCutOutputData data wf selection side).incidence.Atom)
    (member : atom ∈ (generalCutOutputData data wf selection side).incidence.segmentAtoms edge) :
    (generalCutOutputAtomEquiv data wf selection side atom).val ∈
      data.incidence.segmentAtoms (childOriginalEdge data wf selection side edge) := by
  exact cut_segmentAtoms_reflect wf.linePathWellFormed wf.parentAcyclic selection
    (generalCutOutputEdgeEquiv data wf selection side edge).val
    (generalCutOutputAtomEquiv data wf selection side atom).val
    ((ActualNestedConsumedMask.restriction_segmentAtoms
      (generalCutOutputRealization data wf selection side) edge atom).mp member)

/-- All terminal incident atoms reflect to the same original class of its
literal edge reader; already affected classes are not excluded. -/
theorem sourceEdge_segmentAtoms {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (edge : (terminalData tree terminal).incidence.Edge)
      (atom : (terminalData tree terminal).incidence.Atom),
      atom ∈ (terminalData tree terminal).incidence.segmentAtoms edge →
        terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ ∈
          data.incidence.segmentAtoms (sourceEdge tree terminal edge) := by
  induction tree with
  | leaf data wf =>
      intro component edge atom member
      exact (ActualNestedConsumedMask.restriction_segmentAtoms
        (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
          wf {component}) edge atom).mp member
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal edge atom member
      cases terminal with
      | inl terminal =>
          exact child_segmentAtoms_reflect data wf selection true
            (sourceEdge free terminal edge) (terminalAtomSigmaEquiv free ⟨terminal, atom⟩)
            (ihFree terminal edge atom member)
      | inr terminal =>
          exact child_segmentAtoms_reflect data wf selection false
            (sourceEdge fixed terminal edge) (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)
            (ihFixed terminal edge atom member)

theorem terminalOriginalEdge_segmentAtoms {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge)
    (atom : (terminalData tree terminal).incidence.Atom)
    (member : atom ∈ (terminalData tree terminal).incidence.segmentAtoms edge) :
    terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ ∈
      data.incidence.segmentAtoms (terminalOriginalEdge tree terminal edge) := by
  rw [terminalOriginalEdge_eq_sourceEdge]
  exact sourceEdge_segmentAtoms tree terminal edge atom member

private theorem canonical_atoms {M : RawIncidence} (hp : M.LinePathWellFormed)
    (edge : M.Edge) :
    M.segmentAtoms (canonicalOriginalSegment hp (M.maximalOvSegmentOf edge)).firstEdge =
      M.segmentAtoms edge := by
  apply M.segmentAtoms_congr
  apply (canonicalOriginalSegment hp (M.maximalOvSegmentOf edge)).sameMaximalOvSegment_firstEdge_of_mem
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact M.mem_maximalOvSegmentOf edge

private theorem exists_incident_nonempty (data : MoleculeData) (wf : data.WellFormed)
    (edge : data.incidence.Edge)
    (form : data.incidence.edgeForm edge = .bond ∨
      ∃ status, data.incidence.edgeForm edge = .nonemptyEnd status) :
    ∃ atom, atom ∈ data.incidence.segmentAtoms edge := by
  have hasPort : ∃ port, data.incidence.portEdge port = edge := by
    rcases form with bond | ⟨status, endForm⟩
    · exact ⟨wf.linePathWellFormed.bondOrientation.portOnSide ⟨edge, bond⟩ .bottom,
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide ⟨edge, bond⟩ .bottom⟩
    · obtain ⟨port, member⟩ := Finset.card_pos.mp
        (show 0 < (data.incidence.portsOfEdge edge).card by
          rw [wf.nonemptyEndsHaveOnePort edge status endForm]; omega)
      exact ⟨port, (data.incidence.mem_portsOfEdge edge port).mp member⟩
  obtain ⟨port, reads⟩ := hasPort
  refine ⟨data.incidence.portAtom port, (data.incidence.mem_segmentAtoms _ _).mpr
    ⟨port, rfl, ?_⟩⟩
  rw [reads]
  exact Relation.ReflTransGen.refl

/-- The class of THIS actual copied fixed boundary is split by THIS tree.
Strict creation order supplies different terminal owners, not a cardinality
or abstract source-support assumption. -/
theorem createdEvent_originalClassSplit {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (event : CreatedEvent tree) :
    OriginalClassSplit tree (data.incidence.maximalOvSegmentOf
      (terminalStarSigmaEquiv tree (createdStarLocation tree event)).val) := by
  have creation := createdEvent_earlier tree event
  obtain ⟨first, firstIncident⟩ := exists_incident_nonempty
    (terminalData tree (createdStarLocation tree event).1)
    (terminalWellFormed tree (createdStarLocation tree event).1)
    (createdStarLocation tree event).2.val
    (creation.2.1.imp id (fun free => ⟨.free, free⟩))
  obtain ⟨second, secondIncident⟩ := exists_incident_nonempty
    (terminalData tree (createdFixedLocation tree event).1)
    (terminalWellFormed tree (createdFixedLocation tree event).1)
    (createdFixedLocation tree event).2.val
    (Or.inr ⟨.fixed,
      ((terminalData tree (createdFixedLocation tree event).1).incidence.mem_fixedEndEdges _).mp
        (createdFixedLocation tree event).2.property⟩)
  have firstOriginal := terminalOriginalEdge_segmentAtoms tree
    (createdStarLocation tree event).1 (createdStarLocation tree event).2.val
    first firstIncident
  have secondOriginal := terminalOriginalEdge_segmentAtoms tree
    (createdFixedLocation tree event).1 (createdFixedLocation tree event).2.val
    second secondIncident
  rw [terminalOriginalEdge_star] at firstOriginal
  rw [createdEvent_originalEdge] at secondOriginal
  unfold OriginalClassSplit
  rw [canonical_atoms]
  refine ⟨terminalAtomSigmaEquiv tree ⟨(createdStarLocation tree event).1, first⟩,
    firstOriginal, terminalAtomSigmaEquiv tree ⟨(createdFixedLocation tree event).1, second⟩,
    secondOriginal, ?_⟩
  rw [terminalOfOriginalAtom_sigma, terminalOfOriginalAtom_sigma]
  intro equal
  have impossible := creation.1
  rw [equal] at impossible
  exact (lt_irrefl _ impossible)

/-- The exact original split class required by the native copy factor. -/
def createdOriginalClass {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (event : CreatedEvent tree) : OriginalSplitClass tree :=
  ⟨data.incidence.maximalOvSegmentOf
    (terminalStarSigmaEquiv tree (createdStarLocation tree event)).val,
    createdEvent_originalClassSplit tree event⟩

end

end Boltzmann.Molecule.ActualCreatedClassSplit
