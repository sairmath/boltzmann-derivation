module

public import Boltzmann.Molecule.Definition83AffectedSegmentPorts
public import Boltzmann.Molecule.Definition812OriginalCutArity

/-!
# Raw general-cut incidence on the exact original source ports

Only original bonds in mixed maximal ov-segments are replaced. All other
original edges, including inherited nonbond ends in affected segments and
empty ends, retain their own explicit identities. Each replaced block uses
the independently constructed local cut incidence and its derived forms.
Finite naming enumerates this actual disjoint edge carrier.

Atoms, ports, local sides, atom kinds, and link identities remain literally
those of the original molecule. The intermediate line labels are original
line owners; each original port retains its old line owner. Their fibers
may be disconnected, so this raw object is NOT asserted line-path well
formed or a complete molecule. Actual serial-component relining, global
edge arities, layers and link endpoint transport remain separate work.

The new incidence is not the bond-to-nonfixed-output phase labeling. No
commuting square between these different maps, singular-operator identity,
or pointwise inherited-O-end agreement with a different canonical simple
pair convention is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRaw

open AffectedSegmentPorts OriginalCutIncidence OriginalCutArity

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- Precisely those original edges which are replaced by a local cut block. -/
def OriginalEdgeAffected (edge : M.Edge) : Prop :=
  M.edgeForm edge = .bond ∧
    OriginalClassAffected hpath selection (M.maximalOvSegmentOf edge)

/-- Unaffected bonds and ALL original nonbond ends retain their identities. -/
abbrev UntouchedOriginalEdge := {edge : M.Edge // ¬ OriginalEdgeAffected hpath selection edge}

/-- The independent local target edge type, with all selection and carrier
premises supplied by the proved mixed original maximal class. -/
abbrev AffectedClassCutEdge (edgeClass : AffectedOriginalClass hpath selection) :=
  OriginalBondCutEdge hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
    selection (affectedClass_selected_nonempty hpath selection edgeClass)

/-- The actual global edge carrier: unchanged originals plus disjoint
affected-class target blocks. Shared atoms cause no duplicated ports. -/
abbrev GeneralCutEdgeCarrier :=
  UntouchedOriginalEdge hpath selection ⊕
    (Σ edgeClass : AffectedOriginalClass hpath selection,
      AffectedClassCutEdge hpath hacyclic selection edgeClass)

/-- Local new incidence on the same original bond ports of this class. -/
def affectedClassPortEdge (edgeClass : AffectedOriginalClass hpath selection)
    (port : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val)) :
    AffectedClassCutEdge hpath hacyclic selection edgeClass :=
  originalBondCutPortEdge hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
    selection (affectedClass_selected_nonempty hpath selection edgeClass) port

/-- Map the already proved exact original-port partition to new edge labels. -/
def generalCutPortBlockTarget :
    OriginalPortDecomposition hpath selection → GeneralCutEdgeCarrier hpath hacyclic selection
  | Sum.inl port => Sum.inl ⟨M.portEdge port.val, port.property⟩
  | Sum.inr block => Sum.inr ⟨block.1, affectedClassPortEdge hpath hacyclic selection block.1 block.2⟩

/-- The new edge at every LITERAL original port, using the proved source
partition rather than assuming a cover by local port blocks. -/
def generalCutPortTarget (port : M.Port) : GeneralCutEdgeCarrier hpath hacyclic selection :=
  generalCutPortBlockTarget hpath hacyclic selection (originalPortEncode hpath selection port)

/-- Original edge forms are retained; replacement forms are the already
derived local cut forms, never an assumed output well-formedness field. -/
def generalCutCarrierEdgeForm : GeneralCutEdgeCarrier hpath hacyclic selection → EdgeForm
  | Sum.inl edge => M.edgeForm edge.val
  | Sum.inr block => originalBondCutEdgeForm hpath hacyclic
      (canonicalOriginalSegment hpath block.1.val)
      (canonicalOriginalSegment_isMaximal hpath block.1.val)
      (affectedClass_atoms_nonempty hpath selection block.1)
      selection (affectedClass_selected_nonempty hpath selection block.1) block.2

/-- Preliminary source line ownership. It is not a connected-fiber claim. -/
def generalCutCarrierOldLine : GeneralCutEdgeCarrier hpath hacyclic selection → M.Line
  | Sum.inl edge => M.lineOfEdge edge.val
  | Sum.inr block => M.lineOfEdge (canonicalOriginalSegment hpath block.1.val).firstEdge

/-- Finite naming of the ACTUAL target edge carrier, with its inverse kept
explicit. No unrelated same-cardinality edge carrier is substituted. -/
def generalCutEdgeNaming :
    GeneralCutEdgeCarrier hpath hacyclic selection ≃
      EdgeId (Nat.card (GeneralCutEdgeCarrier hpath hacyclic selection)) := by
  classical
  exact (Finite.equivFin (GeneralCutEdgeCarrier hpath hacyclic selection)).trans
    Identity.equivFin.symm

/-- The complete raw incidence fields of the general cut, before actual
serial-component relining and without any claimed well-formedness certificate. -/
def generalCutRaw : RawIncidence where
  atomCount := M.atomCount
  edgeCount := Nat.card (GeneralCutEdgeCarrier hpath hacyclic selection)
  portCount := M.portCount
  lineCount := M.lineCount
  linkCount := M.linkCount
  atomKind := M.atomKind
  edgeForm edge := generalCutCarrierEdgeForm hpath hacyclic selection
    ((generalCutEdgeNaming hpath hacyclic selection).symm edge)
  portEdge port := generalCutEdgeNaming hpath hacyclic selection
    (generalCutPortTarget hpath hacyclic selection port)
  portAtom := M.portAtom
  portSide := M.portSide
  lineOfEdge edge := generalCutCarrierOldLine hpath hacyclic selection
    ((generalCutEdgeNaming hpath hacyclic selection).symm edge)

/-- Decode every named target edge to its actual original or local-block identity. -/
def generalCutEdgeEquiv :
    (generalCutRaw hpath hacyclic selection).Edge ≃ GeneralCutEdgeCarrier hpath hacyclic selection :=
  (generalCutEdgeNaming hpath hacyclic selection).symm

theorem generalCutRaw_atomKind (atom : M.Atom) :
    (generalCutRaw hpath hacyclic selection).atomKind atom = M.atomKind atom := rfl

theorem generalCutRaw_portAtom (port : M.Port) :
    (generalCutRaw hpath hacyclic selection).portAtom port = M.portAtom port := rfl

theorem generalCutRaw_portSide (port : M.Port) :
    (generalCutRaw hpath hacyclic selection).portSide port = M.portSide port := rfl

theorem generalCutRaw_linkCount :
    (generalCutRaw hpath hacyclic selection).linkCount = M.linkCount := rfl

/-- The named incidence decodes to exactly the constructed source-port target. -/
theorem generalCutRaw_portEdge_decode (port : M.Port) :
    generalCutEdgeEquiv hpath hacyclic selection
      ((generalCutRaw hpath hacyclic selection).portEdge port) =
        generalCutPortTarget hpath hacyclic selection port :=
  (generalCutEdgeNaming hpath hacyclic selection).symm_apply_apply _

theorem generalCutRaw_edgeForm_named (edge : GeneralCutEdgeCarrier hpath hacyclic selection) :
    (generalCutRaw hpath hacyclic selection).edgeForm
      (generalCutEdgeNaming hpath hacyclic selection edge) =
        generalCutCarrierEdgeForm hpath hacyclic selection edge := by
  change generalCutCarrierEdgeForm hpath hacyclic selection
    ((generalCutEdgeNaming hpath hacyclic selection).symm
      (generalCutEdgeNaming hpath hacyclic selection edge)) = _
  rw [Equiv.symm_apply_apply]

theorem generalCutRaw_lineOfEdge_named (edge : GeneralCutEdgeCarrier hpath hacyclic selection) :
    (generalCutRaw hpath hacyclic selection).lineOfEdge
      (generalCutEdgeNaming hpath hacyclic selection edge) =
        generalCutCarrierOldLine hpath hacyclic selection edge := by
  change generalCutCarrierOldLine hpath hacyclic selection
    ((generalCutEdgeNaming hpath hacyclic selection).symm
      (generalCutEdgeNaming hpath hacyclic selection edge)) = _
  rw [Equiv.symm_apply_apply]

/-- On every untouched port, the same literal original edge is retained. -/
theorem generalCutRaw_portEdge_untouched (port : M.Port)
    (untouched : ¬ OriginalPortAffected hpath selection port) :
    (generalCutRaw hpath hacyclic selection).portEdge port =
      generalCutEdgeNaming hpath hacyclic selection (Sum.inl ⟨M.portEdge port, untouched⟩) := by
  classical
  change generalCutEdgeNaming hpath hacyclic selection
    (generalCutPortTarget hpath hacyclic selection port) = _
  simp only [generalCutPortTarget, originalPortEncode, dite_eq_right untouched, generalCutPortBlockTarget]

/-- Each affected source block is routed to exactly its derived local incidence. -/
theorem generalCutRaw_portEdge_affected (block : AffectedOriginalPortBlocks hpath selection) :
    (generalCutRaw hpath hacyclic selection).portEdge block.2.val =
      generalCutEdgeNaming hpath hacyclic selection
        (Sum.inr ⟨block.1, affectedClassPortEdge hpath hacyclic selection block.1 block.2⟩) := by
  have classification := originalPortEncode_decode hpath selection (Sum.inr block)
  change originalPortEncode hpath selection block.2.val = Sum.inr block at classification
  change generalCutEdgeNaming hpath hacyclic selection
    (generalCutPortBlockTarget hpath hacyclic selection
      (originalPortEncode hpath selection block.2.val)) = _
  rw [classification]
  rfl

private theorem generalCutPortBlockTarget_oldLine
    (entry : OriginalPortDecomposition hpath selection) :
    generalCutCarrierOldLine hpath hacyclic selection
      (generalCutPortBlockTarget hpath hacyclic selection entry) =
        M.lineOfEdge (M.portEdge (originalPortDecode hpath selection entry)) := by
  rcases entry with untouched | block
  · rfl
  · obtain ⟨bond, edgeEq⟩ := block.2.property
    change M.lineOfEdge (canonicalOriginalSegment hpath block.1.val).firstEdge =
      M.lineOfEdge (M.portEdge block.2.val)
    rw [edgeEq]
    exact ((canonicalOriginalSegment hpath block.1.val).lineOfEdge_eq_firstEdge_of_mem
      ((mem_bondsInSegment (canonicalOriginalSegment hpath block.1.val) bond.val).mp
        bond.property)).symm

/-- Although edge incidences change, each original port still belongs to
its original preliminary line label. New connected lines are not yet claimed. -/
theorem generalCutRaw_port_oldLine (port : M.Port) :
    (generalCutRaw hpath hacyclic selection).lineOfEdge
      ((generalCutRaw hpath hacyclic selection).portEdge port) =
        M.lineOfEdge (M.portEdge port) := by
  change (generalCutRaw hpath hacyclic selection).lineOfEdge
    (generalCutEdgeNaming hpath hacyclic selection (generalCutPortTarget hpath hacyclic selection port)) = _
  rw [generalCutRaw_lineOfEdge_named]
  change generalCutCarrierOldLine hpath hacyclic selection
    (generalCutPortTarget hpath hacyclic selection port) = M.lineOfEdge (M.portEdge port)
  have owner := generalCutPortBlockTarget_oldLine hpath hacyclic selection
    (originalPortEncode hpath selection port)
  simpa only [generalCutPortTarget, originalPortDecode_encode] using owner

/-- Every unchanged original edge keeps its exact original form. -/
theorem generalCutRaw_untouched_edgeForm (edge : UntouchedOriginalEdge hpath selection) :
    (generalCutRaw hpath hacyclic selection).edgeForm
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inl edge)) = M.edgeForm edge.val := by
  rw [generalCutRaw_edgeForm_named]
  rfl

/-- Every unchanged original edge keeps its exact preliminary original line owner. -/
theorem generalCutRaw_untouched_lineOfEdge (edge : UntouchedOriginalEdge hpath selection) :
    (generalCutRaw hpath hacyclic selection).lineOfEdge
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inl edge)) = M.lineOfEdge edge.val := by
  rw [generalCutRaw_lineOfEdge_named]
  rfl

/-- Inherited nonbond ends remain the SAME original edge at every incident
port, even inside an affected maximal ov-segment. -/
theorem generalCutRaw_inherited_portEdge (port : M.Port)
    (nonbond : M.edgeForm (M.portEdge port) ≠ .bond) :
    (generalCutRaw hpath hacyclic selection).portEdge port =
      generalCutEdgeNaming hpath hacyclic selection
        (Sum.inl ⟨M.portEdge port, fun affected => nonbond affected.1⟩) :=
  generalCutRaw_portEdge_untouched hpath hacyclic selection port
    (fun affected => nonbond affected.1)

/-- Inherited-end form preservation is literal, including fixed/free status. -/
theorem generalCutRaw_inherited_portForm (port : M.Port)
    (nonbond : M.edgeForm (M.portEdge port) ≠ .bond) :
    (generalCutRaw hpath hacyclic selection).edgeForm
      ((generalCutRaw hpath hacyclic selection).portEdge port) = M.edgeForm (M.portEdge port) := by
  rw [generalCutRaw_inherited_portEdge hpath hacyclic selection port nonbond,
    generalCutRaw_untouched_edgeForm]

/-- An untouched edge has exactly its original source-port fiber; local
replacement blocks cannot acquire an incidence on its disjoint identity. -/
theorem generalCutRaw_untouched_fiber (edge : UntouchedOriginalEdge hpath selection)
    (port : M.Port) :
    (generalCutRaw hpath hacyclic selection).portEdge port =
        generalCutEdgeNaming hpath hacyclic selection (Sum.inl edge) ↔
      M.portEdge port = edge.val := by
  classical
  constructor
  · intro incident
    have decoded := congrArg (generalCutEdgeNaming hpath hacyclic selection).symm incident
    change (generalCutEdgeNaming hpath hacyclic selection).symm
      (generalCutEdgeNaming hpath hacyclic selection (generalCutPortTarget hpath hacyclic selection port)) =
        (generalCutEdgeNaming hpath hacyclic selection).symm
          (generalCutEdgeNaming hpath hacyclic selection (Sum.inl edge)) at decoded
    simp only [Equiv.symm_apply_apply] at decoded
    unfold generalCutPortTarget originalPortEncode at decoded
    split_ifs at decoded with affected
    · change Sum.inr _ = Sum.inl edge at decoded
      cases decoded
    · change Sum.inl (⟨M.portEdge port, affected⟩ : UntouchedOriginalEdge hpath selection) =
        Sum.inl edge at decoded
      exact congrArg Subtype.val (Sum.inl.inj decoded)
  · intro edgeEq
    have untouched : ¬ OriginalPortAffected hpath selection port := by
      intro affected
      apply edge.property
      change M.edgeForm edge.val = .bond ∧
        OriginalClassAffected hpath selection (M.maximalOvSegmentOf edge.val)
      change M.edgeForm (M.portEdge port) = .bond ∧
        OriginalClassAffected hpath selection (M.maximalOvSegmentOf (M.portEdge port)) at affected
      simpa only [edgeEq] using affected
    rw [generalCutRaw_portEdge_untouched hpath hacyclic selection port untouched]
    apply congrArg (generalCutEdgeNaming hpath hacyclic selection)
    apply congrArg Sum.inl
    exact Subtype.ext edgeEq

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRaw
