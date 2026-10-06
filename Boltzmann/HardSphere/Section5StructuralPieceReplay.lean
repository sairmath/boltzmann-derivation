module

public import Boltzmann.HardSphere.Section5CausalReplayAtomLineTransport
public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.HardSphere.Equation588CandidateAtomLayerEquiv
public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv
public import Boltzmann.HardSphere.Equation588CandidateSourceEdgeNodup
public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification

/-!
# Actual native-cut and source-piece replay correspondence

The structural splice includes an exceptional terminal without imposing
regular qualification on that terminal. The actual source/cut atom, port
and complete line bijections recover parent order and physical incidence.
Consumed fixed/free end statuses are not equated. The private carrier
proofs below are the existing cut-recovery constructions generalized only
to the structural engine already used by the splice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5PieceReplay
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

private theorem cutPortEdge_naming_eq_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (first second : data.LayerPort layer) :
    (data.layerCutRawIncidence h layer linkCount).portEdge
        (data.layerCutPortEquivIdentity layer first) =
      (data.layerCutRawIncidence h layer linkCount).portEdge
        (data.layerCutPortEquivIdentity layer second) ↔
      data.incidence.portEdge first.1 = data.incidence.portEdge second.1 := by
  rw [data.layerCutRawIncidence_portEdge_naming,
    data.layerCutRawIncidence_portEdge_naming]
  erw [(data.layerCutEdgeEquivIdentity layer).injective.eq_iff]
  change Sum.inl _ = Sum.inl _ ↔ _
  rw [Sum.inl.injEq, Subtype.ext_iff]
variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Section15StructuralSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

/-- The complete actual cut atom carrier decodes to the selected piece. -/
private def equation588CandidateLayerCutAtomEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Atom ≃
        (sequence.pieces piece).1.data.incidence.Atom :=
  ((equation588CandidateMoleculeData sequence).layerCutAtomEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PieceAtomEquivCandidateAtomsAt sequence piece).symm

/-- The inverse preserves the literal fixed names of both constructions. -/
private theorem equation588CandidateLayerCutAtomEquiv_symm
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588CandidateLayerCutAtomEquiv sequence piece).symm atom =
      (equation588CandidateMoleculeData sequence).layerCutAtomEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PieceAtomEquivCandidateAtomsAt sequence piece atom) := rfl

/-- Atom kind commutes through the complete actual cut atom equivalence. -/
private theorem equation588CandidateLayerCutAtomEquiv_kind
    (atom : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Atom) :
    (sequence.pieces piece).1.data.incidence.atomKind
        (equation588CandidateLayerCutAtomEquiv sequence piece atom) =
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.atomKind atom := by
  obtain ⟨sourceAtom, rfl⟩ :=
    (equation588CandidateLayerCutAtomEquiv sequence piece).symm.surjective atom
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutAtomEquiv_symm]
  change _ = ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).atomKind _
  rw [MoleculeData.layerCutRawIncidence_atomKind_naming]
  change _ = (equation588CandidateRawIncidence sequence).atomKind
    (equation588TaggedAtomEquivIdentity sequence ⟨piece, sourceAtom⟩)
  rw [equation588CandidateRawIncidence_atomKind_naming]
  rfl

/-- Restricting the full tagged-port carrier retains exactly all ports
whose actual candidate atom lies in the selected physical layer. -/
private def equation588PiecePortEquivCandidateLayerPort :
    (sequence.pieces piece).1.data.incidence.Port ≃
      (equation588CandidateMoleculeData sequence).LayerPort
        (equation588CandidatePieceLayer piece) :=
  Equiv.ofBijective
    (fun port => ⟨equation588TaggedPortEquivIdentity sequence ⟨piece, port⟩, by
      change (equation588CandidateLayerData sequence).atomLayer
        ((equation588CandidateRawIncidence sequence).portAtom _) = _
      rw [equation588CandidateRawIncidence_portAtom_naming,
        equation588CandidateAtomLayer_tagged]
      rfl⟩)
    ⟨by
      intro first second equal
      have taggedEqual : (⟨piece, first⟩ : Equation588TaggedPort sequence) =
          ⟨piece, second⟩ :=
        (equation588TaggedPortEquivIdentity sequence).injective
          (congrArg Subtype.val equal)
      simpa using taggedEqual,
    by
      intro target
      let tagged := (equation588TaggedPortEquivIdentity sequence).symm target.1
      have rawName : equation588TaggedPortEquivIdentity sequence tagged = target.1 :=
        (equation588TaggedPortEquivIdentity sequence).apply_symm_apply target.1
      have layerName : (equation588CandidateLayerData sequence).atomLayer
          ((equation588CandidateRawIncidence sequence).portAtom
            (equation588TaggedPortEquivIdentity sequence tagged)) =
          equation588CandidatePieceLayer piece := by
        rw [rawName]
        exact target.2
      rcases tagged with ⟨taggedPiece, taggedPort⟩
      rw [equation588CandidateRawIncidence_portAtom_naming,
        equation588CandidateAtomLayer_tagged] at layerName
      have taggedPieceEq : taggedPiece = piece :=
        Subtype.ext (congrArg Subtype.val layerName)
      subst taggedPiece
      exact ⟨taggedPort, Subtype.ext rawName⟩⟩

/-- The restricted port equivalence retains its entire tagged raw identity. -/
private theorem equation588PiecePortEquivCandidateLayerPort_val
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588PiecePortEquivCandidateLayerPort sequence piece port).1 =
      equation588TaggedPortEquivIdentity sequence ⟨piece, port⟩ := rfl

/-- The restricted candidate atom of a source port is the exact source
atom image, including the complete layer-membership subtype. -/
private theorem equation588PiecePortEquivCandidateLayerPort_atom
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateMoleculeData sequence).layerPortAtom
        (equation588CandidatePieceLayer piece)
        (equation588PiecePortEquivCandidateLayerPort sequence piece port) =
      equation588PieceAtomEquivCandidateAtomsAt sequence piece
        ((sequence.pieces piece).1.data.incidence.portAtom port) := by
  apply Subtype.ext
  change (equation588CandidateRawIncidence sequence).portAtom
      (equation588TaggedPortEquivIdentity sequence ⟨piece, port⟩) = _
  rw [equation588CandidateRawIncidence_portAtom_naming]
  rfl

/-- The complete actual cut port carrier decodes to the selected piece. -/
private def equation588CandidateLayerCutPortEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port ≃
        (sequence.pieces piece).1.data.incidence.Port :=
  ((equation588CandidateMoleculeData sequence).layerCutPortEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PiecePortEquivCandidateLayerPort sequence piece).symm

/-- The inverse port map keeps the exact candidate and actual-cut names. -/
private theorem equation588CandidateLayerCutPortEquiv_symm
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateLayerCutPortEquiv sequence piece).symm port =
      (equation588CandidateMoleculeData sequence).layerCutPortEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PiecePortEquivCandidateLayerPort sequence piece port) := rfl

/-- Every actual cut port retains its source piece's top/bottom side. -/
private theorem equation588CandidateLayerCutPortEquiv_side
    (port : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    (sequence.pieces piece).1.data.incidence.portSide
        (equation588CandidateLayerCutPortEquiv sequence piece port) =
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.portSide port := by
  obtain ⟨sourcePort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutPortEquiv_symm]
  change _ = ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).portSide _
  rw [MoleculeData.layerCutRawIncidence_portSide_naming]
  change _ = (equation588CandidateRawIncidence sequence).portSide
    (equation588TaggedPortEquivIdentity sequence ⟨piece, sourcePort⟩)
  rw [equation588CandidateRawIncidence_portSide_naming]
  rfl

/-- The full port-to-atom square commutes, not merely its cardinalities. -/
private theorem equation588CandidateLayerCutPortEquiv_atom
    (port : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    (sequence.pieces piece).1.data.incidence.portAtom
        (equation588CandidateLayerCutPortEquiv sequence piece port) =
      equation588CandidateLayerCutAtomEquiv sequence piece
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence.portAtom port) := by
  obtain ⟨sourcePort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutPortEquiv_symm]
  change _ = equation588CandidateLayerCutAtomEquiv sequence piece
    (((equation588CandidateMoleculeData sequence).layerCutRawIncidence
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)
      ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
        (equation588CandidatePieceLayer piece))).portAtom _)
  rw [MoleculeData.layerCutRawIncidence_portAtom_naming,
    equation588PiecePortEquivCandidateLayerPort_atom]
  change _ = equation588CandidateLayerCutAtomEquiv sequence piece
    ((equation588CandidateLayerCutAtomEquiv sequence piece).symm _)
  rw [Equiv.apply_symm_apply]

/-- The complete actual cut line carrier recovers every source-piece line,
including the lines whose selected occurrence has no atom. -/
private def equation588CandidateLayerCutLineEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line ≃
        (sequence.pieces piece).1.data.incidence.Line :=
  ((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm

/-- The inverse line map keeps the exact fixed-piece quotient-line name. -/
private theorem equation588CandidateLayerCutLineEquiv_symm
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateLayerCutLineEquiv sequence piece).symm line =
      (equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line) := rfl

private theorem equation588CandidateLayerCut_portEdge_eq_iff
    (first second : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.portEdge first =
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.portEdge second ↔
      (sequence.pieces piece).1.data.incidence.portEdge
        (equation588CandidateLayerCutPortEquiv sequence piece first) =
      (sequence.pieces piece).1.data.incidence.portEdge
        (equation588CandidateLayerCutPortEquiv sequence piece second) := by
  obtain ⟨firstPort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective first
  obtain ⟨secondPort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective second
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    equation588CandidateLayerCutPortEquiv_symm,
    equation588CandidateLayerCutPortEquiv_symm]
  change ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).portEdge _ = _ ↔ _
  erw [cutPortEdge_naming_eq_iff]
  change (equation588CandidateRawIncidence sequence).portEdge
      (equation588CandidateRawPort piece firstPort) =
    (equation588CandidateRawIncidence sequence).portEdge
      (equation588CandidateRawPort piece secondPort) ↔ _
  rw [equation588CandidateRawPort_edge, equation588CandidateRawPort_edge]
  exact equation588CandidateRawPortTargetEdge_eq_iff_localPortEdge_eq piece firstPort secondPort

private theorem equation588CandidateLayerCutPortEquiv_owner
    (port : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    (sequence.pieces piece).1.data.incidence.lineOfEdge
      ((sequence.pieces piece).1.data.incidence.portEdge
        (equation588CandidateLayerCutPortEquiv sequence piece port)) =
      equation588CandidateLayerCutLineEquiv sequence piece
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence.lineOfEdge
          (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
            (equation588CandidateMoleculeData_wellFormed sequence)
            (equation588CandidatePieceLayer piece)).incidence.portEdge port)) := by
  obtain ⟨sourcePort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutPortEquiv_symm]
  apply (equation588CandidateLayerCutLineEquiv sequence piece).symm.injective
  rw [Equiv.symm_apply_apply, equation588CandidateLayerCutLineEquiv_symm]
  change _ = ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).lineOfEdge
    (((equation588CandidateMoleculeData sequence).layerCutRawIncidence
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)
      ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
        (equation588CandidatePieceLayer piece))).portEdge _)
  rw [MoleculeData.layerCutRawIncidence_portEdge_naming,
    MoleculeData.layerCutRawIncidence_lineOfEdge_naming]
  apply congrArg ((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
    (equation588CandidatePieceLayer piece))
  apply Subtype.ext
  change equation588PieceLineToCandidateRaw sequence piece
    ((sequence.pieces piece).1.data.incidence.lineOfEdge
      ((sequence.pieces piece).1.data.incidence.portEdge sourcePort)) =
      (equation588CandidateRawIncidence sequence).lineOfEdge
        ((equation588CandidateRawIncidence sequence).portEdge
          (equation588CandidateRawPort piece sourcePort))
  rw [equation588CandidateRawPort_edge, equation588CandidateRawPortTargetEdge_owner]
  rfl


private theorem parent_forward {S T : RawIncidence}
    (atoms : S.Atom ≃ T.Atom) (ports : S.Port ≃ T.Port)
    (path : T.LinePathWellFormed)
    (portAtoms : ∀ port, T.portAtom (ports port) = atoms (S.portAtom port))
    (portSides : ∀ port, T.portSide (ports port) = S.portSide port)
    (sameEdges : ∀ first second, S.portEdge first = S.portEdge second ↔
      T.portEdge (ports first) = T.portEdge (ports second))
    {parent child : S.Atom} (relation : S.Parent parent child) :
    T.Parent (atoms parent) (atoms child) := by
  obtain ⟨edge, _form, bottom, top⟩ := relation
  obtain ⟨bottomPort, bottomAtom, bottomSide, bottomEdge⟩ := (S.edgeAtAtomOnSide_iff _ _ _).mp bottom
  obtain ⟨topPort, topAtom, topSide, topEdge⟩ := (S.edgeAtAtomOnSide_iff _ _ _).mp top
  have bottom' : T.EdgeAtAtomOnSide (atoms parent) .bottom (T.portEdge (ports bottomPort)) := by
    apply (T.edgeAtAtomOnSide_iff _ _ _).mpr
    exact ⟨ports bottomPort, (portAtoms bottomPort).trans (congrArg atoms bottomAtom),
      (portSides bottomPort).trans bottomSide, rfl⟩
  have top' : T.EdgeAtAtomOnSide (atoms child) .top (T.portEdge (ports bottomPort)) := by
    apply (T.edgeAtAtomOnSide_iff _ _ _).mpr
    exact ⟨ports topPort, (portAtoms topPort).trans (congrArg atoms topAtom),
      (portSides topPort).trans topSide, ((sameEdges bottomPort topPort).mp (bottomEdge.trans topEdge.symm)).symm⟩
  exact ⟨_, path.edgeForm_eq_bond_of_bottom_top_incidence bottom' top', bottom', top'⟩

private theorem parent_iff {S T : RawIncidence}
    (atoms : S.Atom ≃ T.Atom) (ports : S.Port ≃ T.Port)
    (sourcePath : S.LinePathWellFormed) (targetPath : T.LinePathWellFormed)
    (portAtoms : ∀ port, T.portAtom (ports port) = atoms (S.portAtom port))
    (portSides : ∀ port, T.portSide (ports port) = S.portSide port)
    (sameEdges : ∀ first second, S.portEdge first = S.portEdge second ↔
      T.portEdge (ports first) = T.portEdge (ports second))
    (parent child : S.Atom) :
    T.Parent (atoms parent) (atoms child) ↔ S.Parent parent child := by
  constructor
  · intro relation
    have inverseAtoms (port : T.Port) :
        S.portAtom (ports.symm port) = atoms.symm (T.portAtom port) := by
      apply atoms.injective
      rw [Equiv.apply_symm_apply]
      simpa only [Equiv.apply_symm_apply] using (portAtoms (ports.symm port)).symm
    have inverseSides (port : T.Port) : S.portSide (ports.symm port) = T.portSide port := by
      simpa only [Equiv.apply_symm_apply] using (portSides (ports.symm port)).symm
    have inverseEdges (first second : T.Port) : T.portEdge first = T.portEdge second ↔
        S.portEdge (ports.symm first) = S.portEdge (ports.symm second) := by
      simpa only [Equiv.apply_symm_apply] using (sameEdges (ports.symm first) (ports.symm second)).symm
    have back := parent_forward atoms.symm ports.symm sourcePath inverseAtoms inverseSides inverseEdges relation
    simpa only [Equiv.symm_apply_apply] using back
  · exact parent_forward atoms ports targetPath portAtoms portSides sameEdges

private theorem atomOnLine_iff {S T : RawIncidence}
    (atoms : S.Atom ≃ T.Atom) (ports : S.Port ≃ T.Port) (lines : S.Line ≃ T.Line)
    (portAtoms : ∀ port, T.portAtom (ports port) = atoms (S.portAtom port))
    (owners : ∀ port, T.lineOfEdge (T.portEdge (ports port)) = lines (S.lineOfEdge (S.portEdge port)))
    (atom : S.Atom) (line : S.Line) :
    T.AtomOnLine (atoms atom) (lines line) ↔ S.AtomOnLine atom line := by
  constructor
  · rintro ⟨port, atomEq, ownerEq⟩
    obtain ⟨port, rfl⟩ := ports.surjective port
    refine ⟨port, atoms.injective ?_, lines.injective ?_⟩
    · exact (portAtoms port).symm.trans atomEq
    · exact (owners port).symm.trans ownerEq
  · rintro ⟨port, atomEq, ownerEq⟩
    exact ⟨ports port, (portAtoms port).trans (congrArg atoms atomEq),
      (owners port).trans (congrArg lines ownerEq)⟩

/-- The actual structural source piece and its native cut have the same
selected causal replay after the genuine complete particle reindexing.
This includes exceptional terminals and fixed consumed ends. The conclusion
concerns the causal replay rule; a mixed piece's prescribed flow still
uses its genuine AllO target as required by Definition 3.17. -/
theorem ae_nativeLayer_selectedReplay_eq_sourcePiece
    {d : ℕ} {epsilon : ℝ}
    (cutLabels : NormalizedLineLabeling
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence)
    (sourceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    (hd : 2 ≤ d) (positive : 0 < epsilon) :
    let lines := ((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
      (equation588CandidatePieceLayer piece)).symm.trans
        (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
    let particles := cutLabels.symm.trans (lines.trans sourceLabels)
    ∀ᵐ initial : Configuration d (sequence.pieces piece).1.data.incidence.lineCount ∂volume,
      ∀ time : ℝ≥0, ∀ particle,
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning cutLabels)).trajectory
            (fun p => initial (particles p)) time particle =
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning sourceLabels)).trajectory initial time (particles particle) := by
  let cut := (equation588CandidateMoleculeData sequence).layerCutMoleculeData
    (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece)
  let atoms := equation588CandidateLayerCutAtomEquiv sequence piece
  let ports := equation588CandidateLayerCutPortEquiv sequence piece
  let lines := equation588CandidateLayerCutLineEquiv sequence piece
  let particles := cutLabels.symm.trans (lines.trans sourceLabels)
  have cutPath : cut.incidence.LinePathWellFormed :=
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
      (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece)).linePathWellFormed
  exact Section5AtomLineTransport.ae_selectedReplay_of_atomLineCorrespondence atoms lines
    (equation588CandidateLayerCutAtomEquiv_kind sequence piece)
    (parent_iff atoms ports cutPath (sequence.pieces piece).1.wellFormed.linePathWellFormed
      (equation588CandidateLayerCutPortEquiv_atom sequence piece)
      (equation588CandidateLayerCutPortEquiv_side sequence piece)
      (equation588CandidateLayerCut_portEdge_eq_iff sequence piece))
    (atomOnLine_iff atoms ports lines
      (equation588CandidateLayerCutPortEquiv_atom sequence piece)
      (equation588CandidateLayerCutPortEquiv_owner sequence piece))
    cutPath (sequence.pieces piece).1.wellFormed.linePathWellFormed
    cutLabels sourceLabels particles (fun line => by
      simp only [particles, Equiv.trans_apply, Equiv.symm_apply_apply]) hd positive

/-- The already constructed structural cut carriers and incidence squares,
including the complete original line reader. This exposes the existing
private construction for full exceptional-terminal geometric consumers;
no regular qualification, root descent or fixed-end identification is added. -/
theorem nativeCut_sourcePiece_carriers :
    let cut := (equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece)
    ∃ (atoms : cut.incidence.Atom ≃ (sequence.pieces piece).1.data.incidence.Atom)
      (ports : cut.incidence.Port ≃ (sequence.pieces piece).1.data.incidence.Port)
      (lines : cut.incidence.Line ≃ (sequence.pieces piece).1.data.incidence.Line),
      (∀ atom, (sequence.pieces piece).1.data.incidence.atomKind (atoms atom) = cut.incidence.atomKind atom) ∧
      (∀ port, (sequence.pieces piece).1.data.incidence.portSide (ports port) = cut.incidence.portSide port) ∧
      (∀ port, (sequence.pieces piece).1.data.incidence.portAtom (ports port) = atoms (cut.incidence.portAtom port)) ∧
      (∀ first second, cut.incidence.portEdge first = cut.incidence.portEdge second ↔
        (sequence.pieces piece).1.data.incidence.portEdge (ports first) =
          (sequence.pieces piece).1.data.incidence.portEdge (ports second)) ∧
      (∀ port, (sequence.pieces piece).1.data.incidence.lineOfEdge
        ((sequence.pieces piece).1.data.incidence.portEdge (ports port)) =
          lines (cut.incidence.lineOfEdge (cut.incidence.portEdge port))) ∧
      (∀ atom line, (sequence.pieces piece).1.data.incidence.AtomOnLine (atoms atom) (lines line) ↔
        cut.incidence.AtomOnLine atom line) ∧
      lines = ((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer piece)).symm.trans
          (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm := by
  refine ⟨equation588CandidateLayerCutAtomEquiv sequence piece,
    equation588CandidateLayerCutPortEquiv sequence piece,
    equation588CandidateLayerCutLineEquiv sequence piece,
    equation588CandidateLayerCutAtomEquiv_kind sequence piece,
    equation588CandidateLayerCutPortEquiv_side sequence piece,
    equation588CandidateLayerCutPortEquiv_atom sequence piece,
    equation588CandidateLayerCut_portEdge_eq_iff sequence piece,
    equation588CandidateLayerCutPortEquiv_owner sequence piece, ?_, rfl⟩
  exact atomOnLine_iff _ _ _
    (equation588CandidateLayerCutPortEquiv_atom sequence piece)
    (equation588CandidateLayerCutPortEquiv_owner sequence piece)

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5PieceReplay
