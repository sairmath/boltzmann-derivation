module

public import Boltzmann.HardSphere.Section5StructuralPieceAllOParent
public import Boltzmann.HardSphere.Section5CausalReplayAtomLineTransport
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterReconstructionMolecule
public import Boltzmann.Molecule.ODeletionAtomLineTransport
public import Boltzmann.Molecule.LayerCutAtomComponents
public import Boltzmann.Molecule.LayerCutRawAtomOnLine

/-!
# Actual selected AllO flow of each structural source piece

The atom and complete occurring-line carriers are transported along the
genuine whole and piece deletion sequences. The proved original C-parent
correspondence supplies the causal order; actual line incidence supplies
the physical particle pairs. No full molecular isomorphism is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5PieceAllOReplay
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

private theorem allO_atomLayer_val {source target : MoleculeData}
    (deletion : AllODeletion source target) (atom : source.incidence.CAtom) :
    (target.layers.atomLayer (deletion.cAtomEquiv atom).1).1 =
      (source.layers.atomLayer atom.1).1 := by
  induction deletion with
  | done => rfl
  | @step source middle target first rest ih =>
      rw [AllODeletion.cAtomEquiv_step, Equiv.trans_apply, ih]
      change (middle.layers.atomLayer (first.atomEquiv ⟨atom.1, first.cAtom_ne_site atom⟩)).1 = _
      simpa only [AtomLayer.val_cast] using
        congrArg Subtype.val (first.atomLayer_map ⟨atom.1, first.cAtom_ne_site atom⟩)

private theorem allO_occurs_iff {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    ∀ (sourceLayer : AtomLayer source.layers.bounds) (targetLayer : AtomLayer target.layers.bounds),
      sourceLayer.1 = targetLayer.1 → ∀ line : source.incidence.Line,
      target.layers.LineOccursAt (deletion.lineEquiv line) targetLayer ↔
        source.layers.LineOccursAt line sourceLayer := by
  induction deletion with
  | done =>
      intro sourceLayer targetLayer same line
      have equal : sourceLayer = targetLayer := Subtype.ext same
      rw [equal]
      rfl
  | step first rest ih =>
      intro sourceLayer targetLayer same line
      let middleLayer := AtomLayer.cast first.bounds_eq sourceLayer
      change _ ↔ _
      rw [show (AllODeletion.step first rest).lineEquiv line =
        rest.lineEquiv (first.lineEquiv line) from rfl,
        ih middleLayer targetLayer (by simpa only [middleLayer, AtomLayer.val_cast] using same)]
      unfold LayerData.LineOccursAt
      rw [first.startLayer_map, first.finishLayer_map]
      have casts {a b : LayerBounds} (equal : a = b) (start layer : AtomLayer a)
          (finish : FinishLayer a) :
          ((AtomLayer.cast equal start).1 ≤ (AtomLayer.cast equal layer).1 ∧
            (FinishLayer.cast equal finish).Contains (AtomLayer.cast equal layer)) ↔
          (start.1 ≤ layer.1 ∧ finish.Contains layer) := by
        cases equal
        rfl
      exact casts first.bounds_eq _ _ _

private def allO_layerAtoms {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (sourceLayer : AtomLayer source.layers.bounds) (targetLayer : AtomLayer target.layers.bounds)
    (same : sourceLayer.1 = targetLayer.1) :
    source.LayerCAtom sourceLayer ≃ target.incidence.AtomIn (target.layers.atomsAt targetLayer) :=
  Equiv.ofBijective
    (fun atom => ⟨(deletion.cAtomEquiv atom.1).1,
      (target.layers.mem_atomsAt _ _).mpr (Subtype.ext (by
        rw [allO_atomLayer_val, atom.2]
        exact same))⟩)
    ⟨by
      intro first second equal
      apply Subtype.ext
      apply deletion.cAtomEquiv.injective
      exact Subtype.ext (congrArg (fun x : target.incidence.AtomIn (target.layers.atomsAt targetLayer) => x.1) equal),
      by
      intro atom
      let original := deletion.cAtomEquiv.symm ⟨atom.1, deletion.target_isCMolecule atom.1⟩
      have image : deletion.cAtomEquiv original = ⟨atom.1, deletion.target_isCMolecule atom.1⟩ :=
        deletion.cAtomEquiv.apply_symm_apply _
      have layerEq : source.layers.atomLayer original.1 = sourceLayer := by
        apply Subtype.ext
        rw [← allO_atomLayer_val deletion original, image,
          (target.layers.mem_atomsAt _ _).mp atom.2]
        exact same.symm
      exact ⟨⟨original, layerEq⟩, Subtype.ext
        (congrArg (fun x : target.incidence.CAtom => x.1) image)⟩⟩

private def allO_layerLines {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (sourceLayer : AtomLayer source.layers.bounds) (targetLayer : AtomLayer target.layers.bounds)
    (same : sourceLayer.1 = targetLayer.1) :
    source.ExactLayerLine sourceLayer ≃ target.ExactLayerLine targetLayer :=
  Equiv.ofBijective
    (fun line => ⟨deletion.lineEquiv line.1, (target.layers.mem_linesOccurringAt _ _).mpr
      ((allO_occurs_iff deletion sourceLayer targetLayer same line.1).mpr
        ((source.layers.mem_linesOccurringAt _ _).mp line.2))⟩)
    ⟨by
      intro first second equal
      exact Subtype.ext (deletion.lineEquiv.injective (congrArg Subtype.val equal)),
      by
      intro line
      let original := deletion.lineEquiv.symm line.1
      have occurs : original ∈ source.layers.linesOccurringAt sourceLayer := by
        apply (source.layers.mem_linesOccurringAt _ _).mpr
        apply (allO_occurs_iff deletion sourceLayer targetLayer same original).mp
        rw [Equiv.apply_symm_apply]
        exact (target.layers.mem_linesOccurringAt _ _).mp line.2
      exact ⟨⟨original, occurs⟩, Subtype.ext (deletion.lineEquiv.apply_symm_apply line.1)⟩⟩

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def pieceCAtoms (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.incidence.CAtom ≃
      (equation588CandidateMoleculeData sequence).LayerCAtom (equation588CandidatePieceLayer piece) :=
  Equiv.ofBijective
    (fun atom => ⟨⟨equation588CandidateRawAtom piece atom.1,
      (equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, atom.1⟩).trans atom.2⟩,
      equation588PieceAtomEquivCandidateAtomsAt_layer sequence piece atom.1⟩)
    ⟨by
      intro first second equal
      apply Subtype.ext
      have tagged := (equation588TaggedAtomEquivIdentity sequence).injective
        (congrArg (fun atom => atom.1.1) equal)
      exact eq_of_heq (Sigma.mk.inj_iff.mp tagged).2,
      by
      intro atom
      obtain ⟨original, equal⟩ := (equation588PieceAtomEquivCandidateAtomsAt sequence piece).surjective
        ⟨atom.1.1, (LayerData.mem_atomsAt _ _ _).mpr atom.2⟩
      have named : equation588CandidateRawAtom piece original = atom.1.1 := congrArg Subtype.val equal
      have kind : (sequence.pieces piece).1.data.incidence.atomKind original = .C := by
        have naming := equation588CandidateRawIncidence_atomKind_naming sequence ⟨piece, original⟩
        change (equation588CandidateRawIncidence sequence).atomKind
          (equation588CandidateRawAtom piece original) = _ at naming
        rw [named] at naming
        exact naming.symm.trans atom.1.2
      exact ⟨⟨original, kind⟩, Subtype.ext (Subtype.ext named)⟩⟩

private theorem equation588CandidateRaw_atomOnLine_encoded_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateRawIncidence sequence).AtomOnLine
        (equation588CandidateRawAtom piece atom)
        (equation588PieceLineToCandidateRaw sequence piece line) ↔
      (sequence.pieces piece).1.data.incidence.AtomOnLine atom line := by
  constructor
  · rintro ⟨rawPort, rawAtomEqual, rawOwnerEqual⟩
    obtain ⟨⟨sourcePiece, sourcePort⟩, rfl⟩ :=
      (equation588TaggedPortEquivIdentity sequence).surjective rawPort
    change (equation588CandidateRawIncidence sequence).portAtom
      (equation588CandidateRawPort sourcePiece sourcePort) =
      equation588CandidateRawAtom piece atom at rawAtomEqual
    rw [equation588CandidateRawPort_atom] at rawAtomEqual
    have taggedAtomEqual :=
      (equation588TaggedAtomEquivIdentity sequence).injective rawAtomEqual
    have sourcePieceEqual := congrArg Sigma.fst taggedAtomEqual
    dsimp at sourcePieceEqual
    subst sourcePiece
    have sourceAtomEqual :
        (sequence.pieces piece).1.data.incidence.portAtom sourcePort = atom := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp taggedAtomEqual).2
    refine ⟨sourcePort, sourceAtomEqual, ?_⟩
    apply equation588PieceLineToCandidateRaw_injective sequence piece
    change (equation588CandidateRawIncidence sequence).lineOfEdge
      ((equation588CandidateRawIncidence sequence).portEdge
        (equation588CandidateRawPort piece sourcePort)) =
      equation588PieceLineToCandidateRaw sequence piece line at rawOwnerEqual
    rw [equation588CandidateRawPort_edge,
      equation588CandidateRawPortTargetEdge_owner] at rawOwnerEqual
    exact rawOwnerEqual
  · rintro ⟨port, portAtomEqual, portOwnerEqual⟩
    refine ⟨equation588CandidateRawPort piece port, ?_, ?_⟩
    · rw [equation588CandidateRawPort_atom, portAtomEqual]
    · rw [equation588CandidateRawPort_edge,
        equation588CandidateRawPortTargetEdge_owner, portOwnerEqual]
      rfl


variable (sequence : Section15StructuralSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)
variable {globalTarget pieceTarget : MoleculeData}
variable (globalDeletion : AllODeletion (equation588CandidateMoleculeData sequence) globalTarget)
variable (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
variable (layer : AtomLayer globalTarget.layers.bounds) (same : piece.1 = layer.1)

private def fromPieceAtoms : pieceTarget.incidence.Atom ≃
    (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence.Atom :=
  pieceDeletion.target_isCMolecule.cAtomEquivAtom.symm |>.trans pieceDeletion.cAtomEquiv.symm |>.trans
    (pieceCAtoms sequence piece) |>.trans
      (allO_layerAtoms globalDeletion (equation588CandidatePieceLayer piece) layer same) |>.trans
        (globalTarget.layerCutAtomEquivIdentity layer)

private def fromPieceLines : pieceTarget.incidence.Line ≃
    (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence.Line :=
  pieceDeletion.lineEquiv.symm |>.trans
    (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece) |>.trans
      (allO_layerLines globalDeletion (equation588CandidatePieceLayer piece) layer same) |>.trans
        (globalTarget.layerCutLineEquivIdentity layer)

private theorem fromPiece_parent_iff (parent child : pieceTarget.incidence.Atom) :
    (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence.Parent
      (fromPieceAtoms sequence piece globalDeletion pieceDeletion layer same parent)
      (fromPieceAtoms sequence piece globalDeletion pieceDeletion layer same child) ↔
        pieceTarget.incidence.Parent parent child := by
  obtain ⟨parent, rfl⟩ :=
    (pieceDeletion.cAtomEquiv.trans pieceDeletion.target_isCMolecule.cAtomEquivAtom).surjective parent
  obtain ⟨child, rfl⟩ :=
    (pieceDeletion.cAtomEquiv.trans pieceDeletion.target_isCMolecule.cAtomEquivAtom).surjective child
  simp only [fromPieceAtoms, Equiv.trans_apply, Equiv.symm_apply_apply]
  refine (globalTarget.layerCutRaw_parent_naming_iff globalDeletion.target_wellFormed layer _ _).trans ?_
  exact Section5PieceAllO.actual_allO_parent_iff_sourcePiece sequence piece
    globalDeletion pieceDeletion parent child

private theorem fromPiece_onLine_iff (atom : pieceTarget.incidence.Atom)
    (line : pieceTarget.incidence.Line) :
    (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence.AtomOnLine
      (fromPieceAtoms sequence piece globalDeletion pieceDeletion layer same atom)
      (fromPieceLines sequence piece globalDeletion pieceDeletion layer same line) ↔
        pieceTarget.incidence.AtomOnLine atom line := by
  obtain ⟨atom, rfl⟩ :=
    (pieceDeletion.cAtomEquiv.trans pieceDeletion.target_isCMolecule.cAtomEquivAtom).surjective atom
  obtain ⟨line, rfl⟩ := pieceDeletion.lineEquiv.surjective line
  simp only [fromPieceAtoms, fromPieceLines, Equiv.trans_apply, Equiv.symm_apply_apply]
  change (globalTarget.layerCutRawIncidence globalDeletion.target_wellFormed layer
    (globalTarget.layerCutInitialLinkCount layer)).AtomOnLine _ _ ↔ _
  refine (globalTarget.layerCutRawIncidence_atomOnLine_naming_iff globalDeletion.target_wellFormed
    layer (globalTarget.layerCutInitialLinkCount layer) _ _).trans ?_
  change globalTarget.incidence.AtomOnLine
    (globalDeletion.cAtomEquiv (pieceCAtoms sequence piece atom).1).1
    (globalDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line)) ↔
    pieceTarget.incidence.AtomOnLine (pieceDeletion.cAtomEquiv atom).1 (pieceDeletion.lineEquiv line)
  rw [globalDeletion.cAtomOnLine_map_iff, pieceDeletion.cAtomOnLine_map_iff]
  exact equation588CandidateRaw_atomOnLine_encoded_iff sequence piece atom.1 line

private theorem cut_isC :
    (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).IsCMolecule := by
  intro atom
  obtain ⟨original, rfl⟩ := (globalTarget.layerCutAtomEquivIdentity layer).surjective atom
  change (globalTarget.layerCutRawIncidence globalDeletion.target_wellFormed layer
    (globalTarget.layerCutInitialLinkCount layer)).atomKind _ = .C
  rw [globalTarget.layerCutRawIncidence_atomKind_naming]
  exact globalDeletion.target_isCMolecule original.1

include same in
/-- The selected flow of the native layer of the actual global AllO target
is the selected prescribed AllO flow of the original source piece. The
particle equivalence is constructed and characterized on every original
piece line, including empty lines, before the single initial-volume AE
quantifier and every nonnegative time. -/
theorem ae_nativeAllOLayer_selectedReplay_eq_sourcePieceAllO
    {d : ℕ} {epsilon : ℝ}
    (cutLabels : NormalizedLineLabeling
      (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence)
    (pieceLabels : NormalizedLineLabeling pieceTarget.incidence)
    (hd : 2 ≤ d) (positive : 0 < epsilon) :
    ∃ particles : Fin (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence.lineCount ≃
        Fin pieceTarget.incidence.lineCount,
      (∀ (line : (sequence.pieces piece).1.data.incidence.Line)
        (occurrence : globalTarget.ExactLayerLine layer),
        occurrence.1 = globalDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line) →
        particles (cutLabels (globalTarget.layerCutLineEquivIdentity layer occurrence)) =
          pieceLabels (pieceDeletion.lineEquiv line)) ∧
      ∀ᵐ initial : Configuration d pieceTarget.incidence.lineCount ∂volume,
        ∀ time : ℝ≥0, ∀ particle,
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning cutLabels)).trajectory
              (fun p => initial (particles p)) time particle =
            (alexanderModifiedDynamicsRegularRealization hd positive
              (section5CausalReplayGoverning pieceLabels)).trajectory initial time (particles particle) := by
  let atoms := fromPieceAtoms sequence piece globalDeletion pieceDeletion layer same
  let lines := fromPieceLines sequence piece globalDeletion pieceDeletion layer same
  let particles := cutLabels.symm.trans (lines.symm.trans pieceLabels)
  refine ⟨particles, ?_, ?_⟩
  · intro line occurrence name
    have lineName : lines (pieceDeletion.lineEquiv line) =
        globalTarget.layerCutLineEquivIdentity layer occurrence := by
      apply (globalTarget.layerCutLineEquivIdentity layer).symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      change ((globalTarget.layerCutLineEquivIdentity layer).symm
        (fromPieceLines sequence piece globalDeletion pieceDeletion layer same
          (pieceDeletion.lineEquiv line))).1 = occurrence.1
      simp only [fromPieceLines, Equiv.trans_apply, Equiv.symm_apply_apply]
      erw [Equiv.symm_apply_apply]
      exact name.symm
    change pieceLabels (lines.symm (cutLabels.symm
      (cutLabels (globalTarget.layerCutLineEquivIdentity layer occurrence)))) = _
    rw [Equiv.symm_apply_apply, ← lineName, Equiv.symm_apply_apply]
  · apply Section5AtomLineTransport.ae_selectedReplay_of_atomLineCorrespondence
      atoms.symm lines.symm
      (fun atom => (pieceDeletion.target_isCMolecule _).trans (cut_isC sequence globalDeletion layer atom).symm)
      (fun parent child => ?_) (fun atom line => ?_)
      (globalTarget.layerCutMoleculeData_wellFormed globalDeletion.target_wellFormed layer).linePathWellFormed
      pieceDeletion.target_wellFormed.linePathWellFormed cutLabels pieceLabels particles
      (fun line => by simp only [particles, Equiv.trans_apply, Equiv.symm_apply_apply]) hd positive
    · have original := fromPiece_parent_iff sequence piece globalDeletion pieceDeletion layer same
        (atoms.symm parent) (atoms.symm child)
      simpa only [atoms, Equiv.apply_symm_apply] using original.symm
    · have original := fromPiece_onLine_iff sequence piece globalDeletion pieceDeletion layer same
        (atoms.symm atom) (lines.symm line)
      simpa only [atoms, lines, Equiv.apply_symm_apply] using original.symm

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5PieceAllOReplay
