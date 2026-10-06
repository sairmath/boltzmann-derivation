module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationSplice
public import Boltzmann.Molecule.InitialGainTruncationRepresentative
public import Boltzmann.HardSphere.Section5ErrorSpliceTopClusters
public import Boltzmann.HardSphere.Section5InitialGainSourceDecoration
public import Boltzmann.HardSphere.Section5ExceptionalTerminalCut
public import Boltzmann.Molecule.Section15ExactTruncationLayerCount
public import Boltzmann.Molecule.Definition71IsomorphismInvariance
public import Boltzmann.Molecule.LayerCutConnections
public import Boltzmann.Molecule.LayerCutExactLines

/-!
# The SAME actual positive-layer splice is a corrected truncation source

The top clause is the original first-bad clause, on the original terminal
piece. The candidate retains the exact terminal roots and the complete
original corrected initial forest. Its selected gain ends are carried by
the existing first-piece embedding, with no second use or deletion.

The terminal's occurring-line, induced-bond rank, atom-component and empty
root conditions are transported through the actual native temporal cut.
Every strictly lower clause uses the existing structural transport and
the original regular source qualification. No whole representative,
terminal regularity, phase matching or quantitative estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationQualification
open Classical Boltzmann.Molecule MoleculeData Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourcePaperSum Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5ErrorSplice Section5ExceptionalTerminalCut
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualTruncationPreviousCorrelationSource
noncomputable section

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}

private theorem occurringAt_image {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (layer : AtomLayer source.layers.bounds) :
    target.layers.linesOccurringAt (AtomLayer.cast iso.bounds_eq layer) =
      (source.layers.linesOccurringAt layer).image iso.incidenceIso.lineEquiv := by
  ext line
  obtain ⟨old, rfl⟩ := iso.incidenceIso.lineEquiv.surjective line
  rw [LayerData.mem_linesOccurringAt, Finset.mem_image]
  constructor
  · intro member
    exact ⟨old, (source.layers.mem_linesOccurringAt layer old).mpr
      ((iso.lineOccursAt_iff old layer).mp member), rfl⟩
  · rintro ⟨other, member, same⟩
    have equal : other = old := iso.incidenceIso.lineEquiv.injective same
    subst other
    exact (iso.lineOccursAt_iff old layer).mpr
      ((source.layers.mem_linesOccurringAt layer old).mp member)

private theorem intersects_image_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atoms : Finset source.Atom)
    (line : source.Line) :
    target.LineIntersectsAtomSet (iso.atomSetImage atoms) (iso.lineEquiv line) ↔
      source.LineIntersectsAtomSet atoms line := by
  constructor
  · rintro ⟨atom, member, incident⟩
    obtain ⟨old, rfl⟩ := iso.atomEquiv.surjective atom
    exact ⟨old, (iso.mem_atomSetImage atoms old).mp member,
      (iso.atomOnLine_iff old line).mp incident⟩
  · rintro ⟨atom, member, incident⟩
    exact ⟨iso.atomEquiv atom, (iso.mem_atomSetImage atoms atom).mpr member,
      (iso.atomOnLine_iff atom line).mpr incident⟩

/-- Complete data isomorphisms transport the top clause itself, retaining
occurring lines rather than replacing them by crossing lines. -/
private theorem topClause_of_dataIso {source target : MoleculeData}
    (parameters : Definition320Parameters) (iso : MoleculeDataIso source target)
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (clause : Definition320TruncationTopClause parameters target targetWF) :
    Definition320TruncationTopClause parameters source sourceWF := by
  have topCast : AtomLayer.cast iso.bounds_eq source.layers.bounds.top =
      target.layers.bounds.top := by
    apply Subtype.ext
    rw [AtomLayer.val_cast]
    exact congrArg LayerBounds.ellHi iso.bounds_eq
  have components : target.incidence.bondComponentNumber
        (target.layers.atomsAt target.layers.bounds.top) =
      source.incidence.bondComponentNumber (source.layers.atomsAt source.layers.bounds.top) := by
    rw [← topCast, iso.atomsAt_image,
      iso.incidenceIso.bondComponentNumber_map]
  have particles : (target.layers.linesOccurringAt target.layers.bounds.top).card =
      (source.layers.linesOccurringAt source.layers.bounds.top).card := by
    rw [← topCast, occurringAt_image iso,
      Finset.card_image_of_injective _ iso.incidenceIso.lineEquiv.injective]
  have rank : target.incidence.recollisionNumber targetWF.bondOrientation
        (target.layers.atomsAt target.layers.bounds.top) =
      source.incidence.recollisionNumber sourceWF.bondOrientation
        (source.layers.atomsAt source.layers.bounds.top) := by
    simpa only [topCast] using
      iso.recollisionNumber_atomsAt_map sourceWF.bondOrientation source.layers.bounds.top
  rcases clause with ⟨connected, allC, particleCap, rankCap, bad⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← components]
    exact connected.1
  · intro line empty
    have member : iso.incidenceIso.lineEquiv line ∈
        target.layers.linesOccurringAt target.layers.bounds.top := by
      rw [← topCast, LayerData.mem_linesOccurringAt]
      exact (iso.lineOccursAt_iff line source.layers.bounds.top).mpr
        ((source.layers.mem_linesOccurringAt source.layers.bounds.top line).mp empty.1)
    have absent : ¬ target.incidence.LineIntersectsAtomSet
        (target.layers.atomsAt target.layers.bounds.top) (iso.incidenceIso.lineEquiv line) := by
      rw [← topCast, iso.atomsAt_image]
      exact fun meeting => empty.2
        ((intersects_image_iff iso.incidenceIso _ line).mp meeting)
    exact (iso.isRootLine_iff line).mp
      (connected.2 (iso.incidenceIso.lineEquiv line) ⟨member, absent⟩)
  · intro atom member
    have targetMember : iso.incidenceIso.atomEquiv atom ∈
        target.layers.atomsAt target.layers.bounds.top := by
      rw [← topCast, iso.atomsAt_image]
      exact (iso.incidenceIso.mem_atomSetImage _ atom).mpr member
    exact (iso.incidenceIso.atomKind_map atom).symm.trans (allC _ targetMember)
  · rw [← particles]
    exact particleCap
  · rw [← rank]
    exact rankCap
  · rw [← particles, ← rank]
    exact bad

/-- The original temporal-layer atom components supply the exact numerical
rank of the actual cut. Parallel bonds are kept by the committed bijection. -/
private theorem topCut_original_rank (data : MoleculeData) (h : data.WellFormed) :
    let layer := data.layers.bounds.top
    let cut := data.layerCutMoleculeData h layer
    let cutWF := data.layerCutMoleculeData_wellFormed h layer
    cut.incidence.recollisionNumber cutWF.bondOrientation
        (cut.layers.atomsAt cut.layers.bounds.top) =
      data.incidence.recollisionNumber h.bondOrientation (data.layers.atomsAt layer) := by
  dsimp only
  let layer := data.layers.bounds.top
  let cut := data.layerCutMoleculeData h layer
  let cutWF := data.layerCutMoleculeData_wellFormed h layer
  have soleTop : data.layerCutSoleLayer layer = cut.layers.bounds.top := Subtype.ext rfl
  have atoms : (cut.layers.atomsAt cut.layers.bounds.top).card =
      (data.layers.atomsAt layer).card := by
    simpa only [soleTop, Fintype.card_coe] using
      (Fintype.card_congr (data.layerCutLayerAtomEquiv h layer)).symm
  have components : cut.incidence.bondComponentNumber
        (cut.layers.atomsAt cut.layers.bounds.top) =
      data.incidence.bondComponentNumber (data.layers.atomsAt layer) := by
    calc
      cut.incidence.bondComponentNumber (cut.layers.atomsAt cut.layers.bounds.top) =
          Nat.card (cut.LayerComponent cut.layers.bounds.top) :=
        (@Nat.card_eq_fintype_card
          (cut.incidence.BondComponent (cut.layers.atomsAt cut.layers.bounds.top))
          (Quotient.fintype (cut.incidence.bondComponentSetoid
            (cut.layers.atomsAt cut.layers.bounds.top)))).symm
      _ = Nat.card (data.LayerComponent layer) := by
        simpa only [soleTop] using
          (Nat.card_congr (data.layerCutLayerComponentEquiv h layer)).symm
      _ = data.incidence.bondComponentNumber (data.layers.atomsAt layer) :=
        @Nat.card_eq_fintype_card
          (data.incidence.BondComponent (data.layers.atomsAt layer))
          (Quotient.fintype (data.incidence.bondComponentSetoid (data.layers.atomsAt layer)))
  have atomUniv : cut.layers.atomsAt cut.layers.bounds.top = Finset.univ := by
    change (data.layerCutLayerData h layer (data.layerCutInitialLinkCount layer)).atomsAt
      (data.layerCutSoleLayer layer) =
        (Finset.univ : Finset (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).Atom)
    rw [data.layerCutLayerData_atomsAt_soleLayer]
    rfl
  have bonds : cut.incidence.bondNumberWithin cutWF.bondOrientation
        (cut.layers.atomsAt cut.layers.bounds.top) =
      data.incidence.bondNumberWithin h.bondOrientation (data.layers.atomsAt layer) := by
    rw [atomUniv]
    simp only [RawIncidence.bondNumberWithin, RawIncidence.bondsWithin,
      Finset.mem_univ, and_self, Finset.filter_true, Finset.card_univ]
    rw [RawIncidence.card_bondEdge]
    exact data.section15ExactLayer_bond_count h layer
  change cut.incidence.recollisionNumber cutWF.bondOrientation
      (cut.layers.atomsAt cut.layers.bounds.top) = _
  unfold RawIncidence.recollisionNumber
  rw [bonds, atoms, components]

/-- Reflect the actual cut's top clause to the ORIGINAL global top.
The induced-empty implication uses the real atom intersection equivalence,
then original top crossing equals original root status. -/
private theorem topClause_of_actualTopCut (parameters : Definition320Parameters)
    (data : MoleculeData) (h : data.WellFormed)
    (clause : Definition320TruncationTopClause parameters
      (data.layerCutMoleculeData h data.layers.bounds.top)
      (data.layerCutMoleculeData_wellFormed h data.layers.bounds.top)) :
    Definition320TruncationTopClause parameters data h := by
  let layer := data.layers.bounds.top
  let cut := data.layerCutMoleculeData h layer
  let cutWF := data.layerCutMoleculeData_wellFormed h layer
  have soleTop : data.layerCutSoleLayer layer = cut.layers.bounds.top := Subtype.ext rfl
  have components : cut.incidence.bondComponentNumber
        (cut.layers.atomsAt cut.layers.bounds.top) =
      data.incidence.bondComponentNumber (data.layers.atomsAt layer) := by
    calc
      cut.incidence.bondComponentNumber (cut.layers.atomsAt cut.layers.bounds.top) =
          Nat.card (cut.LayerComponent cut.layers.bounds.top) :=
        (@Nat.card_eq_fintype_card
          (cut.incidence.BondComponent (cut.layers.atomsAt cut.layers.bounds.top))
          (Quotient.fintype (cut.incidence.bondComponentSetoid
            (cut.layers.atomsAt cut.layers.bounds.top)))).symm
      _ = Nat.card (data.LayerComponent layer) := by
        simpa only [soleTop] using
          (Nat.card_congr (data.layerCutLayerComponentEquiv h layer)).symm
      _ = data.incidence.bondComponentNumber (data.layers.atomsAt layer) :=
        @Nat.card_eq_fintype_card
          (data.incidence.BondComponent (data.layers.atomsAt layer))
          (Quotient.fintype (data.incidence.bondComponentSetoid (data.layers.atomsAt layer)))
  have particles : (cut.layers.linesOccurringAt cut.layers.bounds.top).card =
      (data.layers.linesOccurringAt layer).card := by
    simpa only [soleTop, Fintype.card_coe] using
      (Fintype.card_congr (data.layerCutExactLineEquiv h layer)).symm
  have rank : cut.incidence.recollisionNumber cutWF.bondOrientation
        (cut.layers.atomsAt cut.layers.bounds.top) =
      data.incidence.recollisionNumber h.bondOrientation (data.layers.atomsAt layer) :=
    topCut_original_rank data h
  change Definition320TruncationTopClause parameters cut cutWF at clause
  rcases clause with ⟨connected, allC, particleCap, rankCap, bad⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← components]
    exact connected.1
  · intro line empty
    let original : data.ExactLayerLine layer := ⟨line, empty.1⟩
    let named := data.layerCutLineEquivIdentity layer original
    have namedOccurs : named ∈ cut.layers.linesOccurringAt cut.layers.bounds.top := by
      rw [← soleTop]
      exact (cut.layers.mem_linesOccurringAt _ named).mpr
        (data.layerCutLayerData_lineOccursAt_soleLayer h layer
          (data.layerCutInitialLinkCount layer) named)
    have namedAbsent : ¬ cut.incidence.LineIntersectsAtomSet
        (cut.layers.atomsAt cut.layers.bounds.top) named := by
      rw [← soleTop]
      exact fun meeting => empty.2
        ((data.layerCutLineIntersectsAtomSet_iff h layer original).mp meeting)
    have namedRoot := connected.2 named ⟨namedOccurs, namedAbsent⟩
    have crossing : data.layers.LineCrossesAt line layer :=
      (data.layerCutLayerData_isRootLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) original).mp namedRoot
    exact (data.layers.lineCrossesAt_top_iff_isRootLine line).mp crossing
  · intro atom member
    let original : data.incidence.AtomIn (data.layers.atomsAt layer) := ⟨atom, member⟩
    let named := data.layerCutLayerAtomEquiv h layer original
    have memberCut : named.1 ∈ cut.layers.atomsAt cut.layers.bounds.top := by
      rw [← soleTop]
      exact named.2
    have kind := allC named.1 memberCut
    exact (data.layerCutRawIncidence_atomKind_naming h layer
      (data.layerCutInitialLinkCount layer) original).symm.trans kind
  · rw [← particles]
    exact particleCap
  · rw [← rank]
    exact rankCap
  · rw [← particles, ← rank]
    exact bad

/-- The SAME structural candidate inherits the actual terminal payload.
Fullness is proved from the same piece data; terminal regularity is absent. -/
private theorem structuralCandidate_topClause_of_terminal
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (S : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (S.pieces piece).1.data.IsFull)
    (caps : Definition320Parameters)
    (terminalClause : Definition320TruncationTopClause caps
      (S.pieces (equation587TerminalPositiveLayer ell)).1.data
      (S.pieces (equation587TerminalPositiveLayer ell)).1.wellFormed) :
    (equation588CandidateMoleculeData S).IsFull ∧
      Definition320TruncationTopClause caps (equation588CandidateMoleculeData S)
        (equation588CandidateMoleculeData_wellFormed S) := by
  refine ⟨full_structuralCandidate_isFull S full, ?_⟩
  let data := equation588CandidateMoleculeData S
  let wf := equation588CandidateMoleculeData_wellFormed S
  let terminal := equation587TerminalPositiveLayer ell
  have topLayer : Section15StructuralEngine.equation588CandidatePieceLayer terminal = data.layers.bounds.top :=
    Subtype.ext rfl
  obtain ⟨iso, _lineNaming, _linkNaming⟩ := full_nativeCut_sourcePiece_dataIso S terminal full
  have topIso : MoleculeDataIso (data.layerCutMoleculeData wf data.layers.bounds.top)
      (S.pieces terminal).1.data := by
    simpa only [topLayer] using iso
  exact topClause_of_actualTopCut caps data wf
    (topClause_of_dataIso caps topIso (data.layerCutMoleculeData_wellFormed wf data.layers.bounds.top)
      (S.pieces terminal).1.wellFormed terminalClause)


private theorem threeLambda_le_previousCap
    (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n) :
    3 * parameters.Lambda (i.1 + 1) ≤ parameters.A i.1 := by
  have lambdaTwo := two (i.1 + 1) (by omega) nextBound
  have dimensionPositive : 1 ≤ parameters.scaleDimension := by
    by_contra nonpositive
    have zero : parameters.scaleDimension = 0 := by omega
    have equals := parameters.Lambda_eq (i.1 + 1) nextBound
    simp only [zero, mul_zero, pow_zero] at equals
    omega
  have square : 2 * parameters.Lambda (i.1 + 1) ≤
      parameters.Lambda (i.1 + 1) ^ 2 := by nlinarith
  have cube : 4 * parameters.Lambda (i.1 + 1) ≤
      parameters.Lambda (i.1 + 1) ^ 3 := by
    calc
      4 * parameters.Lambda (i.1 + 1) = 2 * (2 * parameters.Lambda (i.1 + 1)) := by ring
      _ ≤ 2 * parameters.Lambda (i.1 + 1) ^ 2 := Nat.mul_le_mul_left 2 square
      _ ≤ parameters.Lambda (i.1 + 1) * parameters.Lambda (i.1 + 1) ^ 2 :=
        Nat.mul_le_mul_right _ lambdaTwo
      _ = parameters.Lambda (i.1 + 1) ^ 3 := by ring
  calc
    3 * parameters.Lambda (i.1 + 1) ≤ parameters.Lambda (i.1 + 1) ^ 3 := by omega
    _ ≤ parameters.Lambda (i.1 + 1) ^ (10 * parameters.scaleDimension) :=
      pow_le_pow_right' (by omega) (by omega)
    _ = parameters.A i.1 := by
      simpa only [Nat.add_sub_cancel] using
        (parameters.A_previous_eq (i.1 + 1) (by omega) nextBound).symm

private theorem canonical_previous
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :
    H.1 ⊆ (remark513NormalizedOneLayerMolecule M s roots).molecule.labels.labelSet := by
  have normalized := remark513CanonicalOneLayerNormalizedLabelSet M s roots
  change (remark513NormalizedOneLayerMolecule M s roots).molecule.labels.labelSet =
    Finset.Icc 1 M.molecule.data.incidence.particleLineNumber at normalized
  rw [normalized, M.molecule.data.incidence.particleLineNumber_eq_lineCount]
  exact H.2

/-- The original selected first-piece gains on the SAME appended sequence.
The two first pieces are definitionally the same original physical data. -/
def actualPositiveLayerTruncationFirstGain
    (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
    let top := (remark513NormalizedOneLayerMolecule M s roots).molecule
    let S := appendSequence regular nextBound top M.isSingleLayerAt (canonical_previous M roots H)
    InitialGainSet (S.pieces (equation588FirstPositiveLayer (nextIndex i nextBound))).1.data := by
  have firstBound : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
  simpa [appendSequence, appendPiece, priorIndex, equation588FirstPositiveLayer, firstBound] using
    initialGain (normalizedSections parameters) source.1

/-- The physical whole from the actual splice, decorated by precisely the
original first-piece gain set transported through the existing embedding. -/
def actualPositiveLayerTruncationDecorated
    (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) : InitialGainMolecule :=
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let top := (remark513NormalizedOneLayerMolecule M s roots).molecule
  let S := appendSequence regular nextBound top M.isSingleLayerAt (canonical_previous M roots H)
  structuralCandidateInitialGainMolecule S
    (actualPositiveLayerTruncationFirstGain nextBound M roots H source)

/-- The selected gain on the appended first piece reads the SAME original
support labels and number of ends after only the piece-data transport. -/
private theorem gain_piece_read_of_heq {first second : LabeledMolecule}
    {firstGain : InitialGainSet first.data} {secondGain : InitialGainSet second.data}
    (pieceEq : first = second) (gainEq : HEq firstGain secondGain) :
    firstGain.supportLabelSet first = secondGain.supportLabelSet second ∧
      firstGain.ends.card = secondGain.ends.card := by
  cases pieceEq
  cases eq_of_heq gainEq
  exact ⟨rfl, rfl⟩

/-- The complete actual corrected truncation qualification of the SAME
whole physical source. The terminal premise is its already proved actual
first-bad top clause; all lower caps, clauses and initial support are
derived from the original corrected full source. -/
theorem actualPositiveLayerTruncation_exactRepresentative
    (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (topFull : M.molecule.data.IsFull)
    (topClause : Definition320TruncationTopClause (parameters.fParameters (nextIndex i nextBound))
      M.molecule.data M.molecule.wellFormed)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
    decorated.ExactIsFTruncationErrorRepresentative (parameters.fParameters (nextIndex i nextBound)) ∧
      decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = Finset.Icc 1 s ∧
      decorated.molecule.data.IsFull ∧
      decorated.gain.ends.card = (forest (normalizedSections parameters) source.1).gainSet.card := by
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let top := (remark513NormalizedOneLayerMolecule M s roots).molecule
  let S := appendSequence regular nextBound top M.isSingleLayerAt (canonical_previous M roots H)
  let firstGain := actualPositiveLayerTruncationFirstGain nextBound M roots H source
  let decorated := actualPositiveLayerTruncationDecorated nextBound M roots H source
  have firstBound : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
  have firstPiece : (S.pieces (equation588FirstPositiveLayer (nextIndex i nextBound))).1 =
      (regular.pieces (equation588FirstPositiveLayer i)).1 := by
    simp [S, appendSequence, appendPiece, priorIndex, equation588FirstPositiveLayer, firstBound]
  have firstGainEq : HEq firstGain (initialGain (normalizedSections parameters) source.1) := by
    dsimp only [firstGain, actualPositiveLayerTruncationFirstGain]
    exact cast_heq _ _
  have firstGainRead := gain_piece_read_of_heq firstPiece firstGainEq
  have zeroRoots : S.roots (equation588ZeroRootIndex (nextIndex i nextBound)) =
      regular.roots (equation588ZeroRootIndex i) := by
    change appendRoots regular nextBound top (equation588ZeroRootIndex (nextIndex i nextBound)) = _
    rw [appendRoots_lower regular nextBound top _ (Nat.zero_le _)]
    rfl
  have firstSupport : firstGain.supportLabelSet
      (S.pieces (equation588FirstPositiveLayer (nextIndex i nextBound))).1 =
      S.roots (equation588ZeroRootIndex (nextIndex i nextBound)) := by
    exact firstGainRead.1.trans
      ((initialGain_support_labels (normalizedSections parameters) source.1).trans zeroRoots.symm)
  have firstForest : (S.pieces (equation588FirstPositiveLayer (nextIndex i nextBound))).1.data.BottomInitialLinkGraphIsForest
      (S.pieces (equation588FirstPositiveLayer (nextIndex i nextBound))).1.wellFormed := by
    rw [firstPiece]
    exact (forest (normalizedSections parameters) source.1).linkForest.bottomInitialLinkGraphIsForest_of_realizes _
      (forest_realizes (normalizedSections parameters) source.1)
      (equation588Piece_singleLayerAt regular (equation588FirstPositiveLayer i)).1
  have topCount : M.molecule.data.incidence.lineCount ≤ 3 * parameters.Lambda (i.1 + 1) := by
    have lines := topClause.2.2.1
    have topLines : M.molecule.data.layers.linesOccurringAt M.molecule.data.layers.bounds.top = Finset.univ := by
      ext line
      simp only [Finset.mem_univ, iff_true]
      exact definition57320_line_mem_top M.isSingleLayerAt line
    rw [topLines] at lines
    simp only [Finset.card_univ, Identity.card] at lines
    change M.molecule.data.incidence.lineCount ≤ 3 * parameters.Lambda (i.1 + 1) at lines
    exact lines
  have retainedCap : H.1.card ≤ parameters.A i.1 := by
    calc
      H.1.card ≤ M.molecule.data.incidence.lineCount := by
        have count := Finset.card_le_card H.2
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using count
      _ ≤ 3 * parameters.Lambda (i.1 + 1) := topCount
      _ ≤ parameters.A i.1 := threeLambda_le_previousCap nextBound two
  have allCaps := equation587Sequence_allRootCaps_of_terminalCap regular retainedCap
  have lowerBound (piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1)
      (before : piece.1 < (nextIndex i nextBound).1) : piece.1 ≤ i.1 := by
    change piece.1 < i.1 + 1 at before
    omega
  have lowerMember (piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1)
      (before : piece.1 < (nextIndex i nextBound).1) :
      Definition57ExactIsFRepresentativeAtRoot
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer (nextIndex i nextBound) piece))
        piece.1 (S.roots (equation587CurrentRootIndex piece)) (S.pieces piece).1 := by
    have bounded := lowerBound piece before
    have ambientEq : equation587AmbientPositiveLayer (nextIndex i nextBound) piece =
        equation587AmbientPositiveLayer i (priorIndex nextBound piece bounded) := Subtype.ext rfl
    rw [ambientEq]
    simpa only [S, appendSequence, appendPiece, appendRoots, dite_eq_left bounded,
      equation587CurrentRootIndex, priorIndex] using (regular.pieces (priorIndex nextBound piece bounded)).2
  have lowerDescent (piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1)
      (before : piece.1 < (nextIndex i nextBound).1) :
      Definition514RootDescendsIntoLabels (S.pieces piece).1
        (S.roots (equation587PreviousRootIndex piece)) := by
    have bounded := lowerBound piece before
    have previousBound : piece.1 - 1 ≤ i.1 := (Nat.sub_le _ _).trans bounded
    simpa only [S, appendSequence, appendPiece, appendRoots, dite_eq_left bounded,
      equation587PreviousRootIndex, dite_eq_left previousBound, priorIndex] using
      regular.rootDescends (priorIndex nextBound piece bounded)
  have lowerCaps (piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1)
      (before : piece.1 < (nextIndex i nextBound).1) :
      (S.roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1 := by
    have bounded := lowerBound piece before
    simpa only [S, appendSequence, appendRoots, equation587CurrentRootIndex, dite_eq_left bounded, priorIndex] using
      allCaps (equation587CurrentRootIndex (priorIndex nextBound piece bounded))
  have allFull : ∀ piece, (S.pieces piece).1.data.IsFull := by
    intro piece
    by_cases bounded : piece.1 ≤ i.1
    · simpa only [S, appendSequence, appendPiece, dite_eq_left bounded] using
        source.2 (priorIndex nextBound piece bounded)
    · have pieceEq : (S.pieces piece).1 = top :=
        appendPiece_terminal regular nextBound top M.isSingleLayerAt piece bounded
      rw [pieceEq]
      change M.molecule.data.IsFull
      exact topFull
  have terminalClause : Definition320TruncationTopClause
      (parameters.fParameters (nextIndex i nextBound))
      (S.pieces (equation587TerminalPositiveLayer (nextIndex i nextBound))).1.data
      (S.pieces (equation587TerminalPositiveLayer (nextIndex i nextBound))).1.wellFormed := by
    simpa [S, appendSequence, appendPiece, equation587TerminalPositiveLayer, nextIndex, top] using topClause
  have wholeTop := (structuralCandidate_topClause_of_terminal S allFull
    (parameters.fParameters (nextIndex i nextBound)) terminalClause).2
  have qualified : decorated.ExactIsFTruncationErrorRepresentative
      (parameters.fParameters (nextIndex i nextBound)) := by
    refine ⟨rfl, rfl, equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan S,
      ?_, ?_, ?_, ?_, ?_, wholeTop⟩
    · intro layer before
      let piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1 := ⟨layer.1, layer.2⟩
      exact structural_regular_piece_clauseA S piece (lowerMember piece before) (lowerCaps piece before)
    · intro layer before
      let piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1 := ⟨layer.1, layer.2⟩
      exact equation588Candidate_definition320ClauseBAt_piece S piece
        ((definition57320ComponentsContainRoot_iff_clauseB (S.piece_singleLayer piece)).mp
          (lowerMember piece before).1.2.2.2.1)
    · intro layer before
      let piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1 := ⟨layer.1, layer.2⟩
      exact (equation588ExactLayerClusterGraphForest_iff S piece).mp
        ((definition57320ClusterGraphForest_iff (S.piece_singleLayer piece)).mp
          (lowerMember piece before).1.2.2.2.2.2)
    · exact (equation588BottomInitialLinkGraphIsForest_iff S).mp firstForest
    · change ∀ layer : AtomLayer (equation588CandidateMoleculeData S).layers.bounds,
        layer.1 < (nextIndex i nextBound).1 →
          (structuralCandidateInitialGainSet S firstGain).Definition320ClauseDAt
            (equation588CandidateMoleculeData_wellFormed S) layer
      intro layer before
      by_cases bottom : layer = (equation588CandidateMoleculeData S).layers.bounds.bottom
      · subst layer
        unfold InitialGainSet.Definition320ClauseDAt
        rw [ite_eq_left rfl]
        exact structural_initialGain_clauseDBottom S firstGain firstSupport
          (lowerDescent (equation588FirstPositiveLayer (nextIndex i nextBound)) before)
      · unfold InitialGainSet.Definition320ClauseDAt
        rw [ite_eq_right bottom]
        let next : PositiveCumulantLayerIndex (nextIndex i nextBound).1 := ⟨layer.1, layer.2⟩
        have nextLower : 1 < next.1 := by
          have bound := (Finset.mem_Icc.mp next.2).1
          have different : next.1 ≠ 1 := by
            intro equal
            exact bottom (Subtype.ext equal)
          omega
        let previous : PositiveCumulantLayerIndex (nextIndex i nextBound).1 :=
          ⟨next.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by
            have bound := (Finset.mem_Icc.mp next.2).2
            omega⟩⟩
        exact ⟨Section15StructuralEngine.equation588CandidatePieceLayer previous,
          equation588Candidate_definition320ClauseDAbove_piece S previous next
            (by dsimp [previous]; omega) (lowerDescent next before)⟩
  refine ⟨qualified, ?_, full_structuralCandidate_isFull S allFull, ?_⟩
  · exact S.terminalAnchoredCandidate_rootLabelSet.trans
      (remark513CanonicalOneLayerRootLabelSet M s roots)
  · change (structuralCandidateInitialGainSet S firstGain).ends.card = _
    rw [structuralCandidateInitialGainSet_card]
    exact firstGainRead.2.trans (initialGain_card (normalizedSections parameters) source.1)

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationQualification
