module

public import Boltzmann.HardSphere.Equation588CandidateSourceTraversalLift

/-!
# Equation (5.88): candidate parent acyclicity

This module classifies every parent bond of the candidate raw incidence from
the equation-(5.88) gluing construction.  A surviving source bond transports
one literal parent step inside a unique selected piece.  A compression bond
transports the exact upper-piece parent and lower-piece child selected by its
two redirected boundary ports.

The classification maps the candidate parent relation into a dependent
lexicographic relation: compression steps strictly decrease the source-piece
index, while source steps remain inside one piece and use that piece's
existing parent relation.  The resulting well-foundedness proof uses no
strict layer monotonicity, cardinality identity, or aggregate-to-pointwise
inference.

This module proves only raw parent acyclicity.  It does not construct layer or
initial-link data, a molecule package, a corrected Definition-3.20
representative, or equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Section15StructuralSequence parameters ell H)

def Equation588CandidateRawParentViaClassification
    (edge : (equation588CandidateRawIncidence sequence).Edge)
    (parent child : (equation588CandidateRawIncidence sequence).Atom) : Prop :=
  (∃ (source : Equation588SurvivingTaggedEdge sequence)
      (localParent localChild :
        (sequence.pieces source.1.1).1.data.incidence.Atom),
      edge = equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl source) ∧
        parent = equation588CandidateRawAtom source.1.1 localParent ∧
        child = equation588CandidateRawAtom source.1.1 localChild ∧
        (sequence.pieces source.1.1).1.data.incidence.ParentVia
          source.1.2 localParent localChild) ∨
    ∃ bond : Equation588GlobalCompressionBond sequence,
      edge = equation588CandidateRawCompressionBondEdge bond ∧
        parent = equation588CandidateRawCompressionBondParentAtom bond ∧
        child = equation588CandidateRawCompressionBondChildAtom bond

def Equation588CandidateRawParentClassification
    (parent child : (equation588CandidateRawIncidence sequence).Atom) : Prop :=
  (∃ (source : Equation588SurvivingTaggedEdge sequence)
      (localParent localChild :
        (sequence.pieces source.1.1).1.data.incidence.Atom),
      parent = equation588CandidateRawAtom source.1.1 localParent ∧
        child = equation588CandidateRawAtom source.1.1 localChild ∧
        (sequence.pieces source.1.1).1.data.incidence.ParentVia
          source.1.2 localParent localChild) ∨
    ∃ bond : Equation588GlobalCompressionBond sequence,
      parent = equation588CandidateRawCompressionBondParentAtom bond ∧
        child = equation588CandidateRawCompressionBondChildAtom bond

theorem equation588CandidateRaw_edgeAtAtomOnSide_exists_taggedPort
    {rawAtom : (equation588CandidateRawIncidence sequence).Atom}
    {side : Side}
    {edge : (equation588CandidateRawIncidence sequence).Edge}
    (incidence : (equation588CandidateRawIncidence sequence).EdgeAtAtomOnSide
      rawAtom side edge) :
    ∃ taggedPort : Equation588TaggedPort sequence,
      rawAtom = equation588TaggedAtomEquivIdentity sequence
          (equation588TaggedPortAtom sequence taggedPort) ∧
        equation588TaggedPortSide sequence taggedPort = side ∧
        edge = equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge taggedPort) := by
  rcases ((equation588CandidateRawIncidence sequence).edgeAtAtomOnSide_iff
    rawAtom side edge).mp incidence with
    ⟨rawPort, atomEqual, sideEqual, edgeEqual⟩
  let taggedPort := (equation588TaggedPortEquivIdentity sequence).symm rawPort
  have portName : equation588TaggedPortEquivIdentity sequence taggedPort =
      rawPort :=
    (equation588TaggedPortEquivIdentity sequence).apply_symm_apply rawPort
  refine ⟨taggedPort, ?_, ?_, ?_⟩
  · rw [← atomEqual, ← portName,
      equation588CandidateRawIncidence_portAtom_naming]
  · rw [← sideEqual, ← portName,
      equation588CandidateRawIncidence_portSide_naming]
  · rw [← edgeEqual, ← portName,
      equation588CandidateRawIncidence_portEdge_naming]

theorem equation588CandidateRaw_parentVia_classification
    {edge : (equation588CandidateRawIncidence sequence).Edge}
    {parent child : (equation588CandidateRawIncidence sequence).Atom}
    (parentVia : (equation588CandidateRawIncidence sequence).ParentVia
      edge parent child) :
    Equation588CandidateRawParentViaClassification sequence edge parent child := by
  rcases equation588CandidateRaw_edgeAtAtomOnSide_exists_taggedPort sequence
      parentVia.2.1 with
    ⟨bottomPort, parentName, bottomSide, bottomEdge⟩
  rcases equation588CandidateRaw_edgeAtAtomOnSide_exists_taggedPort sequence
      parentVia.2.2 with
    ⟨topPort, childName, topSide, topEdge⟩
  have targetEqual : equation588GlobalPortEdge topPort =
      equation588GlobalPortEdge bottomPort := by
    apply (equation588GlobalEdgeSlotEquivIdentity sequence).injective
    exact topEdge.symm.trans bottomEdge
  cases bottomTarget : equation588GlobalPortEdge bottomPort with
  | inl source =>
      have topTarget : equation588GlobalPortEdge topPort = Sum.inl source :=
        targetEqual.trans bottomTarget
      have bottomTaggedEdge :=
        (equation588GlobalPortEdge_eq_source_iff bottomPort source).mp
          bottomTarget
      have topTaggedEdge :=
        (equation588GlobalPortEdge_eq_source_iff topPort source).mp topTarget
      rcases source with ⟨⟨piece, localEdge⟩, survives⟩
      rcases bottomPort with ⟨bottomPiece, bottomLocalPort⟩
      rcases topPort with ⟨topPiece, topLocalPort⟩
      change
        (⟨bottomPiece,
          (sequence.pieces bottomPiece).1.data.incidence.portEdge
            bottomLocalPort⟩ : Equation588TaggedEdge sequence) =
          ⟨piece, localEdge⟩ at bottomTaggedEdge
      change
        (⟨topPiece,
          (sequence.pieces topPiece).1.data.incidence.portEdge
            topLocalPort⟩ : Equation588TaggedEdge sequence) =
          ⟨piece, localEdge⟩ at topTaggedEdge
      have bottomPieceEqual : bottomPiece = piece :=
        congrArg Sigma.fst bottomTaggedEdge
      have topPieceEqual : topPiece = piece :=
        congrArg Sigma.fst topTaggedEdge
      subst bottomPiece
      subst topPiece
      have bottomLocalEdge :
          (sequence.pieces piece).1.data.incidence.portEdge bottomLocalPort =
            localEdge :=
        eq_of_heq (Sigma.mk.inj_iff.mp bottomTaggedEdge).2
      have topLocalEdge :
          (sequence.pieces piece).1.data.incidence.portEdge topLocalPort =
            localEdge :=
        eq_of_heq (Sigma.mk.inj_iff.mp topTaggedEdge).2
      have localBond :
          (sequence.pieces piece).1.data.incidence.edgeForm localEdge =
            .bond := by
        have edgeName : edge = equation588GlobalEdgeSlotEquivIdentity sequence
            (Sum.inl (⟨⟨piece, localEdge⟩, survives⟩ :
              Equation588SurvivingTaggedEdge sequence)) := by
          exact bottomEdge.trans (congrArg
            (equation588GlobalEdgeSlotEquivIdentity sequence) bottomTarget)
        have rawBond := parentVia.1
        rw [edgeName, equation588CandidateRawIncidence_edgeForm_naming,
          equation588GlobalEdgeSlotForm_source] at rawBond
        exact rawBond
      let localParent :=
        (sequence.pieces piece).1.data.incidence.portAtom bottomLocalPort
      let localChild :=
        (sequence.pieces piece).1.data.incidence.portAtom topLocalPort
      have localParentVia :
          (sequence.pieces piece).1.data.incidence.ParentVia
            localEdge localParent localChild := by
        refine ⟨localBond, ?_, ?_⟩
        · rw [(sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff]
          exact ⟨bottomLocalPort, rfl, bottomSide, bottomLocalEdge⟩
        · rw [(sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff]
          exact ⟨topLocalPort, rfl, topSide, topLocalEdge⟩
      left
      refine ⟨⟨⟨piece, localEdge⟩, survives⟩, localParent,
        localChild, ?_, ?_, ?_, localParentVia⟩
      · exact bottomEdge.trans (congrArg
          (equation588GlobalEdgeSlotEquivIdentity sequence) bottomTarget)
      · exact parentName
      · exact childName
  | inr compressionOrEmpty =>
      rcases compressionOrEmpty with bond | allEmpty
      · have topTarget : equation588GlobalPortEdge topPort =
            Sum.inr (Sum.inl bond) := targetEqual.trans bottomTarget
        rcases (equation588GlobalPortEdge_eq_bond_iff bottomPort bond).mp
            bottomTarget with ⟨bottomRole, bottomPortName⟩
        rcases (equation588GlobalPortEdge_eq_bond_iff topPort bond).mp
            topTarget with ⟨topRole, topPortName⟩
        have bottomRoleName : bottomRole = .rightBottom := by
          cases bottomRole
          · rw [bottomPortName,
              equation588GlobalCompressionBoundaryPort_side] at bottomSide
            simp at bottomSide
          · rfl
        have topRoleName : topRole = .leftTop := by
          cases topRole
          · rfl
          · rw [topPortName,
              equation588GlobalCompressionBoundaryPort_side] at topSide
            simp at topSide
        subst bottomRole
        subst topRole
        right
        refine ⟨bond, ?_, ?_, ?_⟩
        · exact bottomEdge.trans (congrArg
            (equation588GlobalEdgeSlotEquivIdentity sequence) bottomTarget)
        · rw [parentName, bottomPortName]
          rfl
        · rw [childName, topPortName]
          rfl
      · exact False.elim
          (equation588GlobalPortEdge_ne_allEmpty bottomPort allEmpty bottomTarget)

theorem equation588CandidateRaw_parent_iff_classification
    (parent child : (equation588CandidateRawIncidence sequence).Atom) :
    (equation588CandidateRawIncidence sequence).Parent parent child ↔
      Equation588CandidateRawParentClassification sequence parent child := by
  constructor
  · rintro ⟨edge, parentVia⟩
    rcases equation588CandidateRaw_parentVia_classification sequence parentVia with
      source | compression
    · rcases source with
        ⟨source, localParent, localChild, _edgeName, parentName, childName,
          localParentVia⟩
      exact Or.inl
        ⟨source, localParent, localChild, parentName, childName,
          localParentVia⟩
    · rcases compression with
        ⟨bond, _edgeName, parentName, childName⟩
      exact Or.inr ⟨bond, parentName, childName⟩
  · rintro (source | compression)
    · rcases source with
        ⟨source, localParent, localChild, parentName, childName,
          localParentVia⟩
      rcases equation588CandidateRaw_exists_parentVia_of_local
          source.1.1 localParentVia with
        ⟨bottomPort, _topPort, _bottomAtom, _bottomSide, _bottomEdge,
          _topAtom, _topSide, _topEdge, rawParentVia⟩
      rw [parentName, childName]
      exact ⟨equation588CandidateRawPortTargetEdge source.1.1 bottomPort,
        rawParentVia⟩
    · rcases compression with ⟨bond, parentName, childName⟩
      rw [parentName, childName]
      exact ⟨equation588CandidateRawCompressionBondEdge bond,
        equation588CandidateRawCompressionBond_parentVia bond⟩

abbrev Equation588CandidateRawTaggedAtomPSigma :=
  Σ' piece : PositiveCumulantLayerIndex ell.1,
    (sequence.pieces piece).1.data.incidence.Atom

def equation588TaggedAtomPSigma
    (taggedAtom : Equation588TaggedAtom sequence) :
    Equation588CandidateRawTaggedAtomPSigma sequence :=
  match taggedAtom with
  | ⟨piece, localAtom⟩ => ⟨piece, localAtom⟩

def equation588CandidateRawAtomPSigma
    (rawAtom : (equation588CandidateRawIncidence sequence).Atom) :
    Equation588CandidateRawTaggedAtomPSigma sequence :=
  equation588TaggedAtomPSigma sequence
    ((equation588TaggedAtomEquivIdentity sequence).symm rawAtom)

@[simp] theorem equation588CandidateRawAtomPSigma_encoded
    (taggedAtom : Equation588TaggedAtom sequence) :
    equation588CandidateRawAtomPSigma sequence
        (equation588TaggedAtomEquivIdentity sequence taggedAtom) =
      equation588TaggedAtomPSigma sequence taggedAtom := by
  rw [equation588CandidateRawAtomPSigma,
    (equation588TaggedAtomEquivIdentity sequence).symm_apply_apply]

@[simp] theorem equation588CandidateRawAtomPSigma_source
    (piece : PositiveCumulantLayerIndex ell.1)
    (localAtom : (sequence.pieces piece).1.data.incidence.Atom) :
    equation588CandidateRawAtomPSigma sequence
        (equation588CandidateRawAtom piece localAtom) =
      (⟨piece, localAtom⟩ : Equation588CandidateRawTaggedAtomPSigma sequence) := by
  rw [equation588CandidateRawAtom,
    equation588CandidateRawAtomPSigma_encoded]
  rfl

def Equation588PieceParentStep
    (parentPiece childPiece : PositiveCumulantLayerIndex ell.1) : Prop :=
  childPiece.1 < parentPiece.1

abbrev Equation588SourceParentStep
    (piece : PositiveCumulantLayerIndex ell.1) :=
  (sequence.pieces piece).1.data.incidence.Parent

abbrev Equation588CandidateParentLex :=
  PSigma.Lex (@Equation588PieceParentStep parameters ell)
    (Equation588SourceParentStep sequence)

theorem equation588CandidateRaw_parent_mapsToLex
    {parent child : (equation588CandidateRawIncidence sequence).Atom}
    (parentStep :
      (equation588CandidateRawIncidence sequence).Parent parent child) :
    Equation588CandidateParentLex sequence
      (equation588CandidateRawAtomPSigma sequence parent)
      (equation588CandidateRawAtomPSigma sequence child) := by
  rcases (equation588CandidateRaw_parent_iff_classification
    sequence parent child).mp parentStep with source | compression
  · rcases source with
      ⟨source, localParent, localChild, parentName, childName,
        localParentVia⟩
    rw [parentName, childName,
      equation588CandidateRawAtomPSigma_source,
      equation588CandidateRawAtomPSigma_source]
    exact PSigma.Lex.right _ ⟨source.1.2, localParentVia⟩
  · rcases compression with ⟨bond, parentName, childName⟩
    rw [parentName, childName]
    rw [equation588CandidateRawCompressionBondParentAtom,
      equation588CandidateRawCompressionBondChildAtom,
      equation588CandidateRawAtomPSigma_encoded,
      equation588CandidateRawAtomPSigma_encoded]
    let run := equation588GlobalCompressionBondRun bond
    change PSigma.Lex (@Equation588PieceParentStep parameters ell)
      (Equation588SourceParentStep sequence)
      ⟨run.upper.1.1,
        (sequence.pieces run.upper.1.1).1.data.incidence.portAtom
          (equation588MaximalEmptyRunCompressionUpperPort run)⟩
      ⟨run.lower.1.1,
        (sequence.pieces run.lower.1.1).1.data.incidence.portAtom
          (equation588MaximalEmptyRunCompressionLowerPort run)⟩
    exact PSigma.Lex.left _ _ run.lower_lt_upper

theorem equation588CandidateParentLex_wellFounded :
    WellFounded (Equation588CandidateParentLex sequence) := by
  apply WellFounded.psigma_lex
  · change WellFounded ((· > ·) :
      PositiveCumulantLayerIndex ell.1 →
        PositiveCumulantLayerIndex ell.1 → Prop)
    exact @IsWellFounded.wf
      (PositiveCumulantLayerIndex ell.1) (· > ·) inferInstance
  · intro piece
    exact (sequence.pieces piece).1.wellFormed.parentAcyclic.wellFounded_parent

theorem equation588CandidateRawIncidence_parent_wellFounded :
    WellFounded (equation588CandidateRawIncidence sequence).Parent := by
  apply (equation588CandidateParentLex_wellFounded sequence).onFun
    |>.mono
  intro parent child parentStep
  exact equation588CandidateRaw_parent_mapsToLex sequence parentStep

theorem equation588CandidateRawIncidence_parentAcyclic :
    (equation588CandidateRawIncidence sequence).ParentAcyclic := by
  intro atom cycle
  exact (equation588CandidateRawIncidence_parent_wellFounded sequence).transGen
    |>.irrefl |>.irrefl atom cycle

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev Equation588CandidateParentLex :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (PSigma.{1, 1} fun (a : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) =>
              RawIncidence.Atom
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence a))))) →
            (PSigma.{1, 1} fun (a : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) =>
                RawIncidence.Atom
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence a))))) →
              Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588CandidateParentLex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateParentLex_wellFounded :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    WellFounded.{1}
      (@Equation588CandidateParentLex parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateParentLex_wellFounded parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_edgeAtAtomOnSide_exists_taggedPort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    {rawAtom :
      RawIncidence.Atom
        (@equation588CandidateRawIncidence parameters ell H
          sequence)}
    {side : Side}
    {edge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)},
    RawIncidence.EdgeAtAtomOnSide
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        rawAtom side edge →
      Exists.{1}
        fun
          (taggedPort :
            @Equation588TaggedPort parameters ell H
              sequence) =>
        Eq.{1} rawAtom
            (DFunLike.coe.{1, 1, 1}
              (@equation588TaggedAtomEquivIdentity parameters ell H
                sequence)
              (@equation588TaggedPortAtom parameters ell H
                sequence taggedPort)) ∧
          Eq.{1}
              (@equation588TaggedPortSide parameters ell H
                sequence taggedPort)
              side ∧
            Eq.{1} edge
              (DFunLike.coe.{1, 1, 1}
                (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
                  sequence)
                (@equation588GlobalPortEdge parameters ell H
                  sequence taggedPort)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_edgeAtAtomOnSide_exists_taggedPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_parent_wellFounded :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    WellFounded.{1}
      (RawIncidence.Parent
        (@equation588CandidateRawIncidence parameters ell H
          sequence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_parent_wellFounded parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_parentAcyclic :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.ParentAcyclic
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_parentAcyclic parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawParentClassification :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          RawIncidence.Atom
              (@equation588CandidateRawIncidence parameters ell H
                sequence) →
            RawIncidence.Atom
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) →
              Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588CandidateRawParentClassification parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_parent_iff_classification :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (parent child :
      RawIncidence.Atom
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    RawIncidence.Parent
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        parent child ↔
      @Equation588CandidateRawParentClassification parameters ell H
        sequence parent child :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_parent_iff_classification parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawParentViaClassification :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          RawIncidence.Edge
              (@equation588CandidateRawIncidence parameters ell H
                sequence) →
            RawIncidence.Atom
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) →
              RawIncidence.Atom
                  (@equation588CandidateRawIncidence parameters ell H
                    sequence) →
                Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588CandidateRawParentViaClassification parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_parentVia_classification :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    {edge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)}
    {parent child :
      RawIncidence.Atom
        (@equation588CandidateRawIncidence parameters ell H
          sequence)},
    RawIncidence.ParentVia
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        edge parent child →
      @Equation588CandidateRawParentViaClassification parameters ell H
        sequence edge parent child :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_parentVia_classification parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawTaggedAtomPSigma :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588CandidateRawTaggedAtomPSigma parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawAtomPSigma :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          RawIncidence.Atom
              (@equation588CandidateRawIncidence parameters ell H
                sequence) →
            @Equation588CandidateRawTaggedAtomPSigma parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawAtomPSigma parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_parent_mapsToLex :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    {parent child :
      RawIncidence.Atom
        (@equation588CandidateRawIncidence parameters ell H
          sequence)},
    RawIncidence.Parent
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        parent child →
      @Equation588CandidateParentLex parameters ell H
        sequence
        (@equation588CandidateRawAtomPSigma parameters ell H
          sequence parent)
        (@equation588CandidateRawAtomPSigma parameters ell H
          sequence child) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_parent_mapsToLex parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawAtomPSigma_source :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (localAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
      (@equation588CandidateRawAtomPSigma parameters ell H
        sequence
        (@equation588CandidateRawAtom parameters ell H
          sequence piece localAtom))
      (PSigma.mk.{1, 1} piece localAtom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawAtomPSigma_source parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588PieceParentStep :=
  @Section15StructuralEngine.Equation588PieceParentStep

noncomputable abbrev Equation588SourceParentStep :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            RawIncidence.Atom
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        piece)))) →
              RawIncidence.Atom
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece)))) →
                Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588SourceParentStep parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedAtomPSigma :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588TaggedAtom parameters ell H
              sequence →
            @Equation588CandidateRawTaggedAtomPSigma parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedAtomPSigma parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawAtomPSigma_encoded :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (taggedAtom :
      @Equation588TaggedAtom parameters ell H
        sequence),
    Eq.{1}
      (@equation588CandidateRawAtomPSigma parameters ell H
        sequence
        (DFunLike.coe.{1, 1, 1}
          (@equation588TaggedAtomEquivIdentity parameters ell H
            sequence)
          taggedAtom))
      (@equation588TaggedAtomPSigma parameters ell H
        sequence taggedAtom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawAtomPSigma_encoded parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
