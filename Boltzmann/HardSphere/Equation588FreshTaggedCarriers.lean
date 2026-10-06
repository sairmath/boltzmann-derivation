module

public import Boltzmann.HardSphere.Equation588FreshPushoutLineEquiv
public import Boltzmann.HardSphere.Equation588CandidateLayerData

/-!
# Exact freshening bridges for tagged and implemented candidate carriers

Source: all molecule incidence data in Definition 3.1, printed pages
25--26, and the source-piece merge before (5.88), printed pages 57--58,
of the locked arXiv:2408.07818v3 paper.

Four explicit tagged equivalences retain both the piece index and actual
source entity. Tagged kinds, edge forms and owners, port atoms, edges,
and sides commute literally. Implemented atom, port, and link equivalences
cross both registered tagged-carrier/Identity bridges; no dependent Sigma
carrier or finite enumeration is identified implicitly. The corresponding
whole-carrier maps and exact atom layer are then proved.

The required-label kernel is explicit. This module does not yet provide
an edge-slot equivalence, full molecule isomorphism, or quotient equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Explicit fresh-to-original tagged atom equivalence, retaining the
piece index and actual source identity without identifying dependent carriers. -/
def equation588FreshTaggedAtomEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588TaggedAtom (equation588FreshSequence sequence hkernel) ≃
      Equation588TaggedAtom sequence where
  toFun entity := ⟨entity.1, entity.2⟩
  invFun entity := ⟨entity.1, entity.2⟩
  left_inv entity := by cases entity; rfl
  right_inv entity := by cases entity; rfl

@[simp] theorem equation588FreshTaggedAtomEquiv_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (entity : ((equation588FreshSequence sequence hkernel).pieces piece).1.data.incidence.Atom) :
    equation588FreshTaggedAtomEquiv sequence hkernel ⟨piece, entity⟩ =
      ⟨piece, entity⟩ := rfl

@[simp] theorem equation588FreshTaggedAtomEquiv_symm_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (entity : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588FreshTaggedAtomEquiv sequence hkernel).symm ⟨piece, entity⟩ =
      ⟨piece, entity⟩ := rfl

/-- Explicit fresh-to-original tagged port equivalence, retaining the
piece index and actual source identity without identifying dependent carriers. -/
def equation588FreshTaggedPortEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588TaggedPort (equation588FreshSequence sequence hkernel) ≃
      Equation588TaggedPort sequence where
  toFun entity := ⟨entity.1, entity.2⟩
  invFun entity := ⟨entity.1, entity.2⟩
  left_inv entity := by cases entity; rfl
  right_inv entity := by cases entity; rfl

@[simp] theorem equation588FreshTaggedPortEquiv_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (entity : ((equation588FreshSequence sequence hkernel).pieces piece).1.data.incidence.Port) :
    equation588FreshTaggedPortEquiv sequence hkernel ⟨piece, entity⟩ =
      ⟨piece, entity⟩ := rfl

@[simp] theorem equation588FreshTaggedPortEquiv_symm_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (entity : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588FreshTaggedPortEquiv sequence hkernel).symm ⟨piece, entity⟩ =
      ⟨piece, entity⟩ := rfl

/-- Explicit fresh-to-original tagged link equivalence, retaining the
piece index and actual source identity without identifying dependent carriers. -/
def equation588FreshTaggedLinkEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588TaggedLink (equation588FreshSequence sequence hkernel) ≃
      Equation588TaggedLink sequence where
  toFun entity := ⟨entity.1, entity.2⟩
  invFun entity := ⟨entity.1, entity.2⟩
  left_inv entity := by cases entity; rfl
  right_inv entity := by cases entity; rfl

@[simp] theorem equation588FreshTaggedLinkEquiv_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (entity : ((equation588FreshSequence sequence hkernel).pieces piece).1.data.incidence.Link) :
    equation588FreshTaggedLinkEquiv sequence hkernel ⟨piece, entity⟩ =
      ⟨piece, entity⟩ := rfl

@[simp] theorem equation588FreshTaggedLinkEquiv_symm_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (entity : (sequence.pieces piece).1.data.incidence.Link) :
    (equation588FreshTaggedLinkEquiv sequence hkernel).symm ⟨piece, entity⟩ =
      ⟨piece, entity⟩ := rfl

/-- Explicit fresh-to-original tagged edge equivalence, retaining the
piece index and actual source identity without identifying dependent carriers. -/
def equation588FreshTaggedEdgeEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588TaggedEdge (equation588FreshSequence sequence hkernel) ≃
      Equation588TaggedEdge sequence where
  toFun entity := ⟨entity.1, entity.2⟩
  invFun entity := ⟨entity.1, entity.2⟩
  left_inv entity := by cases entity; rfl
  right_inv entity := by cases entity; rfl

@[simp] theorem equation588FreshTaggedEdgeEquiv_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (entity : ((equation588FreshSequence sequence hkernel).pieces piece).1.data.incidence.Edge) :
    equation588FreshTaggedEdgeEquiv sequence hkernel ⟨piece, entity⟩ =
      ⟨piece, entity⟩ := rfl

@[simp] theorem equation588FreshTaggedEdgeEquiv_symm_mk
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (entity : (sequence.pieces piece).1.data.incidence.Edge) :
    (equation588FreshTaggedEdgeEquiv sequence hkernel).symm ⟨piece, entity⟩ =
      ⟨piece, entity⟩ := rfl

@[simp] theorem equation588FreshTaggedAtomEquiv_kind
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (atom : Equation588TaggedAtom (equation588FreshSequence sequence hkernel)) :
    equation588TaggedAtomKind sequence
        (equation588FreshTaggedAtomEquiv sequence hkernel atom) =
      equation588TaggedAtomKind (equation588FreshSequence sequence hkernel) atom := rfl

@[simp] theorem equation588FreshTaggedPortEquiv_atom
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (port : Equation588TaggedPort (equation588FreshSequence sequence hkernel)) :
    equation588TaggedPortAtom sequence
        (equation588FreshTaggedPortEquiv sequence hkernel port) =
      equation588FreshTaggedAtomEquiv sequence hkernel
        (equation588TaggedPortAtom (equation588FreshSequence sequence hkernel) port) := rfl

@[simp] theorem equation588FreshTaggedPortEquiv_edge
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (port : Equation588TaggedPort (equation588FreshSequence sequence hkernel)) :
    equation588TaggedPortEdge sequence
        (equation588FreshTaggedPortEquiv sequence hkernel port) =
      equation588FreshTaggedEdgeEquiv sequence hkernel
        (equation588TaggedPortEdge (equation588FreshSequence sequence hkernel) port) := rfl

@[simp] theorem equation588FreshTaggedPortEquiv_side
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (port : Equation588TaggedPort (equation588FreshSequence sequence hkernel)) :
    equation588TaggedPortSide sequence
        (equation588FreshTaggedPortEquiv sequence hkernel port) =
      equation588TaggedPortSide (equation588FreshSequence sequence hkernel) port := rfl

@[simp] theorem equation588FreshTaggedEdgeEquiv_form
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : Equation588TaggedEdge (equation588FreshSequence sequence hkernel)) :
    equation588TaggedEdgeForm sequence
        (equation588FreshTaggedEdgeEquiv sequence hkernel edge) =
      equation588TaggedEdgeForm (equation588FreshSequence sequence hkernel) edge := rfl

@[simp] theorem equation588FreshTaggedEdgeEquiv_owner
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : Equation588TaggedEdge (equation588FreshSequence sequence hkernel)) :
    equation588TaggedEdgeOwner sequence
        (equation588FreshTaggedEdgeEquiv sequence hkernel edge) =
      equation588FreshTaggedLineEquiv sequence hkernel
        (equation588TaggedEdgeOwner (equation588FreshSequence sequence hkernel) edge) := rfl

/-- The implemented atom equivalence crosses both registered tagged
carrier-to-Identity bridges; no finite enumeration is identified implicitly. -/
def equation588FreshCandidateRawAtomEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).Atom ≃
      (equation588CandidateRawIncidence sequence).Atom :=
  (equation588TaggedAtomEquivIdentity
    (equation588FreshSequence sequence hkernel)).symm.trans
      ((equation588FreshTaggedAtomEquiv sequence hkernel).trans
        (equation588TaggedAtomEquivIdentity sequence))

@[simp] theorem equation588FreshCandidateRawAtomEquiv_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (entity : Equation588TaggedAtom (equation588FreshSequence sequence hkernel)) :
    equation588FreshCandidateRawAtomEquiv sequence hkernel
        (equation588TaggedAtomEquivIdentity (equation588FreshSequence sequence hkernel) entity) =
      equation588TaggedAtomEquivIdentity sequence
        (equation588FreshTaggedAtomEquiv sequence hkernel entity) := by
  change equation588TaggedAtomEquivIdentity sequence
    (equation588FreshTaggedAtomEquiv sequence hkernel
      ((equation588TaggedAtomEquivIdentity (equation588FreshSequence sequence hkernel)).symm
        (equation588TaggedAtomEquivIdentity
          (equation588FreshSequence sequence hkernel) entity))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem equation588FreshCandidateRawAtomEquiv_symm_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (entity : Equation588TaggedAtom sequence) :
    (equation588FreshCandidateRawAtomEquiv sequence hkernel).symm
        (equation588TaggedAtomEquivIdentity sequence entity) =
      equation588TaggedAtomEquivIdentity (equation588FreshSequence sequence hkernel)
        ((equation588FreshTaggedAtomEquiv sequence hkernel).symm entity) := by
  apply (equation588FreshCandidateRawAtomEquiv sequence hkernel).injective
  rw [Equiv.apply_symm_apply,
    equation588FreshCandidateRawAtomEquiv_identity, Equiv.apply_symm_apply]

/-- The implemented port equivalence crosses both registered tagged
carrier-to-Identity bridges; no finite enumeration is identified implicitly. -/
def equation588FreshCandidateRawPortEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).Port ≃
      (equation588CandidateRawIncidence sequence).Port :=
  (equation588TaggedPortEquivIdentity
    (equation588FreshSequence sequence hkernel)).symm.trans
      ((equation588FreshTaggedPortEquiv sequence hkernel).trans
        (equation588TaggedPortEquivIdentity sequence))

@[simp] theorem equation588FreshCandidateRawPortEquiv_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (entity : Equation588TaggedPort (equation588FreshSequence sequence hkernel)) :
    equation588FreshCandidateRawPortEquiv sequence hkernel
        (equation588TaggedPortEquivIdentity (equation588FreshSequence sequence hkernel) entity) =
      equation588TaggedPortEquivIdentity sequence
        (equation588FreshTaggedPortEquiv sequence hkernel entity) := by
  change equation588TaggedPortEquivIdentity sequence
    (equation588FreshTaggedPortEquiv sequence hkernel
      ((equation588TaggedPortEquivIdentity (equation588FreshSequence sequence hkernel)).symm
        (equation588TaggedPortEquivIdentity
          (equation588FreshSequence sequence hkernel) entity))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem equation588FreshCandidateRawPortEquiv_symm_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (entity : Equation588TaggedPort sequence) :
    (equation588FreshCandidateRawPortEquiv sequence hkernel).symm
        (equation588TaggedPortEquivIdentity sequence entity) =
      equation588TaggedPortEquivIdentity (equation588FreshSequence sequence hkernel)
        ((equation588FreshTaggedPortEquiv sequence hkernel).symm entity) := by
  apply (equation588FreshCandidateRawPortEquiv sequence hkernel).injective
  rw [Equiv.apply_symm_apply,
    equation588FreshCandidateRawPortEquiv_identity, Equiv.apply_symm_apply]

/-- The implemented link equivalence crosses both registered tagged
carrier-to-Identity bridges; no finite enumeration is identified implicitly. -/
def equation588FreshCandidateRawLinkEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).Link ≃
      (equation588CandidateRawIncidence sequence).Link :=
  (equation588TaggedLinkEquivIdentity
    (equation588FreshSequence sequence hkernel)).symm.trans
      ((equation588FreshTaggedLinkEquiv sequence hkernel).trans
        (equation588TaggedLinkEquivIdentity sequence))

@[simp] theorem equation588FreshCandidateRawLinkEquiv_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (entity : Equation588TaggedLink (equation588FreshSequence sequence hkernel)) :
    equation588FreshCandidateRawLinkEquiv sequence hkernel
        (equation588TaggedLinkEquivIdentity (equation588FreshSequence sequence hkernel) entity) =
      equation588TaggedLinkEquivIdentity sequence
        (equation588FreshTaggedLinkEquiv sequence hkernel entity) := by
  change equation588TaggedLinkEquivIdentity sequence
    (equation588FreshTaggedLinkEquiv sequence hkernel
      ((equation588TaggedLinkEquivIdentity (equation588FreshSequence sequence hkernel)).symm
        (equation588TaggedLinkEquivIdentity
          (equation588FreshSequence sequence hkernel) entity))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem equation588FreshCandidateRawLinkEquiv_symm_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (entity : Equation588TaggedLink sequence) :
    (equation588FreshCandidateRawLinkEquiv sequence hkernel).symm
        (equation588TaggedLinkEquivIdentity sequence entity) =
      equation588TaggedLinkEquivIdentity (equation588FreshSequence sequence hkernel)
        ((equation588FreshTaggedLinkEquiv sequence hkernel).symm entity) := by
  apply (equation588FreshCandidateRawLinkEquiv sequence hkernel).injective
  rw [Equiv.apply_symm_apply,
    equation588FreshCandidateRawLinkEquiv_identity, Equiv.apply_symm_apply]

/-- Atom kind commutes on every actual implemented atom. -/
theorem equation588FreshCandidateRawAtomEquiv_kind
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (atom : (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).Atom) :
    (equation588CandidateRawIncidence sequence).atomKind
        (equation588FreshCandidateRawAtomEquiv sequence hkernel atom) =
      (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).atomKind atom := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedAtomEquivIdentity (equation588FreshSequence sequence hkernel)).surjective atom
  rw [equation588FreshCandidateRawAtomEquiv_identity,
    equation588CandidateRawIncidence_atomKind_naming,
    equation588CandidateRawIncidence_atomKind_naming]
  exact equation588FreshTaggedAtomEquiv_kind sequence hkernel tagged

/-- Port ownership commutes in the exact direction required by RawIncidenceIso. -/
theorem equation588FreshCandidateRawPortEquiv_atom
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (port : (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).Port) :
    (equation588CandidateRawIncidence sequence).portAtom
        (equation588FreshCandidateRawPortEquiv sequence hkernel port) =
      equation588FreshCandidateRawAtomEquiv sequence hkernel
        ((equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).portAtom port) := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedPortEquivIdentity (equation588FreshSequence sequence hkernel)).surjective port
  rw [equation588FreshCandidateRawPortEquiv_identity,
    equation588CandidateRawIncidence_portAtom_naming,
    equation588CandidateRawIncidence_portAtom_naming,
    equation588FreshCandidateRawAtomEquiv_identity]
  exact congrArg (equation588TaggedAtomEquivIdentity sequence)
    (equation588FreshTaggedPortEquiv_atom sequence hkernel tagged)

theorem equation588FreshCandidateRawPortEquiv_side
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (port : (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).Port) :
    (equation588CandidateRawIncidence sequence).portSide
        (equation588FreshCandidateRawPortEquiv sequence hkernel port) =
      (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).portSide port := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedPortEquivIdentity (equation588FreshSequence sequence hkernel)).surjective port
  rw [equation588FreshCandidateRawPortEquiv_identity,
    equation588CandidateRawIncidence_portSide_naming,
    equation588CandidateRawIncidence_portSide_naming]
  exact equation588FreshTaggedPortEquiv_side sequence hkernel tagged

/-- The absolute atom layer is unchanged after passing through both raw-atom
implementation bridges. The exact layer subtype, not just its cardinality, agrees. -/
theorem equation588FreshCandidateRawAtomEquiv_layer
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (atom : (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).Atom) :
    (equation588CandidateLayerData sequence).atomLayer
        (equation588FreshCandidateRawAtomEquiv sequence hkernel atom) =
      (equation588CandidateLayerData (equation588FreshSequence sequence hkernel)).atomLayer atom := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedAtomEquivIdentity (equation588FreshSequence sequence hkernel)).surjective atom
  rw [equation588FreshCandidateRawAtomEquiv_identity,
    equation588CandidateAtomLayer_tagged, equation588CandidateAtomLayer_tagged]
  rfl

end

end Boltzmann.HardSphere
