module

public import Boltzmann.HardSphere.Equation588FreshPushoutLineEquiv
public import Boltzmann.HardSphere.Equation588GlobalEdgeSlotCarrier
public import Boltzmann.HardSphere.Equation588FreshTaggedCarriers

/-!
# Complete edge-slot transport under coherent freshening

Source: the complete particle lines and end/bond data in Definition 3.1,
printed pages 25--26; the merge and Figure 11 before (5.88), printed
pages 57--58, of the locked arXiv:2408.07818v3 paper.

An actual occurrence-fiber equivalence transports both endpoints of every
consecutive-nonempty run, their order, nonemptiness, and all interior
emptiness witnesses. Registered gap/run equivalences then transport every
compression bond, including adjacent nonempty occurrences. Both literal
boundary-edge roles and their selected source ports commute exactly.

Consumed and surviving source edges, and all-empty lines, are equivalent
in both directions. These preserve the complete three-way final edge-slot
carrier. The actual raw-edge equivalence crosses both Identity bridges,
with exact edge-form and line-owner laws. No edge identity or ambient line
is recovered from a cardinality, and no full molecule isomorphism or
arbitrary source-class compatibility is asserted in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Every literal occurrence is transported with its exact pushout owner. -/
def equation588FreshOccurrenceEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (owner : Equation588PushoutLine (equation588FreshSequence sequence hkernel)) :
    Equation588PushoutLineOccurrence (equation588FreshSequence sequence hkernel) owner ≃
      Equation588PushoutLineOccurrence sequence
        (equation588FreshPushoutLineEquiv sequence hkernel owner) :=
  Equiv.subtypeEquiv (equation588FreshTaggedLineEquiv sequence hkernel) fun line => by
    constructor
    · intro howner
      rw [← equation588FreshPushoutLineEquiv_mk, howner]
    · intro howner
      apply (equation588FreshPushoutLineEquiv sequence hkernel).injective
      simpa only [equation588FreshPushoutLineEquiv_mk] using howner

@[simp] theorem equation588FreshOccurrenceEquiv_piece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (owner : Equation588PushoutLine (equation588FreshSequence sequence hkernel))
    (occurrence : Equation588PushoutLineOccurrence
      (equation588FreshSequence sequence hkernel) owner) :
    (equation588FreshOccurrenceEquiv sequence hkernel owner occurrence).1.1 =
      occurrence.1.1 := rfl

@[simp] theorem equation588FreshOccurrenceEquiv_symm_piece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (owner : Equation588PushoutLine (equation588FreshSequence sequence hkernel))
    (occurrence : Equation588PushoutLineOccurrence sequence
      (equation588FreshPushoutLineEquiv sequence hkernel owner)) :
    ((equation588FreshOccurrenceEquiv sequence hkernel owner).symm occurrence).1.1 =
      occurrence.1.1 := rfl

theorem equation588FreshOccurrenceEquiv_empty_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (owner : Equation588PushoutLine (equation588FreshSequence sequence hkernel))
    (occurrence : Equation588PushoutLineOccurrence
      (equation588FreshSequence sequence hkernel) owner) :
    Equation588PushoutLineOccurrenceIsEmpty
        (equation588FreshOccurrenceEquiv sequence hkernel owner occurrence) ↔
      Equation588PushoutLineOccurrenceIsEmpty occurrence := Iff.rfl

/-- The whole consecutive-nonempty run, including every interior witness,
is transported on literal occurrences rather than finite index enumerations. -/
def equation588FreshCompressionRunEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (owner : Equation588PushoutLine (equation588FreshSequence sequence hkernel)) :
    Equation588MaximalEmptyRunCompression (equation588FreshSequence sequence hkernel) owner ≃
      Equation588MaximalEmptyRunCompression sequence
        (equation588FreshPushoutLineEquiv sequence hkernel owner) where
  toFun run := {
    lower := equation588FreshOccurrenceEquiv sequence hkernel owner run.lower
    upper := equation588FreshOccurrenceEquiv sequence hkernel owner run.upper
    lower_lt_upper := run.lower_lt_upper
    lower_nonempty := run.lower_nonempty
    upper_nonempty := run.upper_nonempty
    interior_empty := by
      intro middle hlower hupper
      exact run.interior_empty
        ((equation588FreshOccurrenceEquiv sequence hkernel owner).symm middle)
        hlower hupper }
  invFun run := {
    lower := (equation588FreshOccurrenceEquiv sequence hkernel owner).symm run.lower
    upper := (equation588FreshOccurrenceEquiv sequence hkernel owner).symm run.upper
    lower_lt_upper := run.lower_lt_upper
    lower_nonempty := run.lower_nonempty
    upper_nonempty := run.upper_nonempty
    interior_empty := by
      intro middle hlower hupper
      exact run.interior_empty
        (equation588FreshOccurrenceEquiv sequence hkernel owner middle)
        hlower hupper }
  left_inv run := by
    apply equation588MaximalEmptyRunCompression_ext
    · exact (equation588FreshOccurrenceEquiv sequence hkernel owner).symm_apply_apply _
    · exact (equation588FreshOccurrenceEquiv sequence hkernel owner).symm_apply_apply _
  right_inv run := by
    apply equation588MaximalEmptyRunCompression_ext
    · exact (equation588FreshOccurrenceEquiv sequence hkernel owner).apply_symm_apply _
    · exact (equation588FreshOccurrenceEquiv sequence hkernel owner).apply_symm_apply _

/-- The registered maximal-gap/run bridges transport every global bond,
including adjacent nonempty endpoints with no strict-interior occurrence. -/
def equation588FreshGlobalCompressionBondEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588GlobalCompressionBond (equation588FreshSequence sequence hkernel) ≃
      Equation588GlobalCompressionBond sequence :=
  (equation588GlobalCompressionBondEquivLocal
    (equation588FreshSequence sequence hkernel)).trans
      ((Equiv.sigmaCongr (equation588FreshPushoutLineEquiv sequence hkernel)
        (equation588FreshCompressionRunEquiv sequence hkernel)).trans
          (equation588GlobalCompressionBondEquivLocal sequence).symm)

@[simp] theorem equation588FreshGlobalCompressionBondEquiv_owner
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (bond : Equation588GlobalCompressionBond (equation588FreshSequence sequence hkernel)) :
    (equation588FreshGlobalCompressionBondEquiv sequence hkernel bond).1 =
      equation588FreshPushoutLineEquiv sequence hkernel bond.1 := rfl

theorem equation588FreshGlobalCompressionBondEquiv_run
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (bond : Equation588GlobalCompressionBond (equation588FreshSequence sequence hkernel)) :
    equation588GlobalCompressionBondRun
        (equation588FreshGlobalCompressionBondEquiv sequence hkernel bond) =
      equation588FreshCompressionRunEquiv sequence hkernel bond.1
        (equation588GlobalCompressionBondRun bond) :=
  (equation588MaximalEmptyGapEquivCompression sequence
    (equation588FreshPushoutLineEquiv sequence hkernel bond.1)).apply_symm_apply _

/-- Both consumed endpoint roles retain their complete tagged source edges. -/
theorem equation588FreshGlobalCompressionBoundaryEdgeByRole
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (bond : Equation588GlobalCompressionBond (equation588FreshSequence sequence hkernel))
    (role : Equation588MatchedEndRoleTag) :
    equation588FreshTaggedEdgeEquiv sequence hkernel
        (equation588GlobalCompressionBoundaryEdgeByRole bond role) =
      equation588GlobalCompressionBoundaryEdgeByRole
        (equation588FreshGlobalCompressionBondEquiv sequence hkernel bond) role := by
  cases role with
  | leftTop =>
      change equation588FreshTaggedEdgeEquiv sequence hkernel
          (equation588PushoutLineOccurrenceTopEdge
            (equation588GlobalCompressionBondRun bond).lower) =
        equation588PushoutLineOccurrenceTopEdge
          (equation588GlobalCompressionBondRun
            (equation588FreshGlobalCompressionBondEquiv sequence hkernel bond)).lower
      rw [equation588FreshGlobalCompressionBondEquiv_run]
      rfl
  | rightBottom =>
      change equation588FreshTaggedEdgeEquiv sequence hkernel
          (equation588PushoutLineOccurrenceBottomEdge
            (equation588GlobalCompressionBondRun bond).upper) =
        equation588PushoutLineOccurrenceBottomEdge
          (equation588GlobalCompressionBondRun
            (equation588FreshGlobalCompressionBondEquiv sequence hkernel bond)).upper
      rw [equation588FreshGlobalCompressionBondEquiv_run]
      rfl

/-- The selected source port of each complete compression boundary is
preserved, including its literal endpoint role. -/
theorem equation588FreshGlobalCompressionBoundaryPort
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (bond : Equation588GlobalCompressionBond (equation588FreshSequence sequence hkernel))
    (role : Equation588MatchedEndRoleTag) :
    equation588FreshTaggedPortEquiv sequence hkernel
        (equation588GlobalCompressionBoundaryPort (bond, role)) =
      equation588GlobalCompressionBoundaryPort
        (equation588FreshGlobalCompressionBondEquiv sequence hkernel bond, role) := by
  apply equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
  rw [equation588FreshTaggedPortEquiv_edge,
    equation588GlobalCompressionBoundaryPort_edge,
    equation588FreshGlobalCompressionBoundaryEdgeByRole]

theorem equation588FreshTaggedEdge_consumed_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : Equation588TaggedEdge (equation588FreshSequence sequence hkernel)) :
    Equation588TaggedEdgeConsumed
        (equation588FreshTaggedEdgeEquiv sequence hkernel edge) ↔
      Equation588TaggedEdgeConsumed edge := by
  constructor
  · rintro ⟨bond, role, hnaming⟩
    obtain ⟨freshBond, rfl⟩ :=
      (equation588FreshGlobalCompressionBondEquiv sequence hkernel).surjective bond
    refine ⟨freshBond, role, ?_⟩
    apply (equation588FreshTaggedEdgeEquiv sequence hkernel).injective
    rw [equation588FreshGlobalCompressionBoundaryEdgeByRole]
    exact hnaming
  · rintro ⟨bond, role, rfl⟩
    exact ⟨equation588FreshGlobalCompressionBondEquiv sequence hkernel bond,
      role, (equation588FreshGlobalCompressionBoundaryEdgeByRole
        sequence hkernel bond role).symm⟩

theorem equation588FreshTaggedEdge_survives_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : Equation588TaggedEdge (equation588FreshSequence sequence hkernel)) :
    Equation588TaggedEdgeSurvives
        (equation588FreshTaggedEdgeEquiv sequence hkernel edge) ↔
      Equation588TaggedEdgeSurvives edge := by
  change (¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence sequence
        (equation588FreshTaggedEdgeEquiv sequence hkernel edge))) ∧
      (¬ Equation588TaggedEdgeConsumed
        (equation588FreshTaggedEdgeEquiv sequence hkernel edge)) ↔
    (¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence (equation588FreshSequence sequence hkernel) edge)) ∧
      (¬ Equation588TaggedEdgeConsumed edge)
  rw [equation588FreshTaggedEdge_consumed_iff]
  rfl

def equation588FreshSurvivingTaggedEdgeEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588SurvivingTaggedEdge (equation588FreshSequence sequence hkernel) ≃
      Equation588SurvivingTaggedEdge sequence :=
  Equiv.subtypeEquiv (equation588FreshTaggedEdgeEquiv sequence hkernel)
    (fun edge => (equation588FreshTaggedEdge_survives_iff
      sequence hkernel edge).symm)

theorem equation588FreshPushoutLine_allEmpty_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (owner : Equation588PushoutLine (equation588FreshSequence sequence hkernel)) :
    Equation588PushoutLineAllOccurrencesEmpty sequence
        (equation588FreshPushoutLineEquiv sequence hkernel owner) ↔
      Equation588PushoutLineAllOccurrencesEmpty
        (equation588FreshSequence sequence hkernel) owner := by
  constructor
  · intro hall occurrence
    exact hall (equation588FreshOccurrenceEquiv sequence hkernel owner occurrence)
  · intro hall occurrence
    exact hall ((equation588FreshOccurrenceEquiv sequence hkernel owner).symm occurrence)

def equation588FreshAllEmptyPushoutLineEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588AllEmptyPushoutLine (equation588FreshSequence sequence hkernel) ≃
      Equation588AllEmptyPushoutLine sequence :=
  Equiv.subtypeEquiv (equation588FreshPushoutLineEquiv sequence hkernel)
    (fun owner => (equation588FreshPushoutLine_allEmpty_iff
      sequence hkernel owner).symm)

/-- The exact three-way slot carrier is transported branch by branch.
Neither discarded literal empty edges nor an extra bond branch is inserted. -/
def equation588FreshGlobalEdgeSlotEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588GlobalEdgeSlot (equation588FreshSequence sequence hkernel) ≃
      Equation588GlobalEdgeSlot sequence :=
  Equiv.sumCongr (equation588FreshSurvivingTaggedEdgeEquiv sequence hkernel)
    (Equiv.sumCongr (equation588FreshGlobalCompressionBondEquiv sequence hkernel)
      (equation588FreshAllEmptyPushoutLineEquiv sequence hkernel))

theorem equation588FreshGlobalEdgeSlotEquiv_form
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : Equation588GlobalEdgeSlot (equation588FreshSequence sequence hkernel)) :
    equation588GlobalEdgeSlotForm sequence
        (equation588FreshGlobalEdgeSlotEquiv sequence hkernel edge) =
      equation588GlobalEdgeSlotForm (equation588FreshSequence sequence hkernel) edge := by
  rcases edge with source | (bond | empty) <;> rfl

theorem equation588FreshGlobalEdgeSlotEquiv_owner
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : Equation588GlobalEdgeSlot (equation588FreshSequence sequence hkernel)) :
    equation588GlobalEdgeSlotOwner sequence
        (equation588FreshGlobalEdgeSlotEquiv sequence hkernel edge) =
      equation588FreshPushoutLineEquiv sequence hkernel
        (equation588GlobalEdgeSlotOwner (equation588FreshSequence sequence hkernel) edge) := by
  rcases edge with source | (bond | empty)
  · change equation588PushoutLineMk sequence
      (equation588TaggedEdgeOwner sequence
        (equation588FreshTaggedEdgeEquiv sequence hkernel source.1)) = _
    rw [equation588FreshTaggedEdgeEquiv_owner]
    exact (equation588FreshPushoutLineEquiv_mk sequence hkernel _).symm
  · rfl
  · rfl

/-- Both registered slot/Identity bridges are crossed explicitly. -/
def equation588FreshCandidateRawEdgeEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel)).Edge ≃
      (equation588CandidateRawIncidence sequence).Edge :=
  (equation588GlobalEdgeSlotEquivIdentity
    (equation588FreshSequence sequence hkernel)).symm.trans
      ((equation588FreshGlobalEdgeSlotEquiv sequence hkernel).trans
        (equation588GlobalEdgeSlotEquivIdentity sequence))

@[simp] theorem equation588FreshCandidateRawEdgeEquiv_identity
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : Equation588GlobalEdgeSlot (equation588FreshSequence sequence hkernel)) :
    equation588FreshCandidateRawEdgeEquiv sequence hkernel
        (equation588GlobalEdgeSlotEquivIdentity (equation588FreshSequence sequence hkernel) edge) =
      equation588GlobalEdgeSlotEquivIdentity sequence
        (equation588FreshGlobalEdgeSlotEquiv sequence hkernel edge) := by
  change equation588GlobalEdgeSlotEquivIdentity sequence
    (equation588FreshGlobalEdgeSlotEquiv sequence hkernel
      ((equation588GlobalEdgeSlotEquivIdentity
        (equation588FreshSequence sequence hkernel)).symm
          (equation588GlobalEdgeSlotEquivIdentity
            (equation588FreshSequence sequence hkernel) edge))) = _
  rw [Equiv.symm_apply_apply]

theorem equation588FreshCandidateRawEdgeEquiv_edgeForm
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Edge) :
    (equation588CandidateRawIncidence sequence).edgeForm
        (equation588FreshCandidateRawEdgeEquiv sequence hkernel edge) =
      (equation588CandidateRawIncidence
        (equation588FreshSequence sequence hkernel)).edgeForm edge := by
  obtain ⟨slot, rfl⟩ := (equation588GlobalEdgeSlotEquivIdentity
    (equation588FreshSequence sequence hkernel)).surjective edge
  rw [equation588FreshCandidateRawEdgeEquiv_identity,
    equation588CandidateRawIncidence_edgeForm_naming,
    equation588CandidateRawIncidence_edgeForm_naming]
  exact equation588FreshGlobalEdgeSlotEquiv_form sequence hkernel slot

theorem equation588FreshCandidateRawEdgeEquiv_lineOfEdge
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (edge : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Edge) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588FreshCandidateRawEdgeEquiv sequence hkernel edge) =
      equation588FreshCandidateRawLineEquiv sequence hkernel
        ((equation588CandidateRawIncidence
          (equation588FreshSequence sequence hkernel)).lineOfEdge edge) := by
  obtain ⟨slot, rfl⟩ := (equation588GlobalEdgeSlotEquivIdentity
    (equation588FreshSequence sequence hkernel)).surjective edge
  rw [equation588FreshCandidateRawEdgeEquiv_identity,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588FreshCandidateRawLineEquiv_identity,
    equation588FreshGlobalEdgeSlotEquiv_owner]

end

end Boltzmann.HardSphere
