module

public import Boltzmann.HardSphere.LayerCutCompressionBoundary
public import Boltzmann.HardSphere.LayerCutPushoutRecovery
public import Boltzmann.HardSphere.Equation588CandidateLayerCutIsomorphism

/-!
# Actual original-cut sequences automatically have free consumed ends

The two actual ports of every compression boundary recover ONE original
bond and have distinct original physical atom layers. Applying the ordinary
submolecule rule to those genuine retained and omitted original ports proves
that each consumed end of the actual cut sequence is free. The condition is
derived from the supplied original source-exact representative; no fullness,
form-preservation certificate or isomorphism is assumed.

The final consumer instantiates the conditional other-direction physical
isomorphism for this ACTUAL image of original cutting, with both the free-end
condition and inherited-label kernel derived. No arbitrary-sequence domain
or representative-independent source quotient is asserted.

Source: complete Definition 3.1, pages 25--27; Definitions 3.18--3.20,
pages 31--32; the merge (5.87)--(5.88), pages 57--58; and the ordinary
Definition 8.1(3), complete pages 67--68, not the asymmetric Definition 8.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

private theorem originalTaggedPort_atomLayer
    (port : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative)) :
    M.data.layers.atomLayer (M.data.incidence.portAtom
      (layerCutTaggedPortEquiv parameters ell M representative port)) =
        layerCutSourcePhysicalLayer parameters ell M representative port.1 := by
  rw [← layerCutTaggedPortEquiv_atom, layerCutTaggedAtomEquiv_layer]
  rfl

private theorem originalCutPortForm_free_of_crossing
    (first second : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative))
    (bond : M.data.incidence.edgeForm (M.data.incidence.portEdge
      (layerCutTaggedPortEquiv parameters ell M representative first)) = .bond)
    (sameEdge : M.data.incidence.portEdge
      (layerCutTaggedPortEquiv parameters ell M representative second) =
      M.data.incidence.portEdge
        (layerCutTaggedPortEquiv parameters ell M representative first))
    (different : first.1 ≠ second.1) :
    equation588TaggedEdgeForm (layerCutExactRegularSequence parameters ell M representative)
      (equation588TaggedPortEdge (layerCutExactRegularSequence parameters ell M representative)
        first) = .nonemptyEnd .free := by
  let layer := layerCutSourcePhysicalLayer parameters ell M representative first.1
  let original := (M.data.layerCutPortEquivIdentity layer).symm first.2
  have omitted : M.data.layers.atomLayer (M.data.incidence.portAtom
      (layerCutTaggedPortEquiv parameters ell M representative second)) ≠ layer := by
    rw [originalTaggedPort_atomLayer]
    intro equal
    apply different
    exact ((layerCutPhysicalLayerEquiv parameters ell M representative).injective equal).symm
  have free := M.data.layerCutRawIncidence_portEdgeForm_free_of_crossing
    M.wellFormed layer (M.data.layerCutInitialLinkCount layer) original
    (layerCutTaggedPortEquiv parameters ell M representative second)
    bond sameEdge omitted
  change (M.data.layerCutRawIncidence M.wellFormed layer
    (M.data.layerCutInitialLinkCount layer)).edgeForm
    ((M.data.layerCutRawIncidence M.wellFormed layer
      (M.data.layerCutInitialLinkCount layer)).portEdge first.2) = _
  simpa only [original, Equiv.apply_symm_apply] using free

/-- Every global compression boundary of an ACTUAL original-cut sequence
has a free source-end form, derived from its two original bond incidences. -/
theorem layerCutGlobalCompressionBoundaryEdge_form_free
    (bond : Equation588GlobalCompressionBond
      (layerCutExactRegularSequence parameters ell M representative))
    (role : Equation588MatchedEndRoleTag) :
    equation588TaggedEdgeForm (layerCutExactRegularSequence parameters ell M representative)
      (equation588GlobalCompressionBoundaryEdgeByRole bond role) = .nonemptyEnd .free := by
  obtain ⟨bridge, bridgeForm, portEdges⟩ :=
    layerCutGlobalCompression_exists_sharedOriginalBond parameters ell M representative bond
  rw [← equation588GlobalCompressionBoundaryPort_edge (bond, role)]
  cases role with
  | leftTop =>
      apply originalCutPortForm_free_of_crossing parameters ell M representative
        (equation588GlobalCompressionBoundaryPort (bond, .leftTop))
        (equation588GlobalCompressionBoundaryPort (bond, .rightBottom))
      · rw [portEdges .leftTop]
        exact bridgeForm
      · exact (portEdges .rightBottom).trans (portEdges .leftTop).symm
      · intro equal
        exact (Nat.ne_of_lt (equation588GlobalCompressionBondRun bond).lower_lt_upper)
          (congrArg Subtype.val equal)
  | rightBottom =>
      apply originalCutPortForm_free_of_crossing parameters ell M representative
        (equation588GlobalCompressionBoundaryPort (bond, .rightBottom))
        (equation588GlobalCompressionBoundaryPort (bond, .leftTop))
      · rw [portEdges .rightBottom]
        exact bridgeForm
      · exact (portEdges .leftTop).trans (portEdges .rightBottom).symm
      · intro equal
        exact (Nat.ne_of_lt (equation588GlobalCompressionBondRun bond).lower_lt_upper)
          (congrArg Subtype.val equal).symm

/-- ALL consumed edges of every actual original-cut piece are free. This
supplies the precise local recovery condition without a fullness premise. -/
theorem layerCutExactRegularSequence_consumedEndsFree
    (piece : PositiveCumulantLayerIndex ell.1)
    (edge : ((layerCutExactRegularSequence parameters ell M representative).pieces piece).1.data.incidence.Edge)
    (consumed : Equation588TaggedEdgeConsumed
      (sequence := layerCutExactRegularSequence parameters ell M representative) ⟨piece, edge⟩) :
    ((layerCutExactRegularSequence parameters ell M representative).pieces piece).1.data.incidence.edgeForm
      edge = .nonemptyEnd .free := by
  obtain ⟨bond, role, equal⟩ := consumed
  change equation588TaggedEdgeForm (layerCutExactRegularSequence parameters ell M representative)
    ⟨piece, edge⟩ = _
  rw [← equal]
  exact layerCutGlobalCompressionBoundaryEdge_form_free parameters ell M representative bond role

/-- For the ACTUAL original-cut sequence, cutting its reconstructed candidate
recovers each original cut with ALL physical labels; both formerly displayed
recovery conditions are now derived from the supplied original representative. -/
def layerCutCandidateLayerCutPhysicalLabeledMoleculeIso
    (piece : PositiveCumulantLayerIndex ell.1) :
    PhysicalLabeledMoleculeIso
      ((equation588CandidateLabeledMolecule
        (layerCutExactRegularSequence parameters ell M representative)
        (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)).layerCut
          (equation588CandidatePieceLayer piece))
      (((layerCutExactRegularSequence parameters ell M representative).pieces piece).1) :=
  equation588CandidateLayerCutPhysicalLabeledMoleculeIsoOfConsumedFree
    (layerCutExactRegularSequence parameters ell M representative) piece
    (layerCutExactRegularSequence_consumedEndsFree parameters ell M representative piece)
    (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)

end

end Boltzmann.HardSphere
