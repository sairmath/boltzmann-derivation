module

public import Boltzmann.HardSphere.LayerCutCandidateAtomPortRecovery
public import Boltzmann.HardSphere.LayerCutCandidateLinkRecovery

/-!
# Actual candidate port owners recover their exact original raw lines

The original cut's exact edge and line names first identify the owner of
every actual tagged port. The total merge preserves that full pushout owner,
so the actual candidate raw port and raw line recovery maps commute with
port-edge ownership. This is pointwise on the complete port carrier and
does not assume an edge equivalence or merely compare line labels.

Source: Definitions 3.1 and 3.18, printed pages 25--27 and 31--32, and the
literal merge (5.87)--(5.88), pages 57--58. The empty-edge owner branch is
separate because an actual empty edge has no port.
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

/-- The actual tagged port's original owner is exactly the decoded original
line of its local tagged edge, through the complete fixed carrier maps. -/
theorem layerCutTaggedPort_owner
    (port : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative)) :
    (layerCutTaggedLineEquivOccurrence parameters ell M representative
      (equation588TaggedEdgeOwner
        (layerCutExactRegularSequence parameters ell M representative)
        (equation588TaggedPortEdge
          (layerCutExactRegularSequence parameters ell M representative) port))).2.1 =
      M.data.incidence.lineOfEdge
        (M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative port)) := by
  rcases port with ⟨k, port⟩
  let layer := layerCutSourcePhysicalLayer parameters ell M representative k
  obtain ⟨original, rfl⟩ := (M.data.layerCutPortEquivIdentity layer).surjective port
  have named :
      (M.data.layerCutRawIncidence M.wellFormed layer (M.data.layerCutInitialLinkCount layer)).lineOfEdge
        ((M.data.layerCutRawIncidence M.wellFormed layer (M.data.layerCutInitialLinkCount layer)).portEdge
          (M.data.layerCutPortEquivIdentity layer original)) =
      M.data.layerCutLineEquivIdentity layer (M.data.layerPortLine M.wellFormed layer original) := by
    rw [M.data.layerCutRawIncidence_portEdge_naming, M.data.layerCutRawIncidence_lineOfEdge_naming,
      M.data.layerCutEdgeLine_port]
  change ((M.data.layerCutLineEquivIdentity layer).symm
      ((M.data.layerCutRawIncidence M.wellFormed layer (M.data.layerCutInitialLinkCount layer)).lineOfEdge
        ((M.data.layerCutRawIncidence M.wellFormed layer (M.data.layerCutInitialLinkCount layer)).portEdge
          (M.data.layerCutPortEquivIdentity layer original)))).1 =
    M.data.incidence.lineOfEdge (M.data.incidence.portEdge
      ((M.data.layerCutPortEquivIdentity layer).symm
        (M.data.layerCutPortEquivIdentity layer original)).1)
  rw [named, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- Complete actual raw-port and raw-line recovery commutes with the owner
of every actual incident edge, before any full raw-edge map is supplied. -/
theorem layerCutCandidate_portOwner
    (port : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port) :
    M.data.incidence.lineOfEdge
        (M.data.incidence.portEdge
          (layerCutCandidateRawPortEquiv parameters ell M representative port)) =
      layerCutCandidateRawLineEquiv parameters ell M representative
        ((equation588CandidateRawIncidence
          (layerCutExactRegularSequence parameters ell M representative)).lineOfEdge
          ((equation588CandidateRawIncidence
            (layerCutExactRegularSequence parameters ell M representative)).portEdge port)) := by
  obtain ⟨tagged, rfl⟩ := (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective port
  rw [layerCutCandidateRawPortEquiv_identity,
    equation588CandidateRawIncidence_portEdge_naming,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588GlobalPortEdge_owner, layerCutCandidateRawLineEquiv_identity]
  exact (layerCutTaggedPort_owner parameters ell M representative tagged).symm

end

end Boltzmann.HardSphere
