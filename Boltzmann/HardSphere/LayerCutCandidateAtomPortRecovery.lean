module

public import Boltzmann.HardSphere.LayerCutTaggedAtomPorts
public import Boltzmann.HardSphere.Equation588CandidateMoleculeData

/-!
# Actual candidate atoms and ports recover original identities and fields

The actual candidate's finite implementation carriers are decoded through
their explicit tagged equivalences, then through the complete actual-cut
recovery maps. This supplies the actual raw atom and port equivalences
and the exact atom kind, physical layer, port side and port-to-atom squares.
It does not supply the missing edge equivalence or port-to-edge square.

Source: Definition 3.1, printed pages 25--27, Definition 3.18 on page 31,
and the layer merge (5.87)--(5.88), pages 57--58. Every original atom and
port is retained; equality of counts is not used to replace an incidence map.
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

/-- The entire actual candidate atom carrier recovers all original atoms. -/
def layerCutCandidateRawAtomEquiv :
    (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Atom ≃ M.data.incidence.Atom :=
  (equation588TaggedAtomEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).symm.trans
      (layerCutTaggedAtomEquiv parameters ell M representative)

/-- The entire actual candidate port carrier recovers all original ports. -/
def layerCutCandidateRawPortEquiv :
    (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port ≃ M.data.incidence.Port :=
  (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).symm.trans
      (layerCutTaggedPortEquiv parameters ell M representative)

/-- Every named actual candidate atom decodes to its fixed original atom. -/
@[simp] theorem layerCutCandidateRawAtomEquiv_identity
    (atom : Equation588TaggedAtom
      (layerCutExactRegularSequence parameters ell M representative)) :
    layerCutCandidateRawAtomEquiv parameters ell M representative
      (equation588TaggedAtomEquivIdentity
        (layerCutExactRegularSequence parameters ell M representative) atom) =
      layerCutTaggedAtomEquiv parameters ell M representative atom := by
  change layerCutTaggedAtomEquiv parameters ell M representative
    ((equation588TaggedAtomEquivIdentity _).symm (equation588TaggedAtomEquivIdentity _ atom)) = _
  rw [Equiv.symm_apply_apply]

/-- Every named actual candidate port decodes to its fixed original port. -/
@[simp] theorem layerCutCandidateRawPortEquiv_identity
    (port : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative)) :
    layerCutCandidateRawPortEquiv parameters ell M representative
      (equation588TaggedPortEquivIdentity
        (layerCutExactRegularSequence parameters ell M representative) port) =
      layerCutTaggedPortEquiv parameters ell M representative port := by
  change layerCutTaggedPortEquiv parameters ell M representative
    ((equation588TaggedPortEquivIdentity _).symm (equation588TaggedPortEquivIdentity _ port)) = _
  rw [Equiv.symm_apply_apply]

/-- The recovered actual raw atom has exactly the candidate's atom kind. -/
theorem layerCutCandidateRawAtomEquiv_kind
    (atom : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Atom) :
    M.data.incidence.atomKind
        (layerCutCandidateRawAtomEquiv parameters ell M representative atom) =
      (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).atomKind atom := by
  obtain ⟨tagged, rfl⟩ := (equation588TaggedAtomEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective atom
  rw [layerCutCandidateRawAtomEquiv_identity, equation588CandidateRawIncidence_atomKind_naming]
  exact layerCutTaggedAtomEquiv_kind parameters ell M representative tagged

/-- Recovery preserves the candidate's exact absolute physical atom layer. -/
theorem layerCutCandidateRawAtomEquiv_layer
    (atom : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Atom) :
    (M.data.layers.atomLayer
        (layerCutCandidateRawAtomEquiv parameters ell M representative atom)).1 =
      ((equation588CandidateMoleculeData
        (layerCutExactRegularSequence parameters ell M representative)).layers.atomLayer atom).1 := by
  obtain ⟨tagged, rfl⟩ := (equation588TaggedAtomEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective atom
  rw [layerCutCandidateRawAtomEquiv_identity, layerCutTaggedAtomEquiv_layer]
  change tagged.1.1 = ((equation588CandidateLayerData _).atomLayer
    (equation588TaggedAtomEquivIdentity _ tagged)).1
  rw [equation588CandidateAtomLayer_tagged]

/-- Every recovered actual raw port has the original top/bottom side. -/
theorem layerCutCandidateRawPortEquiv_side
    (port : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port) :
    M.data.incidence.portSide
        (layerCutCandidateRawPortEquiv parameters ell M representative port) =
      (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).portSide port := by
  obtain ⟨tagged, rfl⟩ := (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective port
  rw [layerCutCandidateRawPortEquiv_identity, equation588CandidateRawIncidence_portSide_naming]
  exact layerCutTaggedPortEquiv_side parameters ell M representative tagged

/-- Both complete raw carrier maps commute with actual port-to-atom incidence. -/
theorem layerCutCandidateRawPortEquiv_atom
    (port : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port) :
    M.data.incidence.portAtom
        (layerCutCandidateRawPortEquiv parameters ell M representative port) =
      layerCutCandidateRawAtomEquiv parameters ell M representative
        ((equation588CandidateRawIncidence
          (layerCutExactRegularSequence parameters ell M representative)).portAtom port) := by
  obtain ⟨tagged, rfl⟩ := (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective port
  rw [layerCutCandidateRawPortEquiv_identity, equation588CandidateRawIncidence_portAtom_naming,
    layerCutCandidateRawAtomEquiv_identity]
  exact (layerCutTaggedPortEquiv_atom parameters ell M representative tagged).symm

end

end Boltzmann.HardSphere
