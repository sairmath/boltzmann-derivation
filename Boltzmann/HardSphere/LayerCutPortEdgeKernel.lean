module

public import Boltzmann.HardSphere.LayerCutCompressionBoundary
public import Boltzmann.HardSphere.LayerCutCandidateAtomPortRecovery
public import Boltzmann.HardSphere.Equation588GlobalPortTargetCollision

/-!
# Actual merged port-edge equality reflects original edge identity

The complete global target-collision theorem separates literal equal
surviving cut edges from the two roles of one actual compression bond.
Fixed cut-edge naming reflects the first case. The actual source bridge
recovered from both genuine boundary ports proves the second case. There
is no all-empty port case, as the existing collision theorem proves.

This is the forward kernel implication for the exact port-to-edge map,
including the actual finite candidate implementation. It assumes no edge
equivalence, reverse kernel law or full incidence isomorphism. Source:
Definition 3.1, printed pages 25--27, and (5.87)--(5.88), pages 57--58.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Equality of two actual cut port edges reflects their exact original
edge identities through the complete fixed edge and port naming maps. -/
theorem layerCutPortEdge_eq_of_named_eq (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : (data.layerCutMoleculeData h layer).incidence.Port)
    (same : (data.layerCutMoleculeData h layer).incidence.portEdge first =
      (data.layerCutMoleculeData h layer).incidence.portEdge second) :
    data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm first).1 =
      data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm second).1 := by
  obtain ⟨firstOriginal, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective first
  obtain ⟨secondOriginal, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective second
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portEdge _ =
    (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portEdge _ at same
  rw [data.layerCutRawIncidence_portEdge_naming, data.layerCutRawIncidence_portEdge_naming] at same
  have named := (data.layerCutEdgeEquivIdentity layer).injective same
  exact congrArg (fun edge : data.LayerIncidentEdge layer => edge.1) (Sum.inl.inj named)

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- Literal equal tagged cut edges decode to equal original port edges,
without requiring survival or replacing edge identity by an owner law. -/
theorem layerCutTaggedPortEdge_eq_implies_originalPortEdge_eq
    (first second : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative))
    (same : equation588TaggedPortEdge
        (layerCutExactRegularSequence parameters ell M representative) first =
      equation588TaggedPortEdge
        (layerCutExactRegularSequence parameters ell M representative) second) :
    M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative first) =
      M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative second) := by
  rcases first with ⟨firstIndex, first⟩
  rcases second with ⟨secondIndex, second⟩
  have indexEq : firstIndex = secondIndex := congrArg Sigma.fst same
  subst secondIndex
  have edgeEq := eq_of_heq (Sigma.mk.inj_iff.mp same).2
  exact M.data.layerCutPortEdge_eq_of_named_eq M.wellFormed
    (layerCutSourcePhysicalLayer parameters ell M representative firstIndex) first second edgeEq

/-- Every equality of actual mathematical global port targets reflects
to exact original edge identity, including both roles of compression. -/
theorem layerCutGlobalPortEdge_eq_implies_originalPortEdge_eq
    (first second : Equation588TaggedPort
      (layerCutExactRegularSequence parameters ell M representative))
    (same : equation588GlobalPortEdge first = equation588GlobalPortEdge second) :
    M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative first) =
      M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative second) := by
  rcases (equation588GlobalPortEdge_eq_iff_targetCollision first second).mp same with
    ⟨_, _, literal⟩ | ⟨bond, firstRole, secondRole, rfl, rfl⟩
  · exact layerCutTaggedPortEdge_eq_implies_originalPortEdge_eq
      parameters ell M representative first second literal
  · obtain ⟨_, _, ports⟩ := layerCutGlobalCompression_exists_sharedOriginalBond
      parameters ell M representative bond
    exact (ports firstRole).trans (ports secondRole).symm

/-- The same forward kernel law holds for ALL actual candidate raw ports,
crossing both finite implementation equivalences without a raw-edge map. -/
theorem layerCutCandidate_portEdge_eq_implies_originalPortEdge_eq
    (first second : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port)
    (same : (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).portEdge first =
      (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).portEdge second) :
    M.data.incidence.portEdge (layerCutCandidateRawPortEquiv parameters ell M representative first) =
      M.data.incidence.portEdge (layerCutCandidateRawPortEquiv parameters ell M representative second) := by
  obtain ⟨firstTagged, rfl⟩ := (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective first
  obtain ⟨secondTagged, rfl⟩ := (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective second
  rw [equation588CandidateRawIncidence_portEdge_naming,
    equation588CandidateRawIncidence_portEdge_naming] at same
  rw [layerCutCandidateRawPortEquiv_identity, layerCutCandidateRawPortEquiv_identity]
  exact layerCutGlobalPortEdge_eq_implies_originalPortEdge_eq
    parameters ell M representative firstTagged secondTagged
      ((equation588GlobalEdgeSlotEquivIdentity
        (layerCutExactRegularSequence parameters ell M representative)).injective same)

end Boltzmann.HardSphere
