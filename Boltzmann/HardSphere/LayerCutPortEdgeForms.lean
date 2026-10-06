module

public import Boltzmann.Molecule.LayerCutEdgeForms
public import Boltzmann.HardSphere.Equation588GlobalPortRedirection
public import Boltzmann.HardSphere.LayerCutCompressionBoundary
public import Boltzmann.HardSphere.LayerCutCandidateAtomPortRecovery

/-!
# Actual port-edge recovery retains original nonempty end status

An original nonbond edge meeting a selected layer retains its exact form
under the ordinary sub-molecule rule, including fixed/free status. Actual
finite port and edge names preserve that pointwise rule. If an actual
global port targets compression, its recovered original edge is a genuine
bond by the proved two-boundary bridge; hence an original nonempty end
cannot lie in that branch. The surviving branch keeps its exact local form.

Source: Definition 3.1(1b), printed pages 25--26; (5.87)--(5.88), pages
57--58; and Definition 8.1(3), pages 67--68. This is not the asymmetric
fixed/free cutting operation in Definition 8.3. No end status is inferred
from a port count, and no full edge equivalence or reverse kernel is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Actual cut port-edge form is the literal original form whenever the
original incident edge is not a bond, including its fixed/free status. -/
theorem layerCutPortEdgeForm_inherited (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (port : (data.layerCutMoleculeData h layer).incidence.Port)
    (notBond : data.incidence.edgeForm
      (data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm port).1) ≠ .bond) :
    (data.layerCutMoleculeData h layer).incidence.edgeForm
        ((data.layerCutMoleculeData h layer).incidence.portEdge port) =
      data.incidence.edgeForm
        (data.incidence.portEdge ((data.layerCutPortEquivIdentity layer).symm port).1) := by
  obtain ⟨original, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective port
  rw [Equiv.symm_apply_apply] at notBond ⊢
  change (data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).edgeForm
    ((data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)).portEdge
      (data.layerCutPortEquivIdentity layer original)) = _
  rw [data.layerCutRawIncidence_portEdge_naming, data.layerCutRawIncidence_edgeForm_naming]
  change data.layerIncidentEdgeForm layer _ = _
  exact data.layerIncidentEdgeForm_inherited layer _ notBond

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- The actual tagged port-edge form retains its original nonbond form,
through the complete fixed tagged-port recovery map. -/
theorem layerCutTaggedPortEdgeForm_inherited
    (port : Equation588TaggedPort (layerCutExactRegularSequence parameters ell M representative))
    (notBond : M.data.incidence.edgeForm
      (M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative port)) ≠ .bond) :
    equation588TaggedEdgeForm (layerCutExactRegularSequence parameters ell M representative)
        (equation588TaggedPortEdge (layerCutExactRegularSequence parameters ell M representative) port) =
      M.data.incidence.edgeForm
        (M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative port)) := by
  rcases port with ⟨k, port⟩
  exact M.data.layerCutPortEdgeForm_inherited M.wellFormed
    (layerCutSourcePhysicalLayer parameters ell M representative k) port notBond

/-- An original nonempty end cannot be a recovered compression bond.
Its actual global port target retains the same literal fixed/free status. -/
theorem layerCutGlobalPortEdgeForm_of_original_nonemptyEnd
    (port : Equation588TaggedPort (layerCutExactRegularSequence parameters ell M representative))
    (status : EndStatus)
    (form : M.data.incidence.edgeForm
      (M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative port)) =
        .nonemptyEnd status) :
    equation588GlobalEdgeSlotForm (layerCutExactRegularSequence parameters ell M representative)
      (equation588GlobalPortEdge port) = .nonemptyEnd status := by
  cases target : equation588GlobalPortEdge port with
  | inl surviving =>
      have literal := (equation588GlobalPortEdge_eq_source_iff port surviving).mp target
      change equation588TaggedEdgeForm _ surviving.1 = _
      rw [← literal]
      apply (layerCutTaggedPortEdgeForm_inherited parameters ell M representative port ?_).trans form
      rw [form]
      exact EdgeForm.noConfusion
  | inr compressionOrEmpty =>
      rcases compressionOrEmpty with bond | allEmpty
      · obtain ⟨role, rfl⟩ := (equation588GlobalPortEdge_eq_bond_iff port bond).mp target
        obtain ⟨bridge, bondForm, ports⟩ :=
          layerCutGlobalCompression_exists_sharedOriginalBond parameters ell M representative bond
        have originalBond : M.data.incidence.edgeForm
            (M.data.incidence.portEdge (layerCutTaggedPortEquiv parameters ell M representative
              (equation588GlobalCompressionBoundaryPort (bond, role)))) = .bond := by
          rw [ports role]
          exact bondForm
        rw [form] at originalBond
        exact False.elim (EdgeForm.noConfusion originalBond)
      · exact False.elim (equation588GlobalPortEdge_ne_allEmpty port allEmpty target)

/-- Every actual raw candidate port whose recovered edge is an original
nonempty end has exactly the same end form and fixed/free status. -/
theorem layerCutCandidatePortEdgeForm_of_original_nonemptyEnd
    (port : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Port)
    (status : EndStatus)
    (form : M.data.incidence.edgeForm
      (M.data.incidence.portEdge (layerCutCandidateRawPortEquiv parameters ell M representative port)) =
        .nonemptyEnd status) :
    (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).edgeForm
      ((equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).portEdge port) =
      .nonemptyEnd status := by
  obtain ⟨tagged, rfl⟩ := (equation588TaggedPortEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).surjective port
  rw [layerCutCandidateRawPortEquiv_identity] at form
  rw [equation588CandidateRawIncidence_portEdge_naming, equation588CandidateRawIncidence_edgeForm_naming]
  exact layerCutGlobalPortEdgeForm_of_original_nonemptyEnd parameters ell M representative tagged status form

end Boltzmann.HardSphere
