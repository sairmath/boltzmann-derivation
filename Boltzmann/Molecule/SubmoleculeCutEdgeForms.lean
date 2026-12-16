module

public import Boltzmann.Molecule.SubmoleculeCutCarriers
public import Boltzmann.Molecule.AllLineAtomPrefixRawIncidence

/-!
# Induced edge forms commute with a further atom cut

The canonical form obtained by cutting the actual target again is exactly
the form obtained directly from the pulled-back original atom set. This
uses every original port and the literal internal/crossing/inherited cases.
In particular an already cut bond remains free; inherited fixed ends do
not become free. No initial-link or full-molecule isomorphism is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AtomSubmoleculeRealization
open Classical
noncomputable section

variable {ambient target : MoleculeData} {completed : AtomSubmolecule ambient}
variable (realization : AtomSubmoleculeRealization ambient target completed)

/-- Recutting the realized molecule has the SAME source-determined edge
form as directly cutting the original molecule at the pulled-back atoms. -/
theorem cut_edgeForm (selected : AtomSubmolecule target)
    (edge : RetainedSubmoleculeEdge ambient (realization.cutAtoms selected)) :
    target.allLineAtomPrefixEdgeForm selected (.inl (realization.cutEdgeEquiv selected edge)) =
      ambient.allLineAtomPrefixEdgeForm (realization.cutAtoms selected) (.inl edge) := by
  have subset := realization.cutAtoms_subset selected
  let lift : RetainedSubmoleculeEdge ambient completed := ⟨edge.1, by
    obtain ⟨port, atEdge, chosen⟩ := edge.2
    exact ⟨port, atEdge, subset chosen⟩⟩
  let mapped := realization.cutEdgeEquiv selected edge
  have mappedEq : mapped.1 = (realization.edgeEquiv lift).1 := rfl
  have portEdge (port : RetainedSubmoleculePort ambient completed) :
      target.incidence.portEdge (realization.portEquiv port) = mapped.1 ↔
        ambient.incidence.portEdge port.1 = edge.1 := by
    rw [realization.portEdge_map, mappedEq]
    constructor
    · intro equal
      exact congrArg Subtype.val (realization.edgeEquiv.injective (Subtype.ext equal))
    · intro equal
      exact congrArg (fun e => (realization.edgeEquiv e).1) (Subtype.ext equal : port.edge = lift)
  have portChosen (port : RetainedSubmoleculePort ambient completed) :
      target.incidence.portAtom (realization.portEquiv port) ∈ selected ↔
        ambient.incidence.portAtom port.1 ∈ realization.cutAtoms selected := by
    rw [realization.portAtom_map]
    exact (realization.mem_cutAtoms_iff selected port.atom).symm
  have transport (form : EdgeForm)
      (direct : AtomSubmoleculeInducedEdgeForm ambient (realization.cutAtoms selected) edge.1 form) :
      AtomSubmoleculeInducedEdgeForm target selected mapped.1 form := by
    cases direct with
    | internalBond internal =>
        have largeInternal : BondInternalToAtomSubmolecule ambient completed edge.1 :=
          ⟨internal.1, fun port atEdge => subset (internal.2 port atEdge)⟩
        apply AtomSubmoleculeInducedEdgeForm.internalBond
        refine ⟨mappedEq ▸ realization.internalBond_targetForm lift largeInternal, ?_⟩
        intro targetPort onEdge
        let original := realization.portEquiv.symm targetPort
        have atEdge : ambient.incidence.portEdge original.1 = edge.1 := by
          apply (portEdge original).mp
          simpa only [original, Equiv.apply_symm_apply] using
            (target.incidence.mem_portsOfEdge mapped.1 targetPort).mp onEdge
        have chosen := internal.2 original.1 ((ambient.incidence.mem_portsOfEdge _ _).mpr atEdge)
        have result := (portChosen original).mpr chosen
        simpa only [original, Equiv.apply_symm_apply] using result
    | crossingBond crossing =>
        by_cases allRetained : ∀ port ∈ ambient.incidence.portsOfEdge edge.1,
            ambient.incidence.portAtom port ∈ completed
        · apply AtomSubmoleculeInducedEdgeForm.crossingBond
          refine ⟨mappedEq ▸ realization.internalBond_targetForm lift ⟨crossing.1, allRetained⟩, ?_, ?_⟩
          · obtain ⟨port, onEdge, chosen⟩ := crossing.2.1
            let original : RetainedSubmoleculePort ambient completed := ⟨port, allRetained port onEdge⟩
            exact ⟨realization.portEquiv original,
              (target.incidence.mem_portsOfEdge _ _).mpr
                ((portEdge original).mpr ((ambient.incidence.mem_portsOfEdge _ _).mp onEdge)),
              (portChosen original).mpr chosen⟩
          · obtain ⟨port, onEdge, omitted⟩ := crossing.2.2
            let original : RetainedSubmoleculePort ambient completed := ⟨port, allRetained port onEdge⟩
            exact ⟨realization.portEquiv original,
              (target.incidence.mem_portsOfEdge _ _).mpr
                ((portEdge original).mpr ((ambient.incidence.mem_portsOfEdge _ _).mp onEdge)),
              fun chosen => omitted ((portChosen original).mp chosen)⟩
        · push Not at allRetained
          obtain ⟨omitted, omittedEdge, omittedAtom⟩ := allRetained
          obtain ⟨port, portAtEdge, chosen⟩ := crossing.2.1
          have largeCrossing : BondCrossesAtomSubmolecule ambient completed edge.1 :=
            ⟨crossing.1, ⟨port, portAtEdge, subset chosen⟩, ⟨omitted, omittedEdge, omittedAtom⟩⟩
          have free : target.incidence.edgeForm mapped.1 = .nonemptyEnd .free := by
            rw [mappedEq]
            exact realization.crossingBond_targetForm lift largeCrossing
          have inherited := AtomSubmoleculeInducedEdgeForm.inheritedEnd
            (data := target) (submolecule := selected) (edge := mapped.1)
            (by rw [free]; exact EdgeForm.noConfusion) mapped.2
          simpa only [free] using inherited
    | inheritedEnd notBond _ =>
        have same : target.incidence.edgeForm mapped.1 = ambient.incidence.edgeForm edge.1 := by
          rw [mappedEq]
          exact realization.inheritedEnd_targetForm lift notBond
        have inherited := AtomSubmoleculeInducedEdgeForm.inheritedEnd
          (data := target) (submolecule := selected) (edge := mapped.1)
          (by rw [same]; exact notBond) mapped.2
        simpa only [same] using inherited
  exact (target.allLineAtomPrefixEdgeForm_retained selected mapped).unique
    (transport _ (ambient.allLineAtomPrefixEdgeForm_retained (realization.cutAtoms selected) edge))

end
end Boltzmann.Molecule.AtomSubmoleculeRealization
