module

public import Boltzmann.Molecule.ComponentRestrictionBranchPresentation
public import Boltzmann.Molecule.Definition73PrintedVectorResidual

/-!
# Literal local factors on the actual cut outputs

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67; Definition 8.3(1), Definition 8.12(2) and
Proposition 8.14, printed pages 68--73. Complete source contexts were read.

Genuine presentations retain the same ordered ports and serial partners.
The vector residual includes the C-position time shear; its scalar companion
is radius minus epsilon. Actual history-chart identities connect these
readers to the EXISTING residual and printed flux. Each original atom
occurs once in the actual free/remainder product and ordered ordinary
integral, with the same Q and outer-dependent fixed parameters.

The cut interpretation remains C-only, not general O-segment surgery.
The ordinary profiles are not singular Delta, and an arbitrary global
profile is not asserted to factor. Unit-mass/profile-scaling and limiting
operator bridges are separate. See docs/CUT_LOCAL_FACTORS_C543.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

open Classical
open RawIncidence.Definition73AtomBranchPresentation
noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) : M.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomSecond
  bottomSecond := p.bottomFirst
  topFirst := p.topSecond
  topSecond := p.topFirst
  bottomFirst_mem := p.bottomSecond_mem
  bottomSecond_mem := p.bottomFirst_mem
  topFirst_mem := p.topSecond_mem
  topSecond_mem := p.topFirst_mem
  bottomFirst_ne_second := Ne.symm p.bottomFirst_ne_second
  topFirst_ne_second := Ne.symm p.topFirst_ne_second
  first_serial := p.second_serial
  second_serial := p.first_serial
  bottom_exhaustive port member := (p.bottom_exhaustive port member).symm
  top_exhaustive port member := (p.top_exhaustive port member).symm

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}
  (restriction : ComponentRestrictionRealization source target components)

/-- Construct a genuine target presentation which decodes to the SAME
four source ports in the SAME order. Existence and the only possible
simultaneous swap are proved, not supplied as an alignment premise. -/
def targetAtomBranchPresentation {atom : target.incidence.Atom}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val) :
    target.incidence.Definition73AtomBranchPresentation atom := by
  let candidate := (RawIncidence.Definition73AtomBranchPresentation.nonempty
    target.incidence restriction.targetWellFormed.linePathWellFormed
    restriction.targetWellFormed.atomsHaveTwoBottomPorts atom).some
  exact if Direct (restriction.sourceAtomBranchPresentation candidate) original then
    candidate else swapPresentation candidate

/-- The constructed target's inverse four-port presentation agrees with
the original literally, not just up to a branch swap or on contact. -/
theorem targetAtomBranchPresentation_source_direct {atom : target.incidence.Atom}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val) :
    Direct (restriction.sourceAtomBranchPresentation
      (restriction.targetAtomBranchPresentation original)) original := by
  unfold targetAtomBranchPresentation
  dsimp only
  split_ifs with direct
  · exact direct
  · have swapped := (direct_or_simultaneouslySwapped restriction.sourceWellFormed.linePathWellFormed
      _ original).resolve_left direct
    exact ⟨swapped.2.1, swapped.1, swapped.2.2.2, swapped.2.2.1⟩

/-- Both ordered local phase pairs of the constructed target are exactly
the original pairs under the EXISTING native component state pullback. -/
theorem targetAtomBranchPresentation_phasePairs {atom : target.incidence.Atom} {d : ℕ}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (restriction.targetAtomBranchPresentation original).incomingPhasePair
        (restriction.pullbackAllEdgeRealAssociatedState state).1 = original.incomingPhasePair state.1 ∧
      (restriction.targetAtomBranchPresentation original).outgoingPhasePair
        (restriction.pullbackAllEdgeRealAssociatedState state).1 = original.outgoingPhasePair state.1 := by
  have direct := restriction.targetAtomBranchPresentation_source_direct original
  constructor
  · exact (restriction.sourceAtomBranchPresentation_incomingPhasePair
      (restriction.targetAtomBranchPresentation original) state).symm.trans
        (incomingPhasePair_eq_of_direct direct state.1)
  · exact (restriction.sourceAtomBranchPresentation_outgoingPhasePair
      (restriction.targetAtomBranchPresentation original) state).symm.trans
        (outgoingPhasePair_eq_of_direct direct state.1)

/-- The exact printed vector residual, including the C-position shear,
is retained at EVERY state under the constructed literal presentation. -/
theorem targetAtomBranchPresentation_printedVectorResidual {atom : target.incidence.Atom} {d : ℕ}
    (original : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).val) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    definition73PrintedVectorResidual (target.incidence.atomKind atom) epsilon
        ((restriction.pullbackAllEdgeRealAssociatedState state).2 atom,
          (restriction.targetAtomBranchPresentation original).incomingPhasePair
            (restriction.pullbackAllEdgeRealAssociatedState state).1)
        ((restriction.targetAtomBranchPresentation original).outgoingPhasePair
          (restriction.pullbackAllEdgeRealAssociatedState state).1) =
      definition73PrintedVectorResidual
        (source.incidence.atomKind (restriction.atomEquiv.symm atom).val) epsilon
        (state.2 (restriction.atomEquiv.symm atom).val, original.incomingPhasePair state.1)
        (original.outgoingPhasePair state.1) := by
  have phases := restriction.targetAtomBranchPresentation_phasePairs original state
  have kind := restriction.atomKind_map (restriction.atomEquiv.symm atom)
  rw [Equiv.apply_symm_apply] at kind
  rw [phases.1, phases.2, kind]
  rfl

end
end Boltzmann.Molecule.ComponentRestrictionRealization
