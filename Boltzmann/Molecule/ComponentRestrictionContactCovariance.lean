module

public import Boltzmann.Molecule.ComponentRestrictionBranchPresentation
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# Contact covariance on genuine mixed-C/O component restrictions

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.8 and 5.14,
and Definition 7.3(1)--(2), equations (7.3)--(7.4), with
Remark 7.4(1)--(2), printed pages 25--28, 49, and 64--65.

A genuine component restriction lifts every target four-port presentation
to its original source atom, preserving both serial partners. Any other
genuine source presentation at that atom agrees directly or by one
simultaneous bottom/top swap. Thus the literal regular-contact equations
are equivalent on an arbitrary source state and its inverse-edge/atom
pullback. The actual atom-kind commuting law preserves the C OR O serial
output; no C-only specialization is used.

The printed negative-part incoming flux and the genuine radial
time-to-radius factor are separately invariant. Every real test diameter
and every all-edge/real-time state is retained. No contact, positivity,
presentation alignment, dynamics, chronology, or local-oracle premise is
added. This is not an off-contact identification of the two fluxes, a
global Jacobian, product-measure transport, or associated-integral theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

open Classical
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    {d : ℕ} {atom : target.incidence.Atom}
    (targetPresentation : target.incidence.Definition73AtomBranchPresentation atom)
    (sourcePresentation : source.incidence.Definition73AtomBranchPresentation
      (restriction.atomEquiv.symm atom).1)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)

/-- Exact regular-contact equivalence for arbitrary states and independent
genuine presentations, preserving the original C/O atom kind. -/
theorem definition73RegularContactStateSet_pullback_iff (testDiameter : ℝ) :
    restriction.pullbackAllEdgeRealAssociatedState state ∈
        targetPresentation.definition73RegularContactStateSet testDiameter ↔
      state ∈ sourcePresentation.definition73RegularContactStateSet testDiameter := by
  have sameSet := definition73RegularContactStateSet_eq_of_presentation (d := d)
    restriction.sourceWellFormed.linePathWellFormed
    (restriction.sourceAtomBranchPresentation targetPresentation)
    sourcePresentation testDiameter
  have sameKind : target.incidence.atomKind atom =
      source.incidence.atomKind (restriction.atomEquiv.symm atom).1 := by
    simpa only [Equiv.apply_symm_apply] using
      restriction.atomKind_map (restriction.atomEquiv.symm atom)
  rw [← sameSet]
  simp only [definition73RegularContactStateSet, Set.mem_ofPred_eq]
  rw [restriction.sourceAtomBranchPresentation_incomingPhasePair targetPresentation state,
    restriction.sourceAtomBranchPresentation_outgoingPhasePair targetPresentation state,
    ← sameKind]; rfl

/-- The printed incoming flux is unchanged under the exact state pullback
for any independently chosen genuine source presentation and real diameter. -/
theorem definition73IncomingFlux_pullback (testDiameter : ℝ) :
    definition73IncomingFlux testDiameter
        ((restriction.pullbackAllEdgeRealAssociatedState state).2 atom,
          targetPresentation.incomingPhasePair
            (restriction.pullbackAllEdgeRealAssociatedState state).1) =
      definition73IncomingFlux testDiameter
        (state.2 (restriction.atomEquiv.symm atom).1,
          sourcePresentation.incomingPhasePair state.1) := by
  rw [← restriction.sourceAtomBranchPresentation_incomingPhasePair targetPresentation state]
  rcases direct_or_simultaneouslySwapped restriction.sourceWellFormed.linePathWellFormed
      (restriction.sourceAtomBranchPresentation targetPresentation) sourcePresentation with
    direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct state.1]; rfl
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
    exact definition73IncomingFlux_branchSwap testDiameter
      (state.2 (restriction.atomEquiv.symm atom).1, sourcePresentation.incomingPhasePair state.1)

/-- The genuine radial factor is separately unchanged under the same
literal pullback. Both relative vectors swap together, not just the normal. -/
theorem definition73RadialFlux_pullback :
    let targetIncoming := targetPresentation.incomingPhasePair
      (restriction.pullbackAllEdgeRealAssociatedState state).1
    let sourceIncoming := sourcePresentation.incomingPhasePair state.1
    definition73RadialFlux (targetIncoming.1.1 - targetIncoming.2.1)
        (targetIncoming.1.2 - targetIncoming.2.2)
        ((restriction.pullbackAllEdgeRealAssociatedState state).2 atom) =
      definition73RadialFlux (sourceIncoming.1.1 - sourceIncoming.2.1)
        (sourceIncoming.1.2 - sourceIncoming.2.2)
        (state.2 (restriction.atomEquiv.symm atom).1) := by
  dsimp only
  rw [← restriction.sourceAtomBranchPresentation_incomingPhasePair targetPresentation state]
  rcases direct_or_simultaneouslySwapped restriction.sourceWellFormed.linePathWellFormed
      (restriction.sourceAtomBranchPresentation targetPresentation) sourcePresentation with
    direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct state.1]; rfl
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
    let incoming := sourcePresentation.incomingPhasePair state.1
    change definition73RadialFlux (incoming.2.1 - incoming.1.1)
        (incoming.2.2 - incoming.1.2) (state.2 (restriction.atomEquiv.symm atom).1) =
      definition73RadialFlux (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2) (state.2 (restriction.atomEquiv.symm atom).1)
    have positionSwap : incoming.2.1 - incoming.1.1 = -(incoming.1.1 - incoming.2.1) := by
      module
    have velocitySwap : incoming.2.2 - incoming.1.2 = -(incoming.1.2 - incoming.2.2) := by
      module
    rw [positionSwap, velocitySwap, definition73RadialFlux_neg_neg]

end

end Boltzmann.Molecule.ComponentRestrictionRealization
