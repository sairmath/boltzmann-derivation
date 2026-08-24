import Boltzmann.HardSphere.Equation588CandidateRawIncidence
import Boltzmann.Molecule.LineTraversalSplice

/-!
# Equation (5.88): compression-bond traversal boundary

This module names the candidate raw edge and endpoint atoms of one exact
equation-(5.88) compression bond.  The two already redirected source ports
give a pointwise `RawIncidence.ParentVia` certificate: the upper occurrence's
bottom-port atom is the parent and the lower occurrence's top-port atom is the
child.  No endpoint fact is recovered from an aggregate arity identity.

Together with `LineTraversalSplice`, this is only local traversal
infrastructure.  It does not prove edge- or atom-list nodup, full line-edge
fiber coverage, `LineEndWellFormed`, `LinePathWellFormed`, layer data, a
molecule package, or equation (5.88).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The implemented raw edge naming one mathematical compression-bond slot. -/
def equation588CandidateRawCompressionBondEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    (equation588CandidateRawIncidence sequence).Edge :=
  equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inr (Sum.inl bond))

/-- The candidate parent atom is the atom of the redirected upper-occurrence
bottom port. -/
def equation588CandidateRawCompressionBondParentAtom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    (equation588CandidateRawIncidence sequence).Atom :=
  equation588TaggedAtomEquivIdentity sequence
    (equation588TaggedPortAtom sequence
      (equation588GlobalCompressionBoundaryPort (bond, .rightBottom)))

/-- The candidate child atom is the atom of the redirected lower-occurrence
top port. -/
def equation588CandidateRawCompressionBondChildAtom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    (equation588CandidateRawIncidence sequence).Atom :=
  equation588TaggedAtomEquivIdentity sequence
    (equation588TaggedPortAtom sequence
      (equation588GlobalCompressionBoundaryPort (bond, .leftTop)))

/-- The new compression edge is pointwise an oriented parent bond from the
upper occurrence's bottom-port atom to the lower occurrence's top-port atom.
Both incidences use the exact redirected source ports. -/
theorem equation588CandidateRawCompressionBond_parentVia
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    (equation588CandidateRawIncidence sequence).ParentVia
      (equation588CandidateRawCompressionBondEdge bond)
      (equation588CandidateRawCompressionBondParentAtom bond)
      (equation588CandidateRawCompressionBondChildAtom bond) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [equation588CandidateRawCompressionBondEdge,
      equation588CandidateRawIncidence_edgeForm_naming,
      equation588GlobalEdgeSlotForm_bond]
  · rw [(equation588CandidateRawIncidence sequence).edgeAtAtomOnSide_iff]
    let port := equation588GlobalCompressionBoundaryPort
      (bond, Equation588MatchedEndRoleTag.rightBottom)
    refine ⟨equation588TaggedPortEquivIdentity sequence port, ?_, ?_, ?_⟩
    · rw [equation588CandidateRawIncidence_portAtom_naming]
      rfl
    · rw [equation588CandidateRawIncidence_portSide_naming,
        equation588GlobalPortEdge_boundaryPort_side]
    · rw [equation588CandidateRawIncidence_portEdge_naming,
        equation588GlobalPortEdge_boundaryPort]
      rfl
  · rw [(equation588CandidateRawIncidence sequence).edgeAtAtomOnSide_iff]
    let port := equation588GlobalCompressionBoundaryPort
      (bond, Equation588MatchedEndRoleTag.leftTop)
    refine ⟨equation588TaggedPortEquivIdentity sequence port, ?_, ?_, ?_⟩
    · rw [equation588CandidateRawIncidence_portAtom_naming]
      rfl
    · rw [equation588CandidateRawIncidence_portSide_naming,
        equation588GlobalPortEdge_boundaryPort_side]
    · rw [equation588CandidateRawIncidence_portEdge_naming,
        equation588GlobalPortEdge_boundaryPort]
      rfl

end

end Boltzmann.HardSphere
