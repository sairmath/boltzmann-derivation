module

public import Boltzmann.HardSphere.Equation588CandidateRawIncidence
public import Boltzmann.Molecule.LineTraversalSplice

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

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- The implemented raw edge naming one mathematical compression-bond slot. -/
def equation588CandidateRawCompressionBondEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    (equation588CandidateRawIncidence sequence).Edge :=
  equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inr (Sum.inl bond))

/-- The candidate parent atom is the atom of the redirected upper-occurrence
bottom port. -/
def equation588CandidateRawCompressionBondParentAtom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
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
      Section15StructuralSequence parameters ell H}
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
      Section15StructuralSequence parameters ell H}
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

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588CandidateRawCompressionBondChildAtom :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588GlobalCompressionBond parameters ell H
              sequence →
            RawIncidence.Atom
              (@equation588CandidateRawIncidence parameters ell H
                sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawCompressionBondChildAtom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawCompressionBondEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588GlobalCompressionBond parameters ell H
              sequence →
            RawIncidence.Edge
              (@equation588CandidateRawIncidence parameters ell H
                sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawCompressionBondEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawCompressionBondParentAtom :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588GlobalCompressionBond parameters ell H
              sequence →
            RawIncidence.Atom
              (@equation588CandidateRawIncidence parameters ell H
                sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawCompressionBondParentAtom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawCompressionBond_parentVia :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    RawIncidence.ParentVia
      (@equation588CandidateRawIncidence parameters ell H
        sequence)
      (@equation588CandidateRawCompressionBondEdge parameters ell H
        sequence bond)
      (@equation588CandidateRawCompressionBondParentAtom parameters ell H
        sequence bond)
      (@equation588CandidateRawCompressionBondChildAtom parameters ell H
        sequence bond) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawCompressionBond_parentVia parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
