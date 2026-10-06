module

public import Boltzmann.HardSphere.Equation588CandidateRawIncidence

/-!
# Equation (5.88): exact global port-target collisions

This module classifies equality of the final edge slots targeted by two tagged
source ports.  In the source branch, both literal tagged edges survive and
are equal.  In the compression branch, both ports are the explicit boundary
ports of one exact dependent global compression bond, with their two roles
retained without requiring the roles to agree.  The latter is precisely the
intentional collision between the lower occurrence's top endpoint and the
upper occurrence's bottom endpoint at one adjacent compression.

The same classification is transported to the `Identity`-implemented
candidate raw edge carrier through the explicit edge-carrier equivalence.
Every statement is pointwise; no conclusion is inferred from a cardinality
identity.

This module does not prove edge disjointness, traversal nodup,
`LinePathWellFormed`, layer or molecule data, or equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- Exact two-branch explanation for equality of final targets of two tagged
source ports.  The source branch retains both survival proofs and literal
tagged-edge equality.  The compression branch retains one exact dependent
global bond, both endpoint roles, and both tagged-port equalities; the roles
may differ, which is the intentional lower-top/upper-bottom collision. -/
def Equation588GlobalPortTargetCollision
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (first second : Equation588TaggedPort sequence) : Prop :=
  (Equation588TaggedEdgeSurvives
        (equation588TaggedPortEdge sequence first) ∧
      Equation588TaggedEdgeSurvives
        (equation588TaggedPortEdge sequence second) ∧
      equation588TaggedPortEdge sequence first =
        equation588TaggedPortEdge sequence second) ∨
    ∃ (bond : Equation588GlobalCompressionBond sequence)
        (firstRole secondRole : Equation588MatchedEndRoleTag),
      first = equation588GlobalCompressionBoundaryPort (bond, firstRole) ∧
        second =
          equation588GlobalCompressionBoundaryPort (bond, secondRole)

/-- Two tagged source ports have the same exact mathematical global edge
target if and only if they share one surviving literal source edge or are
the two (possibly equal-role) boundary ports of one exact compression bond.
No branch is recovered from a cardinality identity. -/
theorem equation588GlobalPortEdge_eq_iff_targetCollision
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (first second : Equation588TaggedPort sequence) :
    equation588GlobalPortEdge first = equation588GlobalPortEdge second ↔
      Equation588GlobalPortTargetCollision first second := by
  constructor
  · intro targetEqual
    cases firstTarget : equation588GlobalPortEdge first with
    | inl source =>
        have secondTarget : equation588GlobalPortEdge second =
            Sum.inl source := targetEqual.symm.trans firstTarget
        have firstEdgeEqual : equation588TaggedPortEdge sequence first =
            source.1 :=
          (equation588GlobalPortEdge_eq_source_iff first source).mp
            firstTarget
        have secondEdgeEqual : equation588TaggedPortEdge sequence second =
            source.1 :=
          (equation588GlobalPortEdge_eq_source_iff second source).mp
            secondTarget
        exact Or.inl ⟨by simpa [firstEdgeEqual] using source.2,
          by simpa [secondEdgeEqual] using source.2,
          firstEdgeEqual.trans secondEdgeEqual.symm⟩
    | inr compressionOrEmpty =>
        rcases compressionOrEmpty with bond | allEmpty
        · have secondTarget : equation588GlobalPortEdge second =
              Sum.inr (Sum.inl bond) := targetEqual.symm.trans firstTarget
          rcases (equation588GlobalPortEdge_eq_bond_iff
            first bond).mp firstTarget with ⟨firstRole, firstEqual⟩
          rcases (equation588GlobalPortEdge_eq_bond_iff
            second bond).mp secondTarget with ⟨secondRole, secondEqual⟩
          exact Or.inr
            ⟨bond, firstRole, secondRole, firstEqual, secondEqual⟩
        · exact False.elim
            (equation588GlobalPortEdge_ne_allEmpty first allEmpty firstTarget)
  · rintro (source | compression)
    · rcases source with ⟨firstSurvives, secondSurvives, edgeEqual⟩
      rw [equation588GlobalPortEdge_of_survives first firstSurvives,
        equation588GlobalPortEdge_of_survives second secondSurvives]
      apply congrArg Sum.inl
      apply Subtype.ext
      exact edgeEqual
    · rcases compression with
        ⟨bond, firstRole, secondRole, firstEqual, secondEqual⟩
      rw [firstEqual, secondEqual,
        equation588GlobalPortEdge_boundaryPort,
        equation588GlobalPortEdge_boundaryPort]

/-- Equality of the two `Identity`-implemented candidate raw target edges has
the same exact source-or-compression classification.  The forward direction
uses injectivity of the explicit mathematical/implementation edge-carrier
equivalence. -/
theorem equation588CandidateRawPortTargetEdge_eq_iff_targetCollision
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (first second : Equation588TaggedPort sequence) :
    equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge first) =
        equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge second) ↔
      Equation588GlobalPortTargetCollision first second := by
  constructor
  · intro rawEqual
    exact (equation588GlobalPortEdge_eq_iff_targetCollision first second).mp
      ((equation588GlobalEdgeSlotEquivIdentity sequence).injective rawEqual)
  · intro collision
    exact congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
      ((equation588GlobalPortEdge_eq_iff_targetCollision first second).mpr collision)

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev Equation588GlobalPortTargetCollision :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedPort parameters ell H
              sequence →
            @Equation588TaggedPort parameters ell H
                sequence →
              Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588GlobalPortTargetCollision parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawPortTargetEdge_eq_iff_targetCollision :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (first second :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (@equation588GlobalPortEdge parameters ell H
            sequence first))
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          (@equation588GlobalPortEdge parameters ell H
            sequence second)) ↔
      @Equation588GlobalPortTargetCollision parameters ell H
        sequence first second :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortTargetEdge_eq_iff_targetCollision parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalPortEdge_eq_iff_targetCollision :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (first second :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
        (@equation588GlobalPortEdge parameters ell H
          sequence first)
        (@equation588GlobalPortEdge parameters ell H
          sequence second) ↔
      @Equation588GlobalPortTargetCollision parameters ell H
        sequence first second :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_eq_iff_targetCollision parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
