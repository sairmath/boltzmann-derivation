module

public import Boltzmann.Molecule.Definition320LifespanCoverageGap
public import Boltzmann.Molecule.Proposition325ExactRootFiberEnumerationBoundary

/-!
# Source-exact regular-F root-fiber boundary for Proposition 3.25

The current `Proposition325FRootFiber` uses the legacy local
`IsFRepresentative` predicate.  Its root restriction is exact, but its
representative carrier omits the all-particle-line lifespan boundary and uses
the older cluster representation.  This module therefore introduces a
parallel regular-`F` carrier for equation (3.17), built from
`ExactIsFRepresentative`, without changing the legacy API.

The root carrier remains a literal `Finset ℕ`, and the query index remains
every literal subset of `[A_ell]`.  The quotient-specific and generic
implementations are connected by an explicit fieldwise equivalence.  A
legacy enumeration can be transported only after an equivalence of every
queried fixed-root fiber is supplied explicitly; no such equivalence or
enumeration is constructed here.

Paper map: Definition 3.3, printed page 26, fixes labeled-molecule
equivalence and root labels; Definition 3.20, printed pages 31--32, defines
the regular `F` class; Definition 3.23 and Proposition 3.25 start on printed
page 33; and equation (3.17), printed page 34, retains the literal condition
`r(M) = H` with `H ⊆ [A_ell]`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- Fixed-root fiber of the corrected exact regular-`F` quotient. -/
def ExactDefinition320FRootFiber
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :=
  {moleculeClass : ExactDefinition320F parameters //
    classRootLabelSet moleculeClass = H}

/-- Insert one supplied corrected representative into the fiber over its
literal root-label set.  This proves no fiber unconditionally inhabited. -/
def ExactDefinition320FRootFiber.mk
    {parameters : MoleculeData.Definition320Parameters}
    (M : LabeledMolecule)
    (hM : MoleculeData.ExactIsFRepresentative parameters M) :
    ExactDefinition320FRootFiber parameters
      (M.labels.rootLabelSet M.data.layers) :=
  ⟨Quotient.mk _ ⟨M, hM⟩, rfl⟩

/-- Explicit fieldwise bridge from the quotient-specific corrected regular
fiber to the generic root-fiber implementation. -/
def exactDefinition320FRootFiberEquivDefinition320RootFiber
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :
    ExactDefinition320FRootFiber parameters H ≃
      Definition320RootFiber
        (MoleculeData.ExactIsFRepresentative parameters) H :=
  { toFun := fun fiber ↦ ⟨fiber.1, fiber.2⟩
    invFun := fun fiber ↦ ⟨fiber.1, fiber.2⟩
    left_inv := by
      intro fiber
      cases fiber
      rfl
    right_inv := by
      intro fiber
      cases fiber
      rfl }

/-- Source-exact regular-`F` root carrier at layer `ell`, retaining the
literal root finset from equation (3.17). -/
abbrev Proposition325SourceExactFRootFiber
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  ExactDefinition320FRootFiber (parameters.fParameters ell) H

/-- Premise-minimal source-exact enumeration boundary for the regular-`F`
sum in equation (3.17).  This record does not assert that it is inhabited. -/
structure Proposition325SourceExactFRootFiberEnumerations
    (parameters : Proposition325Parameters) where
  f : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (H : Proposition325FLayerRootIndex parameters ell),
    FiniteEnumeration
      (Proposition325SourceExactFRootFiber parameters ell H.1)

/-- The complete family of fixed-root carrier equivalences required to
transport only the legacy regular-`F` enumeration field to the source-exact
carrier.  No member of this family is constructed here. -/
abbrev Proposition325LegacyToSourceExactFRootFiberEquivalences
    (parameters : Proposition325Parameters) :=
  ∀ (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Proposition325FLayerRootIndex parameters ell),
    Proposition325FRootFiber parameters ell H.1 ≃
      Proposition325SourceExactFRootFiber parameters ell H.1

/-- Transport a complete finite enumeration through one supplied carrier
equivalence. -/
private noncomputable def FiniteEnumeration.transportEquiv
    {alpha beta : Type*} (enumeration : FiniteEnumeration alpha)
    (equivalence : alpha ≃ beta) : FiniteEnumeration beta where
  card := enumeration.card
  equiv := enumeration.equiv.trans equivalence

/-- The legacy fixed-root package yields the source-exact equation-(3.17)
enumeration premise only after every queried regular-`F` fiber equivalence is
supplied explicitly. -/
noncomputable def Proposition325ExactRootFiberClassEnumerations.toSourceExactF
    {parameters : Proposition325Parameters}
    (classes : Proposition325ExactRootFiberClassEnumerations parameters)
    (equivalences :
      Proposition325LegacyToSourceExactFRootFiberEquivalences parameters) :
    Proposition325SourceExactFRootFiberEnumerations parameters where
  f ell H := (classes.f ell H).transportEquiv (equivalences ell H)

/-- On a strict multi-layer interval, the legacy regular-`F` predicate is
not pointwise equivalent to the corrected exact predicate.  Thus the identity
representative map cannot supply the missing legacy-to-source-exact quotient
bridge by a predicate iff. -/
theorem not_forall_isFRepresentative_iff_exactIsFRepresentative
    (parameters : MoleculeData.Definition320Parameters)
    (hlt : 1 < parameters.ell) :
    ¬ ∀ M : LabeledMolecule,
      MoleculeData.IsFRepresentative parameters M ↔
        MoleculeData.ExactIsFRepresentative parameters M := by
  intro representativeIff
  obtain ⟨M, hlegacy, hnoCoverage⟩ :=
    exists_isFRepresentative_not_allParticleLinesHaveNonemptyLifespan
      parameters hlt
  exact hnoCoverage
    ((representativeIff M).mp hlegacy).allParticleLinesHaveNonemptyLifespan

end

end Boltzmann.Molecule
