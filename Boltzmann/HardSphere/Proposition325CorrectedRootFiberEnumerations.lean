module

public import Boltzmann.HardSphere.ExactDefinition320TErrorRootFiberFinite

/-!
# A separate five-field enumeration record with bounded error subcarriers

Locked source: arXiv:2408.07818v3, Proposition 3.25 and equations
(3.16)-(3.20), printed pages 33-34; Definition 3.20, pages 31-32.

This file constructs a new five-field enumeration record.  Its regular-F
field reuses the previously proved exact fixed-root enumeration; T and
certified T-error use their corrected carriers.  The two F-error fields
instead enumerate explicitly bounded subcarriers: top-layer retained caps
and truncation per-cluster caps are additional predicate conjuncts.
The record is inhabited without further numerical hypotheses because its
fields already use those restricted carriers. It is not an inhabitant of
the legacy full-family record. `Proposition325TruncationCarrierCoverage`
separately proves that the truncation caps follow from the full corrected
predicate, with equality of the literal fixed-root fibers. The F-error
carrier's additional top-layer caps remain a separate coverage obligation.

Two deliberate differences from the legacy record.

* The regular-`F`, `F^err` and `F^{trc.err}` fields use the corrected
  predicates.  The legacy predicates are not used: `IsFRepresentative` has
  provably infinite fixed-root fibers once a strict multi-layer representative
  exists, which is the defect that motivated the corrected carriers.
* The `T^err` field is indexed by a literal root carrier, like the `F`
  families, rather than by the whole quotient.  `T` itself keeps the whole
  quotient, because Definition 3.20(3) fixes its unique root label to `1` and
  the quotient is finite outright.

This is the class-enumeration half of Proposition 3.25 only.  It constructs no
integral realization, proves no equation (3.16)-(3.20), no `L1` finiteness, no
Proposition 3.25 formula or existence statement, and no estimate or rate.
Remaining dependencies include the F-error-carrier coverage and physical
source identifications as well as `MoleculeClassIntegralRealization` and the
Section 4--5 integral/formula proofs.  None is discharged by this record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

/-! ## The five corrected carriers -/

/-- Corrected regular-`F` root fiber at layer `ell`. -/
abbrev Proposition325CorrectedFRootFiber (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  ExactDefinition320FRootFiber (parameters.fParameters ell) H

/-- Corrected `F^err` root fiber at layer `ell`, under the bounded reading of
Definition 3.20(2). -/
abbrev Proposition325CorrectedFErrorRootFiber (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  ExactDefinition320FErrorRootFiber (parameters.fParameters ell) H

/-- Corrected `F^{trc.err}` root fiber at layer `ell`, under the per-cluster
reading of equation (3.7). -/
abbrev Proposition325CorrectedFTruncationErrorRootFiber
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  ExactDefinition320FTruncationErrorRootFiber (parameters.fParameters ell) H

/-- Corrected `T` class at layer `ell`. -/
abbrev Proposition325CorrectedTClass (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :=
  ExactDefinition320T (parameters.tParameters ell)

/-- Corrected `T^err` root fiber at layer `ell`. -/
abbrev Proposition325CorrectedTErrorRootFiber (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  ExactDefinition320TErrorRootFiber (parameters.tParameters ell) H

/-! ## The record and its inhabitant -/

/-- A separate five-field enumeration record: the two F-error fields use
explicitly bounded subcarriers, not the full error carriers. -/
structure Proposition325CorrectedRootFiberClassEnumerations
    (parameters : Proposition325Parameters) where
  f : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (H : Proposition325FLayerRootIndex parameters ell),
    FiniteEnumeration (Proposition325CorrectedFRootFiber parameters ell H.1)
  fError : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (s : Proposition325PositiveCardinalityIndex (parameters.A ell.1)),
    FiniteEnumeration (Proposition325CorrectedFErrorRootFiber parameters ell
      (paperParticleLabelSet s.1))
  t : ∀ ell : PositiveCumulantLayerIndex parameters.L,
    FiniteEnumeration (Proposition325CorrectedTClass parameters ell)
  tError : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (s : Proposition325PositiveCardinalityIndex (parameters.A ell.1)),
    FiniteEnumeration (Proposition325CorrectedTErrorRootFiber parameters ell
      (paperParticleLabelSet s.1))
  fTruncationError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)),
      FiniteEnumeration (Proposition325CorrectedFTruncationErrorRootFiber
        parameters ell (paperParticleLabelSet s.1))

/-- **The corrected class-enumeration record of Proposition 3.25 is
inhabited.**  Every field comes from the corresponding finiteness theorem, so
the record carries no hypothesis beyond the numerical parameters. -/
def proposition325CorrectedRootFiberClassEnumerations
    (parameters : Proposition325Parameters) :
    Proposition325CorrectedRootFiberClassEnumerations parameters where
  f ell H := exactDefinition320FRootFiberEnumeration (parameters.fParameters ell) H.1
  fError ell s := exactDefinition320FErrorRootFiberEnumeration
    (parameters.fParameters ell) (paperParticleLabelSet s.1)
  t ell := exactDefinition320TEnumerationOfParameters (parameters.tParameters ell)
  tError ell s := exactDefinition320TErrorRootFiberEnumeration
    (parameters.tParameters ell) (paperParticleLabelSet s.1)
  fTruncationError ell s := exactDefinition320FTruncationErrorRootFiberEnumeration
    (parameters.fParameters ell) (paperParticleLabelSet s.1)

/-- The regular-`F` field agrees with the premise-minimal source-exact
boundary record of equation (3.17). -/
def Proposition325CorrectedRootFiberClassEnumerations.toSourceExactF
    {parameters : Proposition325Parameters}
    (classes : Proposition325CorrectedRootFiberClassEnumerations parameters) :
    Proposition325SourceExactFRootFiberEnumerations parameters where
  f := classes.f

end

end Boltzmann.Molecule
