module

public import Boltzmann.Molecule.Proposition325GlobalFClassEnumerationObstruction

/-!
# Exact fixed-root-fiber boundary for Proposition 3.25

This production boundary replaces the three globally enumerated `F` quotient
families by exactly the fixed-root fibers used by equations (3.17), (3.18),
and (3.20):

* regular `F` is indexed by `ell` and every `H subset [A_ell]`;
* `FError` is indexed by `ell` and `1 <= s <= A_ell`, with root `[s]`;
* `FTruncationError` is indexed by `ell` and `1 <= s <= A_L`, with root
  `[s]`.  Its cardinality cap is terminal and does not become `A_ell`.

The `T` and `TError` families remain globally enumerated because their
quotient classes already have the fixed literal root set `{1}`.  Bounded-root
support is intentionally left to a separate implementation bridge: a bounded
package for either error family would ask for unused non-initial-segment
fibers.

All constructors from the legacy global package are conditional compatibility
maps.  No declaration constructs a fixed-root enumeration or an integral
realization from molecule data, proves a fixed-root fiber finite, or infers a
class-level fact from an aggregate identity.  This file does not package
`Proposition325Formulae` or `Proposition325Existence`, and it proves no
Proposition 5.18 statement, Theorem 1 statement, formula, estimate, or rate.

Paper map: Definition 3.3 on printed page 26 makes root labels literal
natural-number data preserved by the equivalence relation.  Definition 3.20
is on printed pages 31--32.  Definition 3.23 and the start of Proposition 3.25
are on printed page 33; equations (3.16)--(3.20) and Remark 3.26 are on
printed page 34.  Accordingly, every carrier below remains a literal
`Finset ℕ`.  This boundary neither passes to unlabeled molecules nor
identifies a paper carrier with `Fin s`.  In particular, it does not insert,
remove, or absorb the possible `|H|!` factor discussed in Remark 3.26.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

open scoped BigOperators ENNReal

/-! ## Exact carriers and query indices -/

/-- The literal fixed-root fiber of a Definition-3.20 quotient. -/
def Definition320RootFiber (predicate : LabeledMolecule → Prop)
    (H : Finset ℕ) :=
  {moleculeClass : Quotient (representativeSetoid predicate) //
    classRootLabelSet moleculeClass = H}

/-- Exact regular-`F` root carriers at layer `ell`. -/
abbrev Proposition325FLayerRootIndex
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :=
  {H : Finset ℕ //
    H ⊆ paperParticleLabelSet (parameters.A ell.1)}

/-- Positive paper cardinalities up to one cap. -/
abbrev Proposition325PositiveCardinalityIndex (cap : ℕ) :=
  {s : ℕ // 1 ≤ s ∧ s ≤ cap}

abbrev Proposition325FRootFiber (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  Definition320RootFiber (MoleculeData.IsFRepresentative
    (parameters.fParameters ell)) H

abbrev Proposition325FErrorRootFiber
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  Definition320RootFiber (MoleculeData.IsFErrorRepresentative
    (parameters.fParameters ell)) H

abbrev Proposition325FTruncationErrorRootFiber
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  Definition320RootFiber (MoleculeData.IsFTruncationErrorRepresentative
    (parameters.fParameters ell)) H

/-- Literal one-based paper carriers are monotone in their cardinality. -/
private theorem paperParticleLabelSet_mono {s A : ℕ} (h : s ≤ A) :
    paperParticleLabelSet s ⊆ paperParticleLabelSet A := by
  intro label hlabel
  simp only [paperParticleLabelSet, Finset.mem_Icc] at hlabel ⊢
  omega

/-- Turn an actual equation-(3.17) query into its exact layer-root index. -/
def proposition325Equation317RootIndex
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ)
    (hsA : s ≤ parameters.A ell.1) (H : PaperLabelSubset s) :
    Proposition325FLayerRootIndex parameters ell :=
  ⟨H.1, (Finset.mem_powerset.mp H.2).trans
    (paperParticleLabelSet_mono hsA)⟩

/-- Conversely, every exact regular-`F` root index is queried in (3.17), by
taking `s = A_ell`. -/
def Proposition325FLayerRootIndex.toPaperLabelSubset
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L}
    (H : Proposition325FLayerRootIndex parameters ell) :
    PaperLabelSubset (parameters.A ell.1) :=
  ⟨H.1, Finset.mem_powerset.mpr H.2⟩

/-! ## Exact finite enumerations -/

/-- Restrict a finite enumeration to one decidable subtype. -/
private noncomputable def FiniteEnumeration.subtype
    {alpha : Type*} (enumeration : FiniteEnumeration alpha)
    (predicate : alpha → Prop) : FiniteEnumeration {x : alpha // predicate x} := by
  classical
  letI : Fintype alpha :=
    Fintype.ofEquiv (Fin enumeration.card) enumeration.equiv
  exact
    { card := Fintype.card {x : alpha // predicate x}
      equiv := (Fintype.equivFin {x : alpha // predicate x}).symm }

/-! ## Premise-minimal paper-facing package -/

/-- Exact class-enumeration premises for the five sums in (3.16)--(3.20). -/
structure Proposition325ExactRootFiberClassEnumerations
    (parameters : Proposition325Parameters) where
  f : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (H : Proposition325FLayerRootIndex parameters ell),
    FiniteEnumeration (Proposition325FRootFiber parameters ell H.1)
  fError : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (s : Proposition325PositiveCardinalityIndex (parameters.A ell.1)),
    FiniteEnumeration (Proposition325FErrorRootFiber parameters ell
      (paperParticleLabelSet s.1))
  t : ∀ ell : PositiveCumulantLayerIndex parameters.L,
    FiniteEnumeration (Proposition325TClass parameters ell)
  tError : ∀ ell : PositiveCumulantLayerIndex parameters.L,
    FiniteEnumeration (Proposition325TErrorClass parameters ell)
  fTruncationError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (s : Proposition325PositiveCardinalityIndex
        (parameters.A parameters.L)),
      FiniteEnumeration (Proposition325FTruncationErrorRootFiber
        parameters ell (paperParticleLabelSet s.1))

/-- A legacy global package conditionally restricts to exactly the fibers
queried by the paper. -/
noncomputable def Proposition325ClassEnumerations.toExactRootFiber
    {parameters : Proposition325Parameters}
    (classes : Proposition325ClassEnumerations parameters) :
    Proposition325ExactRootFiberClassEnumerations parameters where
  f ell H := (classes.f ell).subtype
    (fun moleculeClass ↦ classRootLabelSet moleculeClass = H.1)
  fError ell s := (classes.fError ell).subtype
    (fun moleculeClass ↦
      classRootLabelSet moleculeClass = paperParticleLabelSet s.1)
  t := classes.t
  tError := classes.tError
  fTruncationError ell s := (classes.fTruncationError ell).subtype
    (fun moleculeClass ↦
      classRootLabelSet moleculeClass = paperParticleLabelSet s.1)

/-! ## Integral realizations and exact sums -/

/-- Integral realizations indexed by exactly the class fields above. -/
structure Proposition325ExactRootFiberIntegralRealizations
    (d : ℕ) (parameters : Proposition325Parameters)
    (fA : ApproximateOneParticleDensity d)
    (classes : Proposition325ExactRootFiberClassEnumerations parameters) where
  f : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (H : Proposition325FLayerRootIndex parameters ell)
      (i : Fin (classes.f ell H).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.f ell H).equiv i).1
  fError : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (s : Proposition325PositiveCardinalityIndex (parameters.A ell.1))
      (i : Fin (classes.fError ell s).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.fError ell s).equiv i).1
  t : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (i : Fin (classes.t ell).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.t ell).equiv i)
  tError : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (i : Fin (classes.tError ell).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.tError ell).equiv i)
  fTruncationError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (s : Proposition325PositiveCardinalityIndex
        (parameters.A parameters.L))
      (i : Fin (classes.fTruncationError ell s).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.fTruncationError ell s).equiv i).1

/-- The regular-`F` absolute root sum in (3.17), on its exact fiber. -/
def proposition325ExactFAbsoluteRootSum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ExactRootFiberClassEnumerations parameters}
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Proposition325FLayerRootIndex parameters ell)
    (z : LabelConfiguration d H.1) : ℝ :=
  ∑ i : Fin (classes.f ell H).card,
    (integrals.f ell H i).absolute
      (castLabelConfiguration ((classes.f ell H).equiv i).2.symm z)

/-- The `FError` absolute root sum in (3.18), on the exact positive initial
segment fiber. -/
def proposition325ExactFErrorAbsoluteRootSum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ExactRootFiberClassEnumerations parameters}
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A ell.1))
    (z : PaperConfiguration d s.1) : ℝ :=
  ∑ i : Fin (classes.fError ell s).card,
    (integrals.fError ell s i).absolute
      (castLabelConfiguration ((classes.fError ell s).equiv i).2.symm z)

/-- One exact-fiber `FTruncationError` class norm in (3.20). -/
def proposition325ExactFTruncationClassL1
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ExactRootFiberClassEnumerations parameters}
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex
      (parameters.A parameters.L))
    (i : Fin (classes.fTruncationError ell s).card) : ℝ≥0∞ :=
  paperConfigurationL1Norm (fun z ↦
    (integrals.fTruncationError ell s i).absolute
      (castLabelConfiguration
        ((classes.fTruncationError ell s).equiv i).2.symm z))

/-- The exact-fiber inner class sum in (3.20). -/
def proposition325ExactFTruncationErrorL1Sum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ExactRootFiberClassEnumerations parameters}
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex
      (parameters.A parameters.L)) : ℝ≥0∞ :=
  ∑ i : Fin (classes.fTruncationError ell s).card,
    proposition325ExactFTruncationClassL1 integrals ell s i

/-- The `T` sum is unchanged because its root carrier is already `{1}`. -/
def proposition325ExactTSignedSum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ExactRootFiberClassEnumerations parameters}
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (z : Boltzmann.PhasePoint d) : ℝ :=
  ∑ i : Fin (classes.t ell).card,
    (integrals.t ell i).signed
      (castLabelConfiguration
        (proposition325TClass_rootLabelSet parameters ell
          ((classes.t ell).equiv i)).symm
        (singletonOneConfiguration z))

/-- The `TError` sum likewise keeps its already-fixed global carrier. -/
def proposition325ExactTErrorAbsoluteSum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ExactRootFiberClassEnumerations parameters}
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (z : Boltzmann.PhasePoint d) : ℝ :=
  ∑ i : Fin (classes.tError ell).card,
    (integrals.tError ell i).absolute
      (castLabelConfiguration
        (proposition325TErrorClass_rootLabelSet parameters ell
          ((classes.tError ell).equiv i)).symm
        (singletonOneConfiguration z))

/-! ## Conditional legacy coherence -/

/-- Recover a realization at any class from a legacy indexed family. -/
private noncomputable def moleculeClassIntegralRealizationAt
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d}
    {predicate : LabeledMolecule → Prop}
    (classes : FiniteEnumeration
      (Quotient (representativeSetoid predicate)))
    (integrals : ∀ i : Fin classes.card,
      MoleculeClassIntegralRealization d epsilon tau fA (classes.equiv i))
    (moleculeClass : Quotient (representativeSetoid predicate)) :
    MoleculeClassIntegralRealization d epsilon tau fA moleculeClass :=
  (Equiv.piCongrLeft
    (fun moleculeClass ↦
      MoleculeClassIntegralRealization d epsilon tau fA moleculeClass)
    classes.equiv) integrals moleculeClass

private theorem moleculeClassIntegralRealizationAt_equiv
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d}
    {predicate : LabeledMolecule → Prop}
    (classes : FiniteEnumeration
      (Quotient (representativeSetoid predicate)))
    (integrals : ∀ i : Fin classes.card,
      MoleculeClassIntegralRealization d epsilon tau fA (classes.equiv i))
    (i : Fin classes.card) :
    moleculeClassIntegralRealizationAt classes integrals (classes.equiv i) =
      integrals i := by
  exact Equiv.piCongrLeft_apply_apply
    (fun moleculeClass ↦
      MoleculeClassIntegralRealization d epsilon tau fA moleculeClass)
    classes.equiv integrals i

/-- Pull a legacy integral package back to the exact restricted fibers. -/
noncomputable def Proposition325IntegralRealizations.toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes) :
    Proposition325ExactRootFiberIntegralRealizations d parameters fA
      classes.toExactRootFiber where
  f ell H i := moleculeClassIntegralRealizationAt (classes.f ell)
    (integrals.f ell) ((classes.toExactRootFiber.f ell H).equiv i).1
  fError ell s i := moleculeClassIntegralRealizationAt (classes.fError ell)
    (integrals.fError ell)
      ((classes.toExactRootFiber.fError ell s).equiv i).1
  t := integrals.t
  tError := integrals.tError
  fTruncationError ell s i :=
    moleculeClassIntegralRealizationAt (classes.fTruncationError ell)
      (integrals.fTruncationError ell)
      ((classes.toExactRootFiber.fTruncationError ell s).equiv i).1

/-- A filtered legacy sum equals the sum over its canonically enumerated
predicate subtype. -/
private theorem FiniteEnumeration.sum_ite_eq_subtype
    {alpha : Type*} {R : Type*} [AddCommMonoid R]
    (enumeration : FiniteEnumeration alpha) (predicate : alpha → Prop)
    [DecidablePred predicate]
    (value : ∀ x : alpha, predicate x → R) :
    (∑ i : Fin enumeration.card,
        if h : predicate (enumeration.equiv i) then
          value (enumeration.equiv i) h else 0) =
      ∑ i : Fin (enumeration.subtype predicate).card,
        value ((enumeration.subtype predicate).equiv i).1
          ((enumeration.subtype predicate).equiv i).2 := by
  classical
  letI : Fintype alpha :=
    Fintype.ofEquiv (Fin enumeration.card) enumeration.equiv
  calc
    (∑ i : Fin enumeration.card,
        if h : predicate (enumeration.equiv i) then
          value (enumeration.equiv i) h else 0) =
        ∑ x : alpha, if h : predicate x then value x h else 0 := by
      simpa using (enumeration.equiv.sum_comp
        (fun x ↦ if h : predicate x then value x h else 0))
    _ = ∑ x : {x : alpha // predicate x}, value x.1 x.2 := by
      apply Finset.sum_congr_set {x : alpha | predicate x}
      · intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        simp [hx]
      · intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        simp [hx]
    _ = ∑ i : Fin (enumeration.subtype predicate).card,
        value ((enumeration.subtype predicate).equiv i).1
          ((enumeration.subtype predicate).equiv i).2 :=
      ((enumeration.subtype predicate).equiv.sum_comp _).symm

/-- Conditional coherence of the old globally filtered regular-`F` sum with
the exact fixed-root sum. -/
theorem proposition325FAbsoluteRootSum_eq_toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Proposition325FLayerRootIndex parameters ell)
    (z : LabelConfiguration d H.1) :
    proposition325FAbsoluteRootSum integrals ell H.1 z =
      proposition325ExactFAbsoluteRootSum
        integrals.toExactRootFiber ell H z := by
  classical
  unfold proposition325FAbsoluteRootSum
  simp only [proposition325ExactFAbsoluteRootSum,
    Proposition325ClassEnumerations.toExactRootFiber,
    Proposition325IntegralRealizations.toExactRootFiber]
  calc
    (∑ i : Fin (classes.f ell).card,
        if hroot : classRootLabelSet ((classes.f ell).equiv i) = H.1 then
          (integrals.f ell i).absolute
            (castLabelConfiguration hroot.symm z)
        else 0) =
      ∑ i : Fin (classes.f ell).card,
        if hroot : classRootLabelSet ((classes.f ell).equiv i) = H.1 then
          (moleculeClassIntegralRealizationAt (classes.f ell)
            (integrals.f ell) ((classes.f ell).equiv i)).absolute
              (castLabelConfiguration hroot.symm z)
        else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hroot :
          classRootLabelSet ((classes.f ell).equiv i) = H.1
      · simp only [dite_eq_left hroot]
        rw [moleculeClassIntegralRealizationAt_equiv]
      · simp [hroot]
    _ = ∑ i : Fin ((classes.f ell).subtype
          (fun moleculeClass ↦ classRootLabelSet moleculeClass = H.1)).card,
        (moleculeClassIntegralRealizationAt (classes.f ell)
          (integrals.f ell)
          (((classes.f ell).subtype
            (fun moleculeClass ↦
              classRootLabelSet moleculeClass = H.1)).equiv i).1).absolute
            (castLabelConfiguration
              (((classes.f ell).subtype
                (fun moleculeClass ↦
                  classRootLabelSet moleculeClass = H.1)).equiv i).2.symm z) :=
      (classes.f ell).sum_ite_eq_subtype
        (fun moleculeClass ↦ classRootLabelSet moleculeClass = H.1)
        (fun moleculeClass hroot ↦
          (moleculeClassIntegralRealizationAt (classes.f ell)
            (integrals.f ell) moleculeClass).absolute
              (castLabelConfiguration hroot.symm z))

/-- Conditional coherence of the old globally filtered `FError` sum. -/
theorem proposition325FErrorAbsoluteRootSum_eq_toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A ell.1))
    (z : PaperConfiguration d s.1) :
    proposition325FErrorAbsoluteRootSum integrals ell s.1 z =
      proposition325ExactFErrorAbsoluteRootSum
        integrals.toExactRootFiber ell s z := by
  classical
  unfold proposition325FErrorAbsoluteRootSum
  simp only [proposition325ExactFErrorAbsoluteRootSum,
    Proposition325ClassEnumerations.toExactRootFiber,
    Proposition325IntegralRealizations.toExactRootFiber]
  calc
    (∑ i : Fin (classes.fError ell).card,
        if hroot : classRootLabelSet ((classes.fError ell).equiv i) =
            paperParticleLabelSet s.1 then
          (integrals.fError ell i).absolute
            (castLabelConfiguration hroot.symm z)
        else 0) =
      ∑ i : Fin (classes.fError ell).card,
        if hroot : classRootLabelSet ((classes.fError ell).equiv i) =
            paperParticleLabelSet s.1 then
          (moleculeClassIntegralRealizationAt (classes.fError ell)
            (integrals.fError ell)
            ((classes.fError ell).equiv i)).absolute
              (castLabelConfiguration hroot.symm z)
        else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hroot : classRootLabelSet ((classes.fError ell).equiv i) =
          paperParticleLabelSet s.1
      · simp only [dite_eq_left hroot]
        rw [moleculeClassIntegralRealizationAt_equiv]
      · simp [hroot]
    _ = ∑ i : Fin ((classes.fError ell).subtype
          (fun moleculeClass ↦ classRootLabelSet moleculeClass =
            paperParticleLabelSet s.1)).card,
        (moleculeClassIntegralRealizationAt (classes.fError ell)
          (integrals.fError ell)
          (((classes.fError ell).subtype
            (fun moleculeClass ↦ classRootLabelSet moleculeClass =
              paperParticleLabelSet s.1)).equiv i).1).absolute
            (castLabelConfiguration
              (((classes.fError ell).subtype
                (fun moleculeClass ↦ classRootLabelSet moleculeClass =
                  paperParticleLabelSet s.1)).equiv i).2.symm z) :=
      (classes.fError ell).sum_ite_eq_subtype
        (fun moleculeClass ↦ classRootLabelSet moleculeClass =
          paperParticleLabelSet s.1)
        (fun moleculeClass hroot ↦
          (moleculeClassIntegralRealizationAt (classes.fError ell)
            (integrals.fError ell) moleculeClass).absolute
              (castLabelConfiguration hroot.symm z))

/-- Conditional coherence of the old globally filtered truncation sum. -/
theorem proposition325FTruncationErrorL1Sum_eq_toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex
      (parameters.A parameters.L)) :
    proposition325FTruncationErrorL1Sum integrals ell s.1 =
      proposition325ExactFTruncationErrorL1Sum
        integrals.toExactRootFiber ell s := by
  classical
  unfold proposition325FTruncationErrorL1Sum
  unfold proposition325FTruncationClassL1
  simp only [proposition325ExactFTruncationErrorL1Sum,
    proposition325ExactFTruncationClassL1,
    Proposition325ClassEnumerations.toExactRootFiber,
    Proposition325IntegralRealizations.toExactRootFiber]
  calc
    (∑ i : Fin (classes.fTruncationError ell).card,
        if hroot : classRootLabelSet
            ((classes.fTruncationError ell).equiv i) =
              paperParticleLabelSet s.1 then
          paperConfigurationL1Norm (fun z ↦
            (integrals.fTruncationError ell i).absolute
              (castLabelConfiguration hroot.symm z))
        else 0) =
      ∑ i : Fin (classes.fTruncationError ell).card,
        if hroot : classRootLabelSet
            ((classes.fTruncationError ell).equiv i) =
              paperParticleLabelSet s.1 then
          paperConfigurationL1Norm (fun z ↦
            (moleculeClassIntegralRealizationAt
              (classes.fTruncationError ell)
              (integrals.fTruncationError ell)
              ((classes.fTruncationError ell).equiv i)).absolute
                (castLabelConfiguration hroot.symm z))
        else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hroot : classRootLabelSet
          ((classes.fTruncationError ell).equiv i) =
            paperParticleLabelSet s.1
      · simp only [dite_eq_left hroot]
        rw [moleculeClassIntegralRealizationAt_equiv]
      · simp [hroot]
    _ = ∑ i : Fin ((classes.fTruncationError ell).subtype
          (fun moleculeClass ↦ classRootLabelSet moleculeClass =
            paperParticleLabelSet s.1)).card,
        paperConfigurationL1Norm (fun z ↦
          (moleculeClassIntegralRealizationAt
            (classes.fTruncationError ell)
            (integrals.fTruncationError ell)
            (((classes.fTruncationError ell).subtype
              (fun moleculeClass ↦ classRootLabelSet moleculeClass =
                paperParticleLabelSet s.1)).equiv i).1).absolute
                  (castLabelConfiguration
                    (((classes.fTruncationError ell).subtype
                      (fun moleculeClass ↦ classRootLabelSet moleculeClass =
                        paperParticleLabelSet s.1)).equiv i).2.symm z)) :=
      (classes.fTruncationError ell).sum_ite_eq_subtype
        (fun moleculeClass ↦ classRootLabelSet moleculeClass =
          paperParticleLabelSet s.1)
        (fun moleculeClass hroot ↦
          paperConfigurationL1Norm (fun z ↦
            (moleculeClassIntegralRealizationAt
              (classes.fTruncationError ell)
              (integrals.fTruncationError ell) moleculeClass).absolute
                (castLabelConfiguration hroot.symm z)))

theorem proposition325TSignedSum_eq_toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (z : Boltzmann.PhasePoint d) :
    proposition325TSignedSum integrals ell z =
      proposition325ExactTSignedSum
        integrals.toExactRootFiber ell z := by
  rfl

theorem proposition325TErrorAbsoluteSum_eq_toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (z : Boltzmann.PhasePoint d) :
    proposition325TErrorAbsoluteSum integrals ell z =
      proposition325ExactTErrorAbsoluteSum
        integrals.toExactRootFiber ell z := by
  rfl

end

end Boltzmann.Molecule
