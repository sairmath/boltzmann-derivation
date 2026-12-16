module

public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPostL1Series
public import Boltzmann.HardSphere.Proposition512Equation533ActualErrorOrbit

/-!
# Physical support of the equation-(5.38) actual-error orbit

The actual equation-(5.17) source is supported on exact error molecules with
no initial links.  Since Definition 5.11 uses structural equivalence classes,
that condition must be stated independently of a chosen quotient
representative.  This file descends `linkCount = 0` through the quotient and
proves that it agrees with the chosen normalized representative and every
non-root-permutation representative in the Remark-5.13 orbit.

For a class outside this support, the concrete post-`L1` actual raw and orbit
terms are zero solely because the total output family was extended by zero.
These conclusions are support bookkeeping; they do not assert a physical
vanishing theorem for a linked molecule.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Representative-independent quotient support -/

/-- Structural molecule equivalence preserves the number of initial links.
Only the incidence equivalence is needed; no preservation of non-root labels
is assumed. -/
private theorem labeledMoleculeIso_linkCount_eq
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    target.data.incidence.linkCount = source.data.incidence.linkCount := by
  simpa using
    (Fintype.card_congr iso.dataIso.incidenceIso.linkEquiv).symm

/-- Physical support of one Definition-5.11 exact-error class.

This is a genuine quotient lift of `linkCount = 0`.  Its coherence proof uses
the link equivalence contained in Definition-3.3 molecule equivalence, so the
predicate does not depend on `Quotient.out` or any other representative
choice. -/
def Definition511FErrorPhysicalSupport
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition511FError parameters ell s → Prop :=
  Quotient.lift
    (fun M : Definition57ExactFError parameters ell s ↦
      M.1.data.incidence.linkCount = 0)
    (by
      intro first second equivalent
      rcases equivalent with ⟨iso⟩
      apply propext
      rw [labeledMoleculeIso_linkCount_eq iso])

/-- The quotient support predicate reduces to the literal no-link condition
on every exact error representative. -/
@[simp]
theorem definition511FErrorPhysicalSupport_class_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    Definition511FErrorPhysicalSupport parameters ell s
        (definition511FErrorClass parameters ell s M) ↔
      M.1.data.incidence.linkCount = 0 :=
  Iff.rfl

/-- Any representative of a fixed Definition-5.11 class detects its
physical support by the same literal no-link condition. -/
theorem definition511FErrorPhysicalSupport_iff_representative_noLinks
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511FError parameters ell s)
    (M : Definition57ExactFError parameters ell s)
    (class_eq :
      definition511FErrorClass parameters ell s M = moleculeClass) :
    Definition511FErrorPhysicalSupport parameters ell s moleculeClass ↔
      M.1.data.incidence.linkCount = 0 := by
  rw [← class_eq]
  exact definition511FErrorPhysicalSupport_class_iff parameters ell s M

/-! ## Chosen normalized and orbit representatives -/

/-- The representative chosen for the Remark-5.13 error orbit has the
literal normalized label set. -/
theorem definition511FErrorChosenNormalizedRepresentative_normalized
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511FError parameters ell s) :
    Remark513NormalizedLabelSet
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        parameters ell s moleculeClass).1 := by
  unfold definition511FErrorRemark513ChosenNormalizedRepresentative
  exact
    definition57ExactFErrorRemark513NormalizedRepresentative_isNormalized
      parameters ell s (Quotient.out moleculeClass)

/-- The chosen normalized representative has no links exactly when its
Definition-5.11 class is physically supported. -/
theorem definition511FErrorPhysicalSupport_iff_chosenNormalized_noLinks
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511FError parameters ell s) :
    Definition511FErrorPhysicalSupport parameters ell s moleculeClass ↔
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        parameters ell s moleculeClass).1.data.incidence.linkCount = 0 := by
  exact definition511FErrorPhysicalSupport_iff_representative_noLinks
    parameters ell s moleculeClass
    (definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s moleculeClass)
    (definition511FErrorClass_chosenNormalizedRepresentative
      parameters ell s moleculeClass)

/-- The exact error representative attached to one Remark-5.13 orbit index.
It is the chosen normalized representative followed by the index's non-root
label permutation. -/
noncomputable def definition538Equation517ActualErrorOrbitExactRepresentative
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    Definition57ExactFError parameters ell s :=
  definition57ExactFErrorRelabelByNonrootPermutation parameters ell s
    (definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s index.1)
    index.2

/-- Every exact representative in the actual-error Remark-5.13 orbit remains
normalized. -/
theorem definition538Equation517ActualErrorOrbitExactRepresentative_normalized
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    Remark513NormalizedLabelSet
      (definition538Equation517ActualErrorOrbitExactRepresentative index).1 := by
  unfold definition538Equation517ActualErrorOrbitExactRepresentative
  change Remark513NormalizedLabelSet
    ((definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s index.1).1.relabelByNonrootPermutation index.2)
  rw [remark513NormalizedLabelSet_relabelByNonrootPermutation_iff]
  exact definition511FErrorChosenNormalizedRepresentative_normalized
    parameters ell s index.1

/-- Every exact actual-error orbit representative denotes exactly the class
stored in its dependent Remark-5.13 index. -/
@[simp]
theorem definition511FErrorClass_actualErrorOrbitExactRepresentative
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    definition511FErrorClass parameters ell s
        (definition538Equation517ActualErrorOrbitExactRepresentative index) =
      index.1 := by
  let chosen :=
    definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s index.1
  change definition511FErrorClass parameters ell s
      (definition57ExactFErrorRelabelByNonrootPermutation
        parameters ell s chosen index.2) = index.1
  calc
    definition511FErrorClass parameters ell s
        (definition57ExactFErrorRelabelByNonrootPermutation
          parameters ell s chosen index.2) =
        definition511FErrorClass parameters ell s chosen := by
      apply (definition511FErrorClass_eq_iff parameters ell s _ _).mpr
      exact ⟨(chosen.1.relabelByNonrootPermutationIso index.2).symm⟩
    _ = index.1 :=
      definition511FErrorClass_chosenNormalizedRepresentative
        parameters ell s index.1

/-- The chosen normalized representative satisfies the concrete actual
equation-(5.17) support predicate exactly when its quotient class is
physically supported. -/
theorem
    definition538Equation517ChosenNormalizedActualErrorPhysicalSupport_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511FError parameters ell s) :
    Definition538Equation517ActualErrorPhysicalSupport
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          parameters ell s moleculeClass) ↔
      Definition511FErrorPhysicalSupport parameters ell s moleculeClass := by
  unfold Definition538Equation517ActualErrorPhysicalSupport
  rw [and_iff_right
    (definition511FErrorChosenNormalizedRepresentative_normalized
      parameters ell s moleculeClass)]
  exact
    (definition511FErrorPhysicalSupport_iff_chosenNormalized_noLinks
      parameters ell s moleculeClass).symm

/-- Every non-root-permutation representative in the actual-error
Remark-5.13 orbit satisfies the concrete equation-(5.17) support predicate
exactly when its quotient class is physically supported. -/
theorem
    definition538Equation517ActualErrorOrbitExactRepresentative_support_iff
    {parameters : Definition57Parameters} {ell s : ℕ}
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    Definition538Equation517ActualErrorPhysicalSupport
        (definition538Equation517ActualErrorOrbitExactRepresentative index) ↔
      Definition511FErrorPhysicalSupport parameters ell s index.1 := by
  unfold Definition538Equation517ActualErrorPhysicalSupport
  rw [and_iff_right
    (definition538Equation517ActualErrorOrbitExactRepresentative_normalized
      index)]
  change
    (definition511FErrorRemark513ChosenNormalizedRepresentative
      parameters ell s index.1).1.data.incidence.linkCount = 0 ↔
      Definition511FErrorPhysicalSupport parameters ell s index.1
  exact
    (definition511FErrorPhysicalSupport_iff_chosenNormalized_noLinks
      parameters ell s index.1).symm

/-! ## Zero-extension bookkeeping on unsupported classes -/

/-- The concrete post-`L1` actual raw term is zero on an unsupported class
because its normalized orbit representative lies in the zero branch of the
total output family.  This is not a physical vanishing statement. -/
theorem definition538Equation517PostL1ActualRawTerm_eq_zero_of_unsupportedClass
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (unsupported : ¬ Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s index.1)
    (z : PaperConfiguration d s) :
    definition57ExactFErrorEquation533PostL1ActualRawTerm
        (parameters.definition57ParametersAt i) s realizations
        (definition538Equation517PostL1ActualOutput sectors)
        boundary.postL1ActualOutput_integrableFamily
        (definition538Equation517ActualErrorOrbitExactRepresentative index) z =
      0 := by
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative index
  have hasLinks : representative.1.data.incidence.linkCount ≠ 0 := by
    intro noLinks
    apply unsupported
    apply
      (definition538Equation517ActualErrorOrbitExactRepresentative_support_iff
        index).mp
    exact ⟨
      definition538Equation517ActualErrorOrbitExactRepresentative_normalized
        index,
      noLinks⟩
  unfold definition57ExactFErrorEquation533PostL1ActualRawTerm
  rw [definition538Equation517PostL1ActualOutput_of_linkCount_ne_zero
    sectors representative hasLinks]
  simp

/-- The corresponding factorial-normalized Remark-5.13 orbit term is zero
for an unsupported class, again only by the support extension. -/
theorem definition512Equation533PostL1ActualErrorOrbit_eq_zero_of_unsupportedClass
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (boundary : Definition538Equation517ActualErrorPostL1Boundary data
      decomposition analytic i family sectors realizations)
    (index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (unsupported : ¬ Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s index.1)
    (z : PaperConfiguration d s) :
    definition512Equation533PostL1ActualErrorOrbit
        (parameters.definition57ParametersAt i) s realizations
        (definition538Equation517PostL1ActualOutput sectors)
        boundary.postL1ActualOutput_integrableFamily z index = 0 := by
  have rawZero :=
    definition538Equation517PostL1ActualRawTerm_eq_zero_of_unsupportedClass
      boundary index unsupported z
  unfold definition512Equation533PostL1ActualErrorOrbit
  unfold definition511FErrorRemark513OrbitTerm
  change
    definition57ExactFErrorRemark513ExtendedPointwiseTerm
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        (definition57ExactFErrorEquation533PostL1ActualRawTerm
          (parameters.definition57ParametersAt i) s realizations
          (definition538Equation517PostL1ActualOutput sectors)
          boundary.postL1ActualOutput_integrableFamily)
        (definition538Equation517ActualErrorOrbitExactRepresentative index).1 z /
      (Nat.factorial
        ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) : ℝ) =
      0
  rw [definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe,
    rawZero, zero_div]

end

end Boltzmann.HardSphere
