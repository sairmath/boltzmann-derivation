module

public import Boltzmann.HardSphere.Proposition325CorrectedRootFiberEnumerations
public import Boltzmann.Molecule.Proposition325ExactRootFiberFormula

/-!
# Proposition 3.25 on the corrected carriers

Locked source: arXiv:2408.07818v3, Proposition 3.25 and equations
(3.14)-(3.20), printed pages 33-34; Definition 3.20, printed pages 31-32.

The legacy route to equations (3.16)-(3.20) sums over the Definition-3.20
families built on `IsFRepresentative`, whose fixed-root fibers are provably
infinite once a strict multi-layer representative exists.  The corrected
carriers `Exact*` have finite fixed-root fibers, and
`proposition325CorrectedRootFiberClassEnumerations` inhabits their
class-enumeration record unconditionally.  Until now that record had no
consumer: the corrected chain stopped at the enumerations.

This file continues it to the formulas.  The integral-realization record,
the five molecule sums, equations (3.16), (3.17), (3.18) and (3.20), the
`L^1` finiteness premises, the formula package and the existence statement
of Proposition 3.25 are restated over the corrected record, mirroring the
exact-root-fiber package declaration for declaration.  Equations (3.14),
(3.15), (3.19) and the empty-cumulant convention do not mention the classes
and are reused.  The `T^err` sum of (3.16) is taken on the root fiber at the
literal singleton `[1] = {1}`, which is what `r(M) = {1}` in Definition
3.20(4) says.

Two things are new relative to the legacy package and are not claimed here.
The record `Proposition325CorrectedRootFiberIntegralRealizations` is a
premise: constructing a `MoleculeClassIntegralRealization` for every corrected
class is the Definition-3.23 realization that Sections 4-5 supply.  And
`Proposition325CorrectedRootFiberExistence` is only a named proposition.  No
analytic estimate, no equation of Sections 4-5, and no inhabitant of the
existence statement is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped BigOperators ENNReal

noncomputable section

/-! ## The corrected `T` classes have root-label set `{1}` -/

/-- A unique root line labeled `1` gives the literal root-label set `{1}`. -/
theorem rootLabelSet_eq_singleton_one_of_hasUniqueRootLabeledOne
    {M : LabeledMolecule} (hroot : MoleculeData.HasUniqueRootLabeledOne M) :
    M.labels.rootLabelSet M.data.layers = {1} := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hlineRoot, hlineLabel⟩ :=
      (M.labels.mem_rootLabelSet M.data.layers label).mp hlabel
    simp only [Finset.mem_singleton]
    exact hlineLabel.symm.trans (hroot.2 line hlineRoot)
  · intro hlabel
    simp only [Finset.mem_singleton] at hlabel
    rcases hroot.1 with ⟨line, hlineRoot, _⟩
    apply (M.labels.mem_rootLabelSet M.data.layers label).mpr
    exact ⟨line, hlineRoot, (hroot.2 line hlineRoot).trans hlabel.symm⟩

/-- Every corrected `T_{Λ_ell}` class has root-label set `{1}`. -/
theorem proposition325CorrectedTClass_rootLabelSet
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (moleculeClass : Proposition325CorrectedTClass parameters ell) :
    classRootLabelSet moleculeClass = {1} := by
  refine Quotient.inductionOn moleculeClass ?_
  intro representative
  exact rootLabelSet_eq_singleton_one_of_hasUniqueRootLabeledOne
    representative.2.2.2.2.1

/-- The literal singleton root carrier of `T^err` is `[1]`. -/
theorem paperParticleLabelSet_one : paperParticleLabelSet 1 = {1} :=
  Finset.Icc_self 1

/-- The cardinality index `s = 1` of `T^err_{Λ_ell}`. -/
def proposition325TErrorCardinalityIndex
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    Proposition325PositiveCardinalityIndex (parameters.A ell.1) :=
  ⟨1, le_rfl, parameters.A_positive ell.1 (Finset.mem_Icc.mp ell.2).2⟩

/-! ## Integral realizations on the corrected classes -/

/-- Definition-3.23 realizations indexed by exactly the corrected class
fields. -/
structure Proposition325CorrectedRootFiberIntegralRealizations
    (d : ℕ) (parameters : Proposition325Parameters)
    (fA : ApproximateOneParticleDensity d)
    (classes : Proposition325CorrectedRootFiberClassEnumerations parameters) where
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
      (s : Proposition325PositiveCardinalityIndex (parameters.A ell.1))
      (i : Fin (classes.tError ell s).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.tError ell s).equiv i).1
  fTruncationError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L))
      (i : Fin (classes.fTruncationError ell s).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.fTruncationError ell s).equiv i).1

/-! ## The five molecule sums of (3.16)-(3.20) -/

variable {d : ℕ} {parameters : Proposition325Parameters}
  {fA : ApproximateOneParticleDensity d}
  {classes : Proposition325CorrectedRootFiberClassEnumerations parameters}

/-- The regular-`F` absolute root sum of (3.17), on the corrected fiber. -/
def proposition325CorrectedFAbsoluteRootSum
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Proposition325FLayerRootIndex parameters ell)
    (z : LabelConfiguration d H.1) : ℝ :=
  ∑ i : Fin (classes.f ell H).card,
    (integrals.f ell H i).absolute
      (castLabelConfiguration ((classes.f ell H).equiv i).2.symm z)

/-- The `F^err` absolute root sum of (3.18), on the corrected fiber. -/
def proposition325CorrectedFErrorAbsoluteRootSum
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A ell.1))
    (z : PaperConfiguration d s.1) : ℝ :=
  ∑ i : Fin (classes.fError ell s).card,
    (integrals.fError ell s i).absolute
      (castLabelConfiguration ((classes.fError ell s).equiv i).2.symm z)

/-- One corrected `F^{trc.err}` class norm of (3.20). -/
def proposition325CorrectedFTruncationClassL1
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L))
    (i : Fin (classes.fTruncationError ell s).card) : ℝ≥0∞ :=
  paperConfigurationL1Norm (fun z ↦
    (integrals.fTruncationError ell s i).absolute
      (castLabelConfiguration ((classes.fTruncationError ell s).equiv i).2.symm z))

/-- The inner class sum of (3.20), on the corrected fiber. -/
def proposition325CorrectedFTruncationErrorL1Sum
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : Proposition325PositiveCardinalityIndex (parameters.A parameters.L)) : ℝ≥0∞ :=
  ∑ i : Fin (classes.fTruncationError ell s).card,
    proposition325CorrectedFTruncationClassL1 integrals ell s i

/-- The signed `T_{Λ_ell}` sum of (3.16), on the corrected quotient. -/
def proposition325CorrectedTSignedSum
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (z : Boltzmann.PhasePoint d) : ℝ :=
  ∑ i : Fin (classes.t ell).card,
    (integrals.t ell i).signed
      (castLabelConfiguration
        (proposition325CorrectedTClass_rootLabelSet parameters ell
          ((classes.t ell).equiv i)).symm
        (singletonOneConfiguration z))

/-- The unsigned `T^err_{Λ_ell}` sum of (3.16), on the corrected root fiber
at `[1]`. -/
def proposition325CorrectedTErrorAbsoluteSum
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (z : Boltzmann.PhasePoint d) : ℝ :=
  ∑ i : Fin (classes.tError ell (proposition325TErrorCardinalityIndex parameters ell)).card,
    (integrals.tError ell (proposition325TErrorCardinalityIndex parameters ell) i).absolute
      (castLabelConfiguration
        ((classes.tError ell (proposition325TErrorCardinalityIndex parameters ell)).equiv i).2.symm
        (castLabelConfiguration paperParticleLabelSet_one.symm
          (singletonOneConfiguration z)))

/-! ## Equations (3.16)-(3.20) on the corrected carriers -/

/-- Corrected form of equation (3.16). -/
def Proposition325CorrectedRootFiberEquation316
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325CorrectedRootFiberClassEnumerations parameters)
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop :=
  (∀ z, data.fA 0 z = data.initialOneParticleDensityReal z) ∧
  ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (z : Boltzmann.PhasePoint d),
    data.fA (parameters.layerTime ell.1) z =
        proposition325CorrectedTSignedSum integrals ell z +
          data.fAError (parameters.layerTime ell.1) z ∧
      |data.fAError (parameters.layerTime ell.1) z| ≤
        Real.rpow |Real.log parameters.epsilon| parameters.Cstar *
          proposition325CorrectedTErrorAbsoluteSum integrals ell z

/-- Corrected form of equation (3.17). -/
def Proposition325CorrectedRootFiberEquation317
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325CorrectedRootFiberClassEnumerations parameters)
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop :=
  ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    (hs1 : 1 ≤ s) → (hsA : s ≤ parameters.A ell.1) →
    ∀ (H : PaperLabelSubset s) (z : LabelConfiguration d H.1),
      |data.cumulant H.1 (parameters.layerTime ell.1) z| ≤
        proposition325CorrectedFAbsoluteRootSum integrals ell
          (proposition325Equation317RootIndex ell s hsA H) z

/-- Corrected form of equation (3.18). -/
def Proposition325CorrectedRootFiberEquation318
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325CorrectedRootFiberClassEnumerations parameters)
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop :=
  (∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    ∀ z : PaperConfiguration d s, data.totalError s 0 z = 0) ∧
  (∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    1 ≤ s → s ≤ parameters.A ell.1 → ∀ z : PaperConfiguration d s,
      data.totalError s (parameters.layerTime ell.1) z =
        data.errorOne s (parameters.layerTime ell.1) z +
          data.errorTwo s (parameters.layerTime ell.1) z) ∧
  ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    (hs1 : 1 ≤ s) → (hsA : s ≤ parameters.A ell.1) →
    ∀ z : PaperConfiguration d s,
      |data.errorOne s (parameters.layerTime ell.1) z| ≤
        proposition325CorrectedFErrorAbsoluteRootSum integrals ell ⟨s, hs1, hsA⟩ z

/-- Corrected form of the individual `L^1` finiteness premises of
(3.19)-(3.20). -/
structure Proposition325CorrectedRootFiberL1Finiteness
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325CorrectedRootFiberClassEnumerations parameters)
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop where
  equation319ErrorTwo :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A ell.1 →
        PaperConfigurationHasFiniteL1 (data.errorTwo s (parameters.layerTime ell.1))
  equation319PreviousTotalError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A ell.1 →
        PaperConfigurationHasFiniteL1
          (data.totalError s (parameters.layerTime (parameters.previousLayer ell).1))
  equation320TruncationError :
    ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A parameters.L →
      PaperConfigurationHasFiniteL1 (data.truncationError s)
  equation320TruncationClass :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ)
      (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A parameters.L),
        ∀ i : Fin (classes.fTruncationError ell ⟨s, hs1, hsA⟩).card,
          proposition325CorrectedFTruncationClassL1 integrals ell ⟨s, hs1, hsA⟩ i ≠ ⊤
  equation320PreviousTotalError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A parameters.L →
        PaperConfigurationHasFiniteL1
          (data.totalError s (parameters.layerTime (parameters.previousLayer ell).1))

/-- Corrected form of equation (3.20). -/
def Proposition325CorrectedRootFiberEquation320
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325CorrectedRootFiberClassEnumerations parameters)
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop :=
  ∀ (s : ℕ) (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A parameters.L),
    paperConfigurationL1Norm (data.truncationError s) ≤
      ∑ ell : PositiveCumulantLayerIndex parameters.L,
        (proposition325CorrectedFTruncationErrorL1Sum integrals ell ⟨s, hs1, hsA⟩ +
          parameters.equation320Factor d ell *
            paperConfigurationL1Norm
              (data.totalError s (parameters.layerTime (parameters.previousLayer ell).1)))

/-- The complete formula-and-estimate package of Proposition 3.25 on the
corrected carriers. -/
structure Proposition325CorrectedRootFiberFormulae
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325CorrectedRootFiberClassEnumerations parameters)
    (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop where
  l1Finiteness : Proposition325CorrectedRootFiberL1Finiteness data classes integrals
  equation314 : Proposition325Equation314 data
  equation315 : Proposition325Equation315 data
  emptyCumulant : Proposition325EmptyCumulant data
  equation316 : Proposition325CorrectedRootFiberEquation316 data classes integrals
  equation317 : Proposition325CorrectedRootFiberEquation317 data classes integrals
  equation318 : Proposition325CorrectedRootFiberEquation318 data classes integrals
  equation319 : Proposition325Equation319 data
  equation320 : Proposition325CorrectedRootFiberEquation320 data classes integrals

/-- **Proposition 3.25 on the corrected carriers.**  The class enumerations
are the unconditional
`proposition325CorrectedRootFiberClassEnumerations`; what is existentially
quantified is the Section 4-5 data, the Definition-3.23 realizations on the
corrected classes, and the formulas. -/
def Proposition325CorrectedRootFiberExistence
    (initial : Proposition325InitialLaw d parameters)
    (originalFlow : Proposition325OriginalFlowRealization d) : Prop :=
  parameters.DimensionCompatible d ∧
  ∃ (data : Proposition325Dependencies d parameters)
      (integrals : Proposition325CorrectedRootFiberIntegralRealizations d parameters
        data.fA (proposition325CorrectedRootFiberClassEnumerations parameters)),
    data.MatchesInitialLaw initial ∧
      data.MatchesOriginalFlow initial originalFlow ∧
      Proposition325CorrectedRootFiberFormulae data
        (proposition325CorrectedRootFiberClassEnumerations parameters) integrals

end

end Boltzmann.Molecule
