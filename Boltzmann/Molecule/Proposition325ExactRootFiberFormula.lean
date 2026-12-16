module

public import Boltzmann.Molecule.Proposition325ExactRootFiberEnumerationBoundary

/-!
# Exact-root-fiber formulas for Proposition 3.25

This production module packages equations (3.16)--(3.20) over the exact
fixed-root enumeration and integral boundary.  Equations (3.14), (3.15), and
(3.19), as well as the empty-cumulant convention, are reused without change.
Proposition 3.25 and equation (3.14) start on printed page 33; equations
(3.15)--(3.20) and Remark 3.26 are on printed page 34.

The equation-(3.20) truncation family is indexed by `1 <= s <= A_L` for every
positive summation layer.  It is not weakened to an `A_ell` index and no
monotonicity of the particle-cap sequence is assumed.  The equation-(3.20)
class-finiteness bridge transports each exact fiber index directly to its
corresponding legacy index; it never obtains a termwise fact from finiteness
or equality of an aggregate sum.

Compatibility is one-way, from the legacy global-enumeration package to the
exact-root-fiber package.  No declaration constructs a legacy global
enumeration from fixed-root data, constructs an exact enumeration or integral
realization from molecule data, or proves a root fiber finite.  The named
exact existence statement is only a proposition: no unconditional inhabitant
is constructed.  This file proves no Proposition 5.18 result, analytic
estimate, rate, or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

open scoped BigOperators ENNReal

/-! ## Exact equations and formula package -/

/-- Exact-root-fiber form of equation (3.16). -/
def Proposition325ExactRootFiberEquation316
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ExactRootFiberClassEnumerations parameters)
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop :=
  (∀ z, data.fA 0 z = data.initialOneParticleDensityReal z) ∧
  ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (z : Boltzmann.PhasePoint d),
    data.fA (parameters.layerTime ell.1) z =
        proposition325ExactTSignedSum integrals ell z +
          data.fAError (parameters.layerTime ell.1) z ∧
      |data.fAError (parameters.layerTime ell.1) z| ≤
        Real.rpow |Real.log parameters.epsilon| parameters.Cstar *
          proposition325ExactTErrorAbsoluteSum integrals ell z

/-- Exact-root-fiber form of equation (3.17). -/
def Proposition325ExactRootFiberEquation317
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ExactRootFiberClassEnumerations parameters)
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop :=
  ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    (hs1 : 1 ≤ s) → (hsA : s ≤ parameters.A ell.1) →
    ∀ (H : PaperLabelSubset s) (z : LabelConfiguration d H.1),
      |data.cumulant H.1 (parameters.layerTime ell.1) z| ≤
        proposition325ExactFAbsoluteRootSum integrals ell
          (proposition325Equation317RootIndex ell s hsA H) z

/-- Exact-root-fiber form of equation (3.18). -/
def Proposition325ExactRootFiberEquation318
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ExactRootFiberClassEnumerations parameters)
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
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
        proposition325ExactFErrorAbsoluteRootSum integrals ell
          ⟨s, hs1, hsA⟩ z

/-- Exact-root-fiber form of the individual `L¹` finiteness premises. -/
structure Proposition325ExactRootFiberL1Finiteness
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ExactRootFiberClassEnumerations parameters)
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop where
  equation319ErrorTwo :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A ell.1 →
        PaperConfigurationHasFiniteL1
          (data.errorTwo s (parameters.layerTime ell.1))
  equation319PreviousTotalError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A ell.1 →
        PaperConfigurationHasFiniteL1
          (data.totalError s
            (parameters.layerTime (parameters.previousLayer ell).1))
  equation320TruncationError :
    ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A parameters.L →
      PaperConfigurationHasFiniteL1 (data.truncationError s)
  equation320TruncationClass :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ)
      (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A parameters.L),
        ∀ i : Fin (classes.fTruncationError ell ⟨s, hs1, hsA⟩).card,
          proposition325ExactFTruncationClassL1 integrals ell
            ⟨s, hs1, hsA⟩ i ≠ ⊤
  equation320PreviousTotalError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A parameters.L →
        PaperConfigurationHasFiniteL1
          (data.totalError s
            (parameters.layerTime (parameters.previousLayer ell).1))

/-- Exact-root-fiber form of equation (3.20). -/
def Proposition325ExactRootFiberEquation320
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ExactRootFiberClassEnumerations parameters)
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop :=
  ∀ (s : ℕ) (hs1 : 1 ≤ s)
      (hsA : s ≤ parameters.A parameters.L),
    paperConfigurationL1Norm (data.truncationError s) ≤
      ∑ ell : PositiveCumulantLayerIndex parameters.L,
        (proposition325ExactFTruncationErrorL1Sum integrals ell
            ⟨s, hs1, hsA⟩ +
          parameters.equation320Factor d ell *
            paperConfigurationL1Norm
              (data.totalError s
                (parameters.layerTime (parameters.previousLayer ell).1)))

/-- Complete Proposition-3.25 formula package on exact root fibers. -/
structure Proposition325ExactRootFiberFormulae
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ExactRootFiberClassEnumerations parameters)
    (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      data.fA classes) : Prop where
  l1Finiteness :
    Proposition325ExactRootFiberL1Finiteness data classes integrals
  equation314 : Proposition325Equation314 data
  equation315 : Proposition325Equation315 data
  emptyCumulant : Proposition325EmptyCumulant data
  equation316 : Proposition325ExactRootFiberEquation316 data classes integrals
  equation317 : Proposition325ExactRootFiberEquation317 data classes integrals
  equation318 : Proposition325ExactRootFiberEquation318 data classes integrals
  equation319 : Proposition325Equation319 data
  equation320 : Proposition325ExactRootFiberEquation320 data classes integrals

/-- Exact-root-fiber existence statement corresponding to Proposition 3.25. -/
def Proposition325ExactRootFiberExistence
    {d : ℕ} {parameters : Proposition325Parameters}
    (initial : Proposition325InitialLaw d parameters)
    (originalFlow : Proposition325OriginalFlowRealization d) : Prop :=
  parameters.DimensionCompatible d ∧
  ∃ (data : Proposition325Dependencies d parameters)
      (classes : Proposition325ExactRootFiberClassEnumerations parameters)
      (integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
        data.fA classes),
    data.MatchesInitialLaw initial ∧
      data.MatchesOriginalFlow initial originalFlow ∧
      Proposition325ExactRootFiberFormulae data classes integrals

/-! ## One-way compatibility from the legacy package -/

private theorem Proposition325Equation316.toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h : Proposition325Equation316 data classes integrals) :
    Proposition325ExactRootFiberEquation316 data classes.toExactRootFiber
      integrals.toExactRootFiber := by
  refine ⟨h.1, ?_⟩
  intro ell z
  rw [← proposition325TSignedSum_eq_toExactRootFiber integrals ell z,
    ← proposition325TErrorAbsoluteSum_eq_toExactRootFiber integrals ell z]
  exact h.2 ell z

private theorem Proposition325Equation317.toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h : Proposition325Equation317 data classes integrals) :
    Proposition325ExactRootFiberEquation317 data classes.toExactRootFiber
      integrals.toExactRootFiber := by
  intro ell s hs1 hsA H z
  rw [← proposition325FAbsoluteRootSum_eq_toExactRootFiber integrals ell
    (proposition325Equation317RootIndex ell s hsA H) z]
  exact h ell s hs1 hsA H z

private theorem Proposition325Equation318.toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h : Proposition325Equation318 data classes integrals) :
    Proposition325ExactRootFiberEquation318 data classes.toExactRootFiber
      integrals.toExactRootFiber := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro ell s hs1 hsA z
  rw [← proposition325FErrorAbsoluteRootSum_eq_toExactRootFiber integrals ell
    ⟨s, hs1, hsA⟩ z]
  exact h.2.2 ell s hs1 hsA z

private theorem Proposition325Equation320.toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h : Proposition325Equation320 data classes integrals) :
    Proposition325ExactRootFiberEquation320 data classes.toExactRootFiber
      integrals.toExactRootFiber := by
  intro s hs1 hsA
  calc
    paperConfigurationL1Norm (data.truncationError s) ≤
        ∑ ell : PositiveCumulantLayerIndex parameters.L,
          (proposition325FTruncationErrorL1Sum integrals ell s +
            parameters.equation320Factor d ell *
              paperConfigurationL1Norm
                (data.totalError s
                  (parameters.layerTime
                    (parameters.previousLayer ell).1))) :=
      h s hs1 hsA
    _ = ∑ ell : PositiveCumulantLayerIndex parameters.L,
          (proposition325ExactFTruncationErrorL1Sum
              integrals.toExactRootFiber ell ⟨s, hs1, hsA⟩ +
            parameters.equation320Factor d ell *
              paperConfigurationL1Norm
                (data.totalError s
                  (parameters.layerTime
                    (parameters.previousLayer ell).1))) := by
      apply Finset.sum_congr rfl
      intro ell _hell
      rw [proposition325FTruncationErrorL1Sum_eq_toExactRootFiber
        integrals ell ⟨s, hs1, hsA⟩]

private theorem Proposition325L1Finiteness.toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h : Proposition325L1Finiteness data classes integrals) :
    Proposition325ExactRootFiberL1Finiteness data classes.toExactRootFiber
      integrals.toExactRootFiber where
  equation319ErrorTwo := h.equation319ErrorTwo
  equation319PreviousTotalError := h.equation319PreviousTotalError
  equation320TruncationError := h.equation320TruncationError
  equation320TruncationClass ell s hs1 hsA i := by
    let sIndex : Proposition325PositiveCardinalityIndex
        (parameters.A parameters.L) := ⟨s, hs1, hsA⟩
    let fiberClass :=
      ((classes.toExactRootFiber.fTruncationError ell sIndex).equiv i)
    let legacyIndex : Fin (classes.fTruncationError ell).card :=
      (classes.fTruncationError ell).equiv.symm fiberClass.1
    have hclass :
        (classes.fTruncationError ell).equiv legacyIndex = fiberClass.1 :=
      (classes.fTruncationError ell).equiv.apply_symm_apply fiberClass.1
    have hroot : classRootLabelSet
        ((classes.fTruncationError ell).equiv legacyIndex) =
          paperParticleLabelSet s := by
      rw [hclass]
      exact fiberClass.2
    let realizationAt :=
      (Equiv.piCongrLeft
        (fun moleculeClass ↦
          MoleculeClassIntegralRealization d parameters.epsilon
            parameters.tau data.fA moleculeClass)
        (classes.fTruncationError ell).equiv)
        (integrals.fTruncationError ell)
    have hrealization :
        realizationAt
            ((classes.fTruncationError ell).equiv legacyIndex) =
          integrals.fTruncationError ell legacyIndex :=
      Equiv.piCongrLeft_apply_apply
        (fun moleculeClass ↦
          MoleculeClassIntegralRealization d parameters.epsilon
            parameters.tau data.fA moleculeClass)
        (classes.fTruncationError ell).equiv
        (integrals.fTruncationError ell) legacyIndex
    have hfiber : fiberClass =
        ⟨(classes.fTruncationError ell).equiv legacyIndex, hroot⟩ :=
      Subtype.ext hclass.symm
    have hlegacy :=
      h.equation320TruncationClass ell s hs1 hsA legacyIndex
    unfold proposition325FTruncationClassL1 at hlegacy
    simp only [dite_eq_left hroot] at hlegacy
    unfold proposition325ExactFTruncationClassL1
    dsimp only [Proposition325IntegralRealizations.toExactRootFiber]
    change (paperConfigurationL1Norm (fun z ↦
      (realizationAt fiberClass.1).absolute
        (castLabelConfiguration fiberClass.2.symm z))) ≠ ⊤
    rw [hfiber, hrealization]
    simpa using hlegacy
  equation320PreviousTotalError := h.equation320PreviousTotalError

/-- A legacy Formulae package restricts to the exact paper-query fibers. -/
theorem Proposition325Formulae.toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (formulae : Proposition325Formulae data classes integrals) :
    Proposition325ExactRootFiberFormulae data classes.toExactRootFiber
      integrals.toExactRootFiber where
  l1Finiteness := formulae.l1Finiteness.toExactRootFiber
  equation314 := formulae.equation314
  equation315 := formulae.equation315
  emptyCumulant := formulae.emptyCumulant
  equation316 := formulae.equation316.toExactRootFiber
  equation317 := formulae.equation317.toExactRootFiber
  equation318 := formulae.equation318.toExactRootFiber
  equation319 := formulae.equation319
  equation320 := formulae.equation320.toExactRootFiber

/-- Legacy existence implies exact-root-fiber existence, never conversely. -/
theorem Proposition325Existence.toExactRootFiber
    {d : ℕ} {parameters : Proposition325Parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (h : Proposition325Existence initial originalFlow) :
    Proposition325ExactRootFiberExistence initial originalFlow := by
  rcases h with ⟨hd, data, classes, integrals, hinitial, hflow, formulae⟩
  exact ⟨hd, data, classes.toExactRootFiber, integrals.toExactRootFiber,
    hinitial, hflow, formulae.toExactRootFiber⟩

end

end Boltzmann.Molecule
