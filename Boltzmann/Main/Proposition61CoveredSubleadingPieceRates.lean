module

public import Boltzmann.Main.Section14ActualCompletePointwiseCoveredFiniteTreeError

/-!
# The covered subleading payment reduced to its two named piece-rates

Source: locked arXiv:2408.07818v3, Section 14, the (14.3)--(14.4)
leading/subleading split and the (14.28) sub-leading rate.

The existing
`actualCompletePointwiseCoveredNativeStep_sub_finiteTree_le_ownRoot`
pays the difference of the complete covered step from the original
finite positive tree by TWO pieces, each exactly once: the covered
leading own-root residual (with its factor `4 * (exactTAtomBound + 1)`)
and the original subleading own-root whole-Q class sum. This module
lifts that pointwise decomposition to the ordinary Bol norm: the
(14.28)-shaped subleading payment
`bolNormReal (layerBeta L beta ell) (covered_ell - finiteTree) ≤
ofReal (4 * eps^theta / 5)` follows from the two named piece-rates at
`2 * eps^theta / 5` each.

Both piece-rates remain open upstream producers (the covered leading
residual rate and the subleading own-Q rate); this module produces
neither. It claims no numerical rate, no finite mass and no Proposition
6.1 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic Boltzmann.Estimates
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualCompletePointwiseCoveredFiniteTreeError
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

/-- The ordinary Bol norm is subadditive on extended-nonnegative
functions, kept local to this middleware. -/
private theorem covered_bolNorm_add_le {d : ℕ} (beta : ℝ)
    (f g : Boltzmann.PhasePoint d → ℝ≥0∞) :
    Kinetic.bolNorm beta (fun z => f z + g z) ≤
      Kinetic.bolNorm beta f + Kinetic.bolNorm beta g := by
  have hcell (k : Fin d → ℤ) :
      Kinetic.bolLocalSup beta (fun z => f z + g z) k ≤
        Kinetic.bolLocalSup beta f k + Kinetic.bolLocalSup beta g k := by
    apply iSup_le
    intro z
    calc
      Kinetic.bolIntegrand beta (fun w => f w + g w) z.1 ≤
          Kinetic.maxwellianWeight beta z.1 * (f z.1 + g z.1) := by
        unfold Kinetic.bolIntegrand
        exact mul_le_mul' le_rfl le_rfl
      _ = Kinetic.bolIntegrand beta f z.1 + Kinetic.bolIntegrand beta g z.1 := by
        simp only [Kinetic.bolIntegrand, mul_add]
      _ ≤ _ := add_le_add
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - Kinetic.latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              Kinetic.bolIntegrand beta f w.1) z)
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - Kinetic.latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              Kinetic.bolIntegrand beta g w.1) z)
  unfold Kinetic.bolNorm
  calc
    (∑' k : Fin d → ℤ, Kinetic.bolLocalSup beta (fun z => f z + g z) k) ≤
        ∑' k : Fin d → ℤ,
          (Kinetic.bolLocalSup beta f k + Kinetic.bolLocalSup beta g k) :=
      ENNReal.tsum_le_tsum hcell
    _ = _ := ENNReal.tsum_add

/-- The (14.28)-shaped subleading payment from its two named
piece-rates. The leading residual and the subleading own-Q class sum
each pay two fifths of the layer budget; their rates are upstream
obligations. -/
theorem covered_subleading_field_of_piece_rates
    (beta : ℝ) (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
    (residualRate : Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
        (fun phase =>
          (4 * ((p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound + 1) :
            ℝ≥0∞) *
            Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) p.epsilon p.tau
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
              phase) ≤
      ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5))
    (subleadingRate : Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
        (fun phase =>
          ∑' cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell,
            if supported : (Quotient.out cls).1.data.IsFull ∧
                (Quotient.out cls).1.data.incidence.linkCount = 0 then
              if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
                if (Quotient.out cls).1.data.incidence.recollisionNumber
                      (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                    (Quotient.out cls).1.data.incidence.lineCount < p.Lambda ell then 0 else
                  let M := Quotient.out cls
                  let root := (actualFNativePaperGeometry ⟨p.Lambda ell, p.Gamma⟩ ell).rooted
                    M supported hasAtom
                  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                    ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau
                        (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
                          (ell - 1)).1 state|
                      ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d
                        p.epsilon
                        (fun _ => Kinetic.freeTransport (-((ell : ℝ) * (p.tau.1 : ℝ))) phase)
              else 0
            else 0) ≤
      ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5)) :
    Kinetic.bolNormReal (Boltzmann.layerBeta p.L beta ell)
      (fun phase =>
        (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).1 phase -
        section14FinitePositiveTreeApproximation
          (section14PaperTreeOrderCount (p.Lambda ell : ℝ)) p.epsilon p.tau
          (p.tau.val : ℝ)
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
          (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)) ≤
      ENNReal.ofReal (4 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ell ≠ 0)
  have heps : 0 ≤ p.epsilon := p.epsilon_positive.le
  have recursion := (actualCompletePointwiseCoveredNativeLayerFactors_recursion
    p hd two f0 finite).2 n (by omega : n + 1 ≤ p.L)
  have pointwise : ∀ phase : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (n + 1)).1 phase -
          section14FinitePositiveTreeApproximation
            (section14PaperTreeOrderCount (p.Lambda (n + 1) : ℝ)) p.epsilon p.tau
            (p.tau.val : ℝ)
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
            (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)| ≤
        (4 * ((p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound + 1) :
          ℝ≥0∞) *
          Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
            (p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) p.epsilon p.tau
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
            phase +
        ∑' cls : Definition511T ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1),
          if supported : (Quotient.out cls).1.data.IsFull ∧
              (Quotient.out cls).1.data.incidence.linkCount = 0 then
            if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
              if (Quotient.out cls).1.data.incidence.recollisionNumber
                    (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                  (Quotient.out cls).1.data.incidence.lineCount < p.Lambda (n + 1) then 0 else
                let M := Quotient.out cls
                let root := (actualFNativePaperGeometry ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1)).rooted
                  M supported hasAtom
                ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                  ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau
                      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
                        n).1 state|
                    ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d
                      p.epsilon
                      (fun _ => Kinetic.freeTransport (-(((n + 1 : ℕ) : ℝ) * (p.tau.1 : ℝ))) phase)
            else 0
          else 0 := by
    intro phase
    have step := actualCompletePointwiseCoveredNativeStep_sub_finiteTree_le_ownRoot p
      ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ (two (n + 1) positive bounded) hd
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).2.1
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).2.2
      phase
    have align : (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (n + 1)).1 phase =
        actualCompletePointwiseCoveredNativeStep p
          ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ (two (n + 1) positive bounded) hd
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 phase :=
      congrFun recursion phase
    calc (ENNReal.ofReal
        |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (n + 1)).1 phase -
          section14FinitePositiveTreeApproximation
            (section14PaperTreeOrderCount (p.Lambda (n + 1) : ℝ)) p.epsilon p.tau
            (p.tau.val : ℝ)
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
            (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)|)
        = (ENNReal.ofReal
        |actualCompletePointwiseCoveredNativeStep p
          ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ (two (n + 1) positive bounded) hd
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 phase -
          section14FinitePositiveTreeApproximation
            (section14PaperTreeOrderCount (p.Lambda (n + 1) : ℝ)) p.epsilon p.tau
            (p.tau.val : ℝ)
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
            (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)|) := by rw [align]
    _ = (ENNReal.ofReal
        |actualCompletePointwiseCoveredNativeStep p
          ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ (two (n + 1) positive bounded) hd
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 phase -
          section14FinitePositiveTreeApproximation
            (section14PaperTreeOrderCount
              (p.Lambda (⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ :
                PositiveCumulantLayerIndex p.L).1 : ℝ)) p.epsilon p.tau
            (p.tau.val : ℝ)
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
            (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)|) := by rfl
    _ ≤ (4 * ((p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound +
        1) : ℝ≥0∞) *
        Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
          (p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) p.epsilon p.tau
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 phase +
      ∑' cls : Definition511T
        ⟨p.Lambda (⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ :
          PositiveCumulantLayerIndex p.L).1, p.Gamma⟩
          (⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ :
            PositiveCumulantLayerIndex p.L).1,
        if supported : (Quotient.out cls).1.data.IsFull ∧
            (Quotient.out cls).1.data.incidence.linkCount = 0 then
          if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
            if (Quotient.out cls).1.data.incidence.recollisionNumber
                  (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                (Quotient.out cls).1.data.incidence.lineCount <
                  p.Lambda (⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ :
                    PositiveCumulantLayerIndex p.L).1 then 0 else
              let M := Quotient.out cls
              let root := (actualFNativePaperGeometry
                ⟨p.Lambda (⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ :
                  PositiveCumulantLayerIndex p.L).1, p.Gamma⟩
                (⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ :
                  PositiveCumulantLayerIndex p.L).1).rooted M supported hasAtom
              ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau
                    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
                    state|
                  ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d
                    p.epsilon
                    (fun _ => Kinetic.freeTransport
                      (-((↑(⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩ :
                        PositiveCumulantLayerIndex p.L) : ℝ) * (p.tau.1 : ℝ))) phase)
          else 0
        else 0 := step
    _ = (4 * ((p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound +
        1) : ℝ≥0∞) *
        Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
          (p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) p.epsilon p.tau
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1 phase +
      ∑' cls : Definition511T ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1),
        if supported : (Quotient.out cls).1.data.IsFull ∧
            (Quotient.out cls).1.data.incidence.linkCount = 0 then
          if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
            if (Quotient.out cls).1.data.incidence.recollisionNumber
                  (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                (Quotient.out cls).1.data.incidence.lineCount < p.Lambda (n + 1) then 0 else
              let M := Quotient.out cls
              let root := (actualFNativePaperGeometry ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1)).rooted
                M supported hasAtom
              ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau
                    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
                    state|
                  ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d
                    p.epsilon
                    (fun _ => Kinetic.freeTransport (-(((n + 1 : ℕ) : ℝ) * (p.tau.1 : ℝ))) phase)
          else 0
        else 0 := by rfl
  calc
    Kinetic.bolNormReal (Boltzmann.layerBeta p.L beta (n + 1))
        (fun phase =>
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (n + 1)).1 phase -
          section14FinitePositiveTreeApproximation
            (section14PaperTreeOrderCount (p.Lambda (n + 1) : ℝ)) p.epsilon p.tau
            (p.tau.val : ℝ)
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
            (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase))
        = Kinetic.bolNorm (Boltzmann.layerBeta p.L beta (n + 1))
            (fun phase => ENNReal.ofReal
              |(actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (n + 1)).1 phase -
                section14FinitePositiveTreeApproximation
                  (section14PaperTreeOrderCount (p.Lambda (n + 1) : ℝ)) p.epsilon p.tau
                  (p.tau.val : ℝ)
                  (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
                  (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)|) := rfl
    _ ≤ Kinetic.bolNorm (Boltzmann.layerBeta p.L beta (n + 1))
          (fun phase =>
            (4 * ((p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound +
              1) : ℝ≥0∞) *
              Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
                (p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) p.epsilon p.tau
                (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
                phase +
            ∑' cls : Definition511T ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1),
              if supported : (Quotient.out cls).1.data.IsFull ∧
                  (Quotient.out cls).1.data.incidence.linkCount = 0 then
                if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
                  if (Quotient.out cls).1.data.incidence.recollisionNumber
                        (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                      (Quotient.out cls).1.data.incidence.lineCount < p.Lambda (n + 1) then 0 else
                    let M := Quotient.out cls
                    let root := (actualFNativePaperGeometry ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1)).rooted
                      M supported hasAtom
                    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                      ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau
                          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
                            n).1 state|
                        ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d
                          p.epsilon
                          (fun _ => Kinetic.freeTransport (-(((n + 1 : ℕ) : ℝ) * (p.tau.1 : ℝ))) phase)
                else 0
              else 0) :=
      Kinetic.bolNorm_mono pointwise
    _ ≤ Kinetic.bolNorm (Boltzmann.layerBeta p.L beta (n + 1))
          (fun phase =>
            (4 * ((p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound +
              1) : ℝ≥0∞) *
              Section14ActualContactOOwnRootMajorant.errorOwnRootWholeQClassSum
                (p.tParameters ⟨(n + 1), Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) p.epsilon p.tau
                (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite n).1
                phase) +
        Kinetic.bolNorm (Boltzmann.layerBeta p.L beta (n + 1))
          (fun phase =>
            ∑' cls : Definition511T ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1),
              if supported : (Quotient.out cls).1.data.IsFull ∧
                  (Quotient.out cls).1.data.incidence.linkCount = 0 then
                if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
                  if (Quotient.out cls).1.data.incidence.recollisionNumber
                        (Quotient.out cls).1.wellFormed.bondOrientation Finset.univ = 0 ∧
                      (Quotient.out cls).1.data.incidence.lineCount < p.Lambda (n + 1) then 0 else
                    let M := Quotient.out cls
                    let root := (actualFNativePaperGeometry ⟨p.Lambda (n + 1), p.Gamma⟩ (n + 1)).rooted
                      M supported hasAtom
                    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                      ∫⁻ state, ENNReal.ofReal |M.1.data.section14InputQ p.tau
                          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
                            n).1 state|
                        ∂section14TopFixedKernel M.1 root.uniqueRoot root.connected hasAtom d
                          p.epsilon
                          (fun _ => Kinetic.freeTransport (-(((n + 1 : ℕ) : ℝ) * (p.tau.1 : ℝ))) phase)
                else 0
              else 0) :=
      covered_bolNorm_add_le _ _ _
    _ ≤ ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d (n + 1)) / 5) +
        ENNReal.ofReal (2 * (p.epsilon ^ Boltzmann.layerTheta p.L d (n + 1)) / 5) :=
      add_le_add residualRate subleadingRate
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end

end Boltzmann.Main
