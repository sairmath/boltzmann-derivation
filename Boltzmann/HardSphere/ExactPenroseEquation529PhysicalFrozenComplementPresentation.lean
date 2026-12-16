module

public import Boltzmann.HardSphere.ExactPenroseEquation529PhysicalSplitRetainedPresentation

/-!
# Equation-(5.29) presentations on frozen complementary fibers

The normalized bounded presentation of a retained equation-(5.29) boundary
recovers its ambient artificial Penrose operator on every fiber obtained by
freezing the complementary configuration.  The earlier zero-section theorem
is the special case in which that complementary configuration is zero.

This is an exact pointwise chart bridge for one supplied retained boundary.
It does not identify a class-first `penroseBlock` with that boundary's
ambient operator, and it makes no equation-(5.15), flow, or integral claim.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529RetainedBoundary

/-- The normalized retained equation-(5.29) presentation agrees with its
ambient artificial Penrose operator on an arbitrary frozen complementary
fiber.

The input of the retained operator is the restriction of the ambient input
to the fiber through `z0`; the output coordinate is the normalized retained
chart of the retained part of `z0`. -/
theorem toBoundedCarrierExactPresentationAt_artificialPenroseOperator_eq_ambient_frozenComplement
    {d N ell s Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {F : Definition510SelectionForest base s_le_N Lambda}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (locality : Definition510Equation529AllowedPrimeFactorLocality realization)
    (f : Definition57Function (Definition51FullConfiguration d N))
    (z0 : Definition51FullConfiguration d N) :
    Definition510Equation529BoundedCarrierExactPresentationAt.artificialPenroseOperator
        (realization.toBoundedCarrierExactPresentationAt locality)
        (fun retained => f
          (definition51MergeConfiguration
            realization.equation510Boundary.ambient.particleSet
            (realization.retainedPhaseEquiv.symm retained)
            (definition51RestrictComplementConfiguration
              realization.equation510Boundary.ambient.particleSet z0)))
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) =
      realization.artificialPenroseOperator f z0 := by
  let lambda := realization.equation510Boundary.ambient.particleSet
  let selected := definition51RestrictConfiguration lambda z0
  let complement := definition51RestrictComplementConfiguration lambda z0
  let retainedInput : Definition57Function
      (Boltzmann.Configuration d
        realization.retained.molecule.data.incidence.lineCount) :=
    fun retained => f (definition51MergeConfiguration lambda
      (realization.retainedPhaseEquiv.symm retained) complement)
  let normalizedInput : Definition57Function
      (Boltzmann.Configuration d
        realization.retained.molecule.data.incidence.lineCount) :=
    fun x => realization.retainedTruncatedFactorFamily.multiplier x *
      ((realization.retainedAllowedPrimeFactorFamily locality).multiplier x *
        retainedInput x)
  let ambientInput : Definition57Function (Definition51FullConfiguration d N) :=
    fun full => realization.truncatedIndicator full *
      (realization.allowedPrimeNoninteractionMultiplier full * f full)
  have input_eq : normalizedInput =
      definition57PullbackFunction realization.retainedPhaseEquiv.symm
        (fun retained => ambientInput
          (definition51MergeConfiguration lambda retained complement)) := by
    funext x
    let full := definition51MergeConfiguration lambda
      (realization.retainedPhaseEquiv.symm x) complement
    change realization.retainedTruncatedFactorFamily.multiplier x *
        ((realization.retainedAllowedPrimeFactorFamily locality).multiplier x *
          f full) =
      realization.truncatedIndicator full *
        (realization.allowedPrimeNoninteractionMultiplier full * f full)
    have restrict_full : definition51RestrictConfiguration lambda full =
        realization.retainedPhaseEquiv.symm x := congrArg Prod.fst
      ((definition51SplitConfiguration lambda).apply_symm_apply
        (realization.retainedPhaseEquiv.symm x, complement))
    have chart_eq : realization.retainedPhaseEquiv
        (definition51RestrictConfiguration lambda full) = x := by
      rw [restrict_full, Equiv.apply_symm_apply]
    rw [← chart_eq,
      realization.retainedTruncatedFactorFamily_multiplier_chart_restrict,
      realization.retainedAllowedPrimeFactorFamily_multiplier_chart_restrict
        locality]
  calc
    Definition510Equation529BoundedCarrierExactPresentationAt.artificialPenroseOperator
        (realization.toBoundedCarrierExactPresentationAt locality)
        retainedInput (realization.retainedPhaseEquiv selected) =
      overlapAtomSign realization.retained.molecule.data *
        realization.associated.transportOperator normalizedInput
          (realization.retainedPhaseEquiv selected) := rfl
    _ = (-1 : ℝ) ^ F.1.card *
        realization.associated.transportOperator normalizedInput
          (realization.retainedPhaseEquiv selected) := by
      rw [realization.retained_overlapAtomSign_eq_selected_sign]
    _ = (-1 : ℝ) ^ F.1.card *
        realization.associated.transportOperator
          (definition57PullbackFunction realization.retainedPhaseEquiv.symm
            (fun retained => ambientInput
              (definition51MergeConfiguration lambda retained complement)))
          (realization.retainedPhaseEquiv selected) := by
      rw [input_eq]
    _ = realization.artificialPenroseOperator f z0 := by
      simpa only [ambientInput, lambda, complement, selected] using
        (realization.definition510Equation529AtRetainedBoundary_coordinate_expanded
          f z0).symm

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
