module

public import Boltzmann.HardSphere.ExactPenroseEquation510TotalPaperIndicator
public import Boltzmann.HardSphere.Definition529ActualComponentPaperIndexing

/-!
# A separate total PAPER operator on the retained physical carrier

This file replaces only the certified multiplier in the displayed algebra
of equation (5.29) by the EXISTING total PAPER multiplier, with the genuine
paper O-atom indexing already derived from the retained forest. The new
operator is explicitly paper-named. The old `truncatedIndicator` and
`artificialPenroseOperator` are unchanged, and no equality with either old
object is asserted.

The original sign, raw associated transport, actual physical subset,
one-based/zero-based chart, frozen complementary coordinates and original
`AL'` multiplier are all retained. In particular, this is not the signed or
reduction-indicator-weighted associated operator: the two multiplications
occur before the SAME raw transport stored by the supplied boundary.

That boundary still supplies its `IsPrescribed`, certified dynamics,
reduction predicate and universal raw-fiber summability. The latter is a
strong all-input condition; these statements neither construct such a
boundary nor identify its data with a particular source-selected all-O
deletion prescription. No new compatibility premise is hidden in the
operator definition, and no unconditional physical equation (5.29) is
claimed. Multiplier AE identities are not pushed through fiber sums here;
transport of input exceptional sets remains a separate analytic obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- The existing total PAPER multiplier on the ORIGINAL full physical
configuration carrier, at the retained molecule's proved paper indexing.
No certified/full-trajectory order factor is substituted. -/
def paperTruncatedIndicator
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57Function realization.Phase :=
  fun z0 => definition57ExactTotalPaperIndicatorProduct realization.truncated
    realization.retained realization.equation510Boundary z0
    realization.retainedPaperOAtomIndexing

/-- The separate PAPER version of the retained operator algebra: unchanged
`AL'` multiplication, then the total PAPER multiplier, then the SAME raw
transport, with the original O-atom sign outside. -/
def paperArtificialPenroseOperator
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57LinearOperator realization.Phase :=
  overlapAtomSign realization.retained.molecule.data •
    realization.transportOnPhase.comp
      ((definition57MultiplicationOperator realization.paperTruncatedIndicator).comp
        (definition57MultiplicationOperator
          realization.allowedPrimeNoninteractionMultiplier))

/-- The exact right-to-left multiplication and raw transport order. This
is an identity for the NEW paper-named operator, not the old certified one. -/
theorem paperArtificialPenroseOperator_eq_ordered_composition
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau) :
    realization.paperArtificialPenroseOperator =
      overlapAtomSign realization.retained.molecule.data •
        realization.transportOnPhase.comp
          ((definition57MultiplicationOperator
              realization.paperTruncatedIndicator).comp
            (definition57MultiplicationOperator
              realization.allowedPrimeNoninteractionMultiplier)) :=
  rfl

/-- Literal pointwise evaluation, preserving the original two input
multipliers and placing neither multiplier at the output of transport. -/
theorem paperArtificialPenroseOperator_apply
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase)
    (z0 : realization.Phase) :
    realization.paperArtificialPenroseOperator f z0 =
      overlapAtomSign realization.retained.molecule.data *
        realization.transportOnPhase
          (fun z => realization.paperTruncatedIndicator z *
            (realization.allowedPrimeNoninteractionMultiplier z * f z)) z0 := by
  rfl

/-- The PAPER operator's sign is the actual selected-forest parity, by the
stored O-atom equivalence rather than a cardinality substitution. -/
theorem definition510Equation529PaperAtRetainedBoundary
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase)
    (z0 : realization.Phase) :
    realization.paperArtificialPenroseOperator f z0 =
      (-1 : ℝ) ^ F.1.card *
        realization.transportOnPhase
          (fun z => realization.paperTruncatedIndicator z *
            (realization.allowedPrimeNoninteractionMultiplier z * f z)) z0 := by
  rw [realization.paperArtificialPenroseOperator_apply,
    realization.retained_overlapAtomSign_eq_selected_sign]

/-- The same operator in the actual normalized transport coordinates.
Both multipliers are evaluated at the literal merge with the output's
original frozen complement. No input-AE equality or flow covariance is used. -/
theorem definition510Equation529PaperAtRetainedBoundary_coordinate_expanded
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase)
    (z0 : realization.Phase) :
    realization.paperArtificialPenroseOperator f z0 =
      (-1 : ℝ) ^ F.1.card *
        realization.associated.transportOperator
          (definition57PullbackFunction
            realization.retainedPhaseEquiv.symm
            (fun selected =>
              let z := definition51MergeConfiguration
                realization.equation510Boundary.ambient.particleSet selected
                (definition51RestrictComplementConfiguration
                  realization.equation510Boundary.ambient.particleSet z0)
              realization.paperTruncatedIndicator z *
                (realization.allowedPrimeNoninteractionMultiplier z * f z)))
          (realization.retainedPhaseEquiv
            (definition51RestrictConfiguration
              realization.equation510Boundary.ambient.particleSet z0)) := by
  rw [realization.definition510Equation529PaperAtRetainedBoundary]
  rfl

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
