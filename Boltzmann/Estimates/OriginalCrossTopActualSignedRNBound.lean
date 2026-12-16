module

public import Boltzmann.Estimates.OriginalCrossTopActualLogMarginalGain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The actual original cross-top signed boundary RN logarithmic bound


Locked arXiv:2408.07818v3, Definition 7.3 and Proposition 9.3(2),
printed64--65 and79--81, (9.23), (9.35)--(9.40), with the stated
symmetry of the cases. The signed function uses the positive and negative
SAME original test weighted marginals of the actual scheduled regular
joint measure. The original bond1/1 geometry, ALL-fixed reader,
F.top0/G.bottom1 flags, signed clocks and epsilon factor are unchanged.

Apply the actual absolute-weight marginal bound to max Q 0 and max (-Q) 0.
Each preserves the original support. Both normalized real RN parts lie
between zero and the same logarithmic gain, so their difference has that
gain, without a factor two. The threshold retains both epsilon <= 1/64
and the exact native ball/sphere logarithmic constant. It precedes upsilon,
Cstar and Q; the real exponent permits negative Cstar.

No global source integrability, finite marginal mass, auxiliary
presentation, source identity, ambient-AE input restriction or every-fixed
physical-fiber identification is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopActualSignedRNBound

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The original signed weighted-marginal RN function is measurable and
has the coefficient-one logarithmic native output essential bound. -/
theorem measurable_and_eLpNorm_top_signed_rnDeriv_le_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d) (tau : PositiveLayerWidth)
    (hsmall :
      let unitVolume :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)
      let S :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
      let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
      epsilon ≤ min (1 / 64) (Real.exp (-(max 1 K))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ originalState, |Q originalState| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)) :
    let originalSource := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positiveMarginal :=
      (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal :=
      (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun fixed => factor *
      ((positiveMarginal.rnDeriv nativeVolume fixed).toReal -
        (negativeMarginal.rnDeriv nativeVolume fixed).toReal)
    Measurable RQ ∧ eLpNorm RQ ∞ nativeVolume ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)) := by
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let originalSource := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let positiveMarginal :=
    (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
  let negativeMarginal :=
    (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let RQ := fun fixed : Boundary => factor *
    ((positiveMarginal.rnDeriv nativeVolume fixed).toReal -
      (negativeMarginal.rnDeriv nativeVolume fixed).toReal)
  let gain := epsilon ^ upsilon *
    |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)
  change Measurable RQ ∧ eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal gain
  let positiveTest : Original → ℝ := fun state => max (Q state) 0
  let negativeTest : Original → ℝ := fun state => max (-Q state) 0
  have measurablePositive : Measurable positiveTest := hQ.max measurable_const
  have measurableNegative : Measurable negativeTest := hQ.neg.max measurable_const
  have positiveBound (state : Original) : |positiveTest state| ≤ 1 := by
    change |max (Q state) 0| ≤ 1
    rw [abs_of_nonneg (le_max_right (Q state) 0)]
    exact max_le ((le_abs_self (Q state)).trans (bound state)) (by norm_num)
  have negativeBound (state : Original) : |negativeTest state| ≤ 1 := by
    change |max (-Q state) 0| ≤ 1
    rw [abs_of_nonneg (le_max_right (-Q state) 0)]
    exact max_le ((neg_le_abs (Q state)).trans (bound state)) (by norm_num)
  have positiveSupport (state : Original) (nonzero : positiveTest state ≠ 0) :=
    support state (by
      intro zero
      exact nonzero (by simp only [positiveTest, zero, max_self]))
  have negativeSupport (state : Original) (nonzero : negativeTest state ≠ 0) :=
    support state (by
      intro zero
      exact nonzero (by simp only [negativeTest, zero, neg_zero, max_self]))
  have positiveWeight :
      (fun state => ENNReal.ofReal |positiveTest state|) =
        (fun state : Original => ENNReal.ofReal (Q state)) := by
    funext state
    change ENNReal.ofReal |max (Q state) 0| = ENNReal.ofReal (Q state)
    rw [abs_of_nonneg (le_max_right (Q state) 0), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_zero]
  have negativeWeight :
      (fun state => ENNReal.ofReal |negativeTest state|) =
        (fun state : Original => ENNReal.ofReal (-Q state)) := by
    funext state
    change ENNReal.ofReal |max (-Q state) 0| = ENNReal.ofReal (-Q state)
    rw [abs_of_nonneg (le_max_right (-Q state) 0), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_zero]
  have positiveGain :=
    (OriginalCrossTopActualLogMarginalGain.normalized_rnDeriv_le_and_marginal_le_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 tau hsmall
      upsilon hupsilon Cstar positiveTest measurablePositive positiveBound positiveSupport).1
  have negativeGain :=
    (OriginalCrossTopActualLogMarginalGain.normalized_rnDeriv_le_and_marginal_le_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 tau hsmall
      upsilon hupsilon Cstar negativeTest measurableNegative negativeBound negativeSupport).1
  rw [positiveWeight] at positiveGain
  rw [negativeWeight] at negativeGain
  change ∀ᵐ fixed ∂nativeVolume,
    ENNReal.ofReal factor * positiveMarginal.rnDeriv nativeVolume fixed ≤
      ENNReal.ofReal gain at positiveGain
  change ∀ᵐ fixed ∂nativeVolume,
    ENNReal.ofReal factor * negativeMarginal.rnDeriv nativeVolume fixed ≤
      ENNReal.ofReal gain at negativeGain
  have factor_nonnegative : 0 ≤ factor :=
    (zpow_pos he (definition73AssociatedEpsilonExponent d data.incidence)).le
  have gain_nonnegative : 0 ≤ gain :=
    mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have measurableRQ : Measurable RQ :=
    measurable_const.mul
      ((ENNReal.measurable_toReal.comp
        (Measure.measurable_rnDeriv positiveMarginal nativeVolume)).sub
          (ENNReal.measurable_toReal.comp
            (Measure.measurable_rnDeriv negativeMarginal nativeVolume)))
  refine ⟨measurableRQ, ?_⟩
  rw [eLpNorm_exponent_top measurableRQ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [positiveGain, negativeGain] with fixed positiveAt negativeAt
  have positiveReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top positiveAt
  have negativeReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top negativeAt
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal factor_nonnegative,
    ENNReal.toReal_ofReal gain_nonnegative] at positiveReal negativeReal
  have positiveNonnegative :
      0 ≤ factor * (positiveMarginal.rnDeriv nativeVolume fixed).toReal :=
    mul_nonneg factor_nonnegative ENNReal.toReal_nonneg
  have negativeNonnegative :
      0 ≤ factor * (negativeMarginal.rnDeriv nativeVolume fixed).toReal :=
    mul_nonneg factor_nonnegative ENNReal.toReal_nonneg
  change ‖factor *
    ((positiveMarginal.rnDeriv nativeVolume fixed).toReal -
      (negativeMarginal.rnDeriv nativeVolume fixed).toReal)‖ ≤ gain
  rw [Real.norm_eq_abs, mul_sub, abs_le]
  constructor <;> linarith only [positiveReal, negativeReal, positiveNonnegative, negativeNonnegative]

end

end Boltzmann.Molecule.OriginalCrossTopActualSignedRNBound
