module

public import Boltzmann.Estimates.OriginalCrossTopActualSignedRNBound
public import Boltzmann.Estimates.OriginalNonserialCCActualSignedRNPairing

/-!
# The actual original cross-top signed RN pairing on native boundary L1


Locked arXiv:2408.07818v3, Definition7.3/(7.6), printed64--65, and
Proposition9.3(2), printed79--81, (9.23), (9.35)--(9.40), with the
stated symmetry of the cases. The SAME original F.top0/G.bottom1
boundary reader, bottom1/top1 bond, scheduled joint source, signed
clocks and associated epsilon factor remain unchanged.

The reflected-case signed RN bound supplies measurability and the exact
coefficient-one logarithmic essential bound. Actual positive/negative
weighted marginal domination gives their genuine RN pairing against
every measurable native-L1 test. Source-product and boundary-product L1
are conclusions; neither global Q integrability nor finite source mass
is required. The original real upsilon range and real Cstar are unchanged.

Only the already proved generic positive_weight_pairing from the
nonserial module is reused. No Case3 geometric or analytic theorem is
applied, and no auxiliary-presentation or source-law premise is supplied.
No physical prescribed fiber, arbitrary ambient-AE restriction or
unrestricted Delta law is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopSignedRNPairing

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- The actual reflected Case2 RN difference represents the unchanged original
signed source on every native-L1 boundary test, with its existing sharp
logarithmic essential bound and no global source-integrability premise. -/
theorem measurable_eLpNorm_and_pairing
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
    (omega0 : CollisionNormal d) (tau : PositiveLayerWidth)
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
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun fixed => factor *
      ((plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal)
    Measurable RQ ∧
      eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)) ∧
      ∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
        Measurable phi → Integrable phi nativeVolume →
        Integrable (fun state => Q state * phi (reader state)) source ∧
          Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
          (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
            factor * ∫ state, Q state * phi (reader state) ∂source := by
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
  let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let difference := fun fixed : Boundary =>
    (plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal
  let RQ := fun fixed : Boundary => factor * difference fixed
  let gain := epsilon ^ upsilon *
    |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)
  have signedBound :=
    OriginalCrossTopActualSignedRNBound.measurable_and_eLpNorm_top_signed_rnDeriv_le_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 tau hsmall
      upsilon hupsilon Cstar Q hQ bound support
  change Measurable RQ ∧ eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal gain at signedBound
  change Measurable RQ ∧ eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal gain ∧ _
  refine ⟨signedBound.1, signedBound.2, ?_⟩
  intro phi hphi phiL1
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
  have positiveWeight : (fun state => ENNReal.ofReal |positiveTest state|) =
      (fun state : Original => ENNReal.ofReal (Q state)) := by
    funext state
    change ENNReal.ofReal |max (Q state) 0| = ENNReal.ofReal (Q state)
    rw [abs_of_nonneg (le_max_right (Q state) 0), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_zero]
  have negativeWeight : (fun state => ENNReal.ofReal |negativeTest state|) =
      (fun state : Original => ENNReal.ofReal (-Q state)) := by
    funext state
    change ENNReal.ofReal |max (-Q state) 0| = ENNReal.ofReal (-Q state)
    rw [abs_of_nonneg (le_max_right (-Q state) 0), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_zero]
  have positiveDomination :=
    (OriginalCrossTopActualLogMarginalGain.normalized_rnDeriv_le_and_marginal_le_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 tau hsmall
      upsilon hupsilon Cstar positiveTest measurablePositive positiveBound positiveSupport).2
  have negativeDomination :=
    (OriginalCrossTopActualLogMarginalGain.normalized_rnDeriv_le_and_marginal_le_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 tau hsmall
      upsilon hupsilon Cstar negativeTest measurableNegative negativeBound negativeSupport).2
  rw [positiveWeight] at positiveDomination
  rw [negativeWeight] at negativeDomination
  change ENNReal.ofReal factor • plus ≤ ENNReal.ofReal gain • nativeVolume at positiveDomination
  change ENNReal.ofReal factor • minus ≤ ENNReal.ofReal gain • nativeVolume at negativeDomination
  have factorPositive : 0 < factor :=
    zpow_pos he (definition73AssociatedEpsilonExponent d data.incidence)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite nativeVolume := by
    change SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have readerMeasurable : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  obtain ⟨positiveL1, sourcePositiveL1, positivePairing⟩ :=
    OriginalNonserialCCActualSignedRNPairing.positive_weight_pairing
      source nativeVolume reader readerMeasurable Q hQ factor gain factorPositive
      positiveDomination phi hphi phiL1
  obtain ⟨negativeL1, sourceNegativeL1, negativePairing⟩ :=
    OriginalNonserialCCActualSignedRNPairing.positive_weight_pairing
      source nativeVolume reader readerMeasurable (fun state => -Q state) hQ.neg
      factor gain factorPositive negativeDomination phi hphi phiL1
  have pointwise (state : Original) :
      max (Q state) 0 * phi (reader state) - max (-Q state) 0 * phi (reader state) =
        Q state * phi (reader state) := by
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have sourceL1 : Integrable (fun state => Q state * phi (reader state)) source :=
    (sourcePositiveL1.sub sourceNegativeL1).congr (Filter.Eventually.of_forall pointwise)
  have differenceL1 : Integrable (fun fixed => phi fixed * difference fixed) nativeVolume :=
    (positiveL1.sub negativeL1).congr (Filter.Eventually.of_forall fun fixed =>
      (mul_sub (phi fixed) _ _).symm)
  have differencePairing : (∫ fixed, phi fixed * difference fixed ∂nativeVolume) =
      ∫ state, Q state * phi (reader state) ∂source := by
    calc
      _ = ∫ fixed, phi fixed * (plus.rnDeriv nativeVolume fixed).toReal -
          phi fixed * (minus.rnDeriv nativeVolume fixed).toReal ∂nativeVolume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun fixed => mul_sub (phi fixed) _ _
      _ = (∫ fixed, phi fixed * (plus.rnDeriv nativeVolume fixed).toReal ∂nativeVolume) -
          (∫ fixed, phi fixed * (minus.rnDeriv nativeVolume fixed).toReal ∂nativeVolume) :=
        integral_sub positiveL1 negativeL1
      _ = (∫ state, max (Q state) 0 * phi (reader state) ∂source) -
          (∫ state, max (-Q state) 0 * phi (reader state) ∂source) := by
        rw [positivePairing, negativePairing]
      _ = ∫ state, max (Q state) 0 * phi (reader state) -
          max (-Q state) 0 * phi (reader state) ∂source :=
        (integral_sub sourcePositiveL1 sourceNegativeL1).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall pointwise)
  refine ⟨sourceL1, ?_, ?_⟩
  · exact (differenceL1.const_mul factor).congr (Filter.Eventually.of_forall fun fixed => by
      change factor * (phi fixed * difference fixed) = phi fixed * (factor * difference fixed)
      ring)
  · calc
      _ = ∫ fixed, factor * (phi fixed * difference fixed) ∂nativeVolume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun fixed => by
          change phi fixed * (factor * difference fixed) = factor * (phi fixed * difference fixed)
          ring
      _ = factor * (∫ fixed, phi fixed * difference fixed ∂nativeVolume) :=
        integral_const_mul factor _
      _ = factor * ∫ state, Q state * phi (reader state) ∂source := by rw [differencePairing]

end

end Boltzmann.Molecule.OriginalCrossTopSignedRNPairing
