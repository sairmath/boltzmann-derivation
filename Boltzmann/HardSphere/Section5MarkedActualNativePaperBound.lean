module

public import Boltzmann.HardSphere.Section5MarkedActualNativeLocal
public import Boltzmann.HardSphere.Section5RetainedNativeContraction
public import Boltzmann.HardSphere.Definition514CanonicalComponentRegularity
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# Preserve the native PAPER kernel when bounding the actual marked term

The original `none` multiplier is its O sign times its complete BODY and
ordered-contact weight times its complete AL-prime product. Only the sign
and AL-prime are bounded here. The resulting PAPER operator has exactly the
same molecule, deletion, original O indexing, and complete raw fibers.

The old native PAPER L1 theorem supplies genuine integrable nonroot
sections from input L1. This yields an AE original-root bound for the
epsilon-scaled absolute signed marginal. No geometric integral or output
L1 premise is used. This is the per-presentation comparison needed before
the original marked class average is bounded by the full prefix history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev localM := definition514ActualComponentOneLayerMolecule (owner split small) Hprev none
private abbrev localIndex := definition57ExactPaperOAtomIndexing_of_forest (localM split small Hprev)
  ((definition514ActualComponentRestriction (owner split small) Hprev none).deletedClusterGraph_isForest_of_source
    (owner split small).2.1.2.2.2.2.2)
private abbrev localBoundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (localM split small Hprev) (markedActualDeletion split small Hprev roots none)
  (markedActualComponentBounds split small Hprev roots none) (localM split small Hprev).molecule.labels.injective

private theorem localClusterBounds :
    Definition57ExactEveryClusterWithinBounds parameters (localM split small Hprev).molecule :=
  (definition57ExactFAtRoot_canonicalComponentRestriction (owner split small)
    (definition514CanonicalResidualComponents (owner split small).1 Hprev)).1.2.2.2.2.1

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private abbrev nativeWeight := canonicalNativePaperWeight (localM split small Hprev)
  (markedActualDeletion split small Hprev roots none) (markedActualComponentBounds split small Hprev roots none)
  hd positive parameters.Lambda parameters.Gamma tau (localIndex split small Hprev)

private abbrev nativeFlow := fun initial => geometricTrajectory
  (markedActualDeletion split small Hprev roots none) Identity.equivFin hd positive tau initial tau.1

private def nativePaper (input : Configuration d (localM split small Hprev).molecule.data.incidence.lineCount → ℝ) :=
  phaseFiberSumReal (nativeFlow split small Hprev roots hd positive tau)
    (fun initial => nativeWeight split small Hprev roots hd positive tau initial * input initial)

private theorem nativeWeight_nonnegative
    (initial : Configuration d (localM split small Hprev).molecule.data.incidence.lineCount) :
    0 ≤ nativeWeight split small Hprev roots hd positive tau initial := by
  let point := (canonicalProductCoordinates (localM split small Hprev)
    (markedActualComponentBounds split small Hprev roots none) d).symm (initial, 0)
  change 0 ≤ clusterSupportIndicator (localM split small Hprev) (localBoundary split small Hprev roots)
      hd positive parameters.Lambda parameters.Gamma tau.1 point *
    definition57PropositionIndicator (paperOrderedContactEvent (localM split small Hprev)
      (localBoundary split small Hprev roots) hd positive parameters.Lambda parameters.Gamma tau.1
      (localIndex split small Hprev) point)
  apply mul_nonneg
  · unfold clusterSupportIndicator
    apply Finset.prod_nonneg
    intro cluster _
    split_ifs <;> norm_num
  · unfold definition57PropositionIndicator
    split_ifs <;> norm_num

private theorem abs_nativeWeight_le_paper
    (initial : Configuration d (localM split small Hprev).molecule.data.incidence.lineCount) :
    |markedActualNativeLocalWeight split small Hprev roots hd positive tau none initial| ≤
      nativeWeight split small Hprev roots hd positive tau initial := by
  let point := (canonicalProductCoordinates (localM split small Hprev)
    (markedActualComponentBounds split small Hprev roots none) d).symm (initial, 0)
  have sign : |overlapAtomSign (localM split small Hprev).molecule.data| = 1 := by
    rcases overlapAtomSign_eq_one_or_neg_one (localM split small Hprev).molecule.data with one | neg
    · simp only [one, abs_one]
    · simp only [neg, abs_neg, abs_one]
  have allowed : |markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev
      hd positive tau.1 point none| ≤ 1 := by
    unfold markedActualAllowedMultiplier
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro overlap _
      exact abs_nonneg _
    · intro overlap _
      unfold restrictedCBaseNoninteractionFactor definition57PropositionIndicator
      split_ifs <;> norm_num
  change |overlapAtomSign (localM split small Hprev).molecule.data *
      nativeWeight split small Hprev roots hd positive tau initial *
      markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1 point none| ≤ _
  rw [abs_mul, abs_mul, sign, one_mul,
    abs_of_nonneg (nativeWeight_nonnegative split small Hprev roots hd positive tau initial)]
  exact (mul_le_mul_of_nonneg_left allowed
    (nativeWeight_nonnegative split small Hprev roots hd positive tau initial)).trans_eq (mul_one _)

/-- On every original complete native fiber, the actual signed `none`
operator is bounded by its SAME chronological PAPER operator on absolute
input. No fiber, deletion, clock, or O index is replaced. -/
theorem abs_markedActualNativeNone_le_paper
    (input : Configuration d (localM split small Hprev).molecule.data.incidence.lineCount → ℝ)
    (output : Configuration d (localM split small Hprev).molecule.data.incidence.lineCount) :
    |markedActualNativeLocalOperator split small Hprev roots hd positive tau none input output| ≤
      phaseFiberSumReal (fun initial => geometricTrajectory (markedActualDeletion split small Hprev roots none)
        Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight (localM split small Hprev)
          (markedActualDeletion split small Hprev roots none) (markedActualComponentBounds split small Hprev roots none)
          hd positive parameters.Lambda parameters.Gamma tau (localIndex split small Hprev) initial * |input initial|)
        output := by
  let flow := nativeFlow split small Hprev roots hd positive tau
  have finite := finite_fiber_alexanderModifiedFlow hd positive
    (allOGeometricGoverning (markedActualDeletion split small Hprev roots none) Identity.equivFin tau) tau.1 output
  letI : Fintype {initial // flow initial = output} := finite.fintype
  change |∑' initial : {initial // flow initial = output},
      markedActualNativeLocalWeight split small Hprev roots hd positive tau none initial.1 * input initial.1| ≤
    ∑' initial : {initial // flow initial = output},
      nativeWeight split small Hprev roots hd positive tau initial.1 * |input initial.1|
  simp only [tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro initial _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_nativeWeight_le_paper split small Hprev roots hd positive tau initial.1) (abs_nonneg _)

/-- Genuine input L1 gives the original-root AE comparison of the signed
marked marginal with its SAME native PAPER marginal, including the original
epsilon factor. PAPER L1 is derived from the original component caps. -/
theorem ae_abs_markedActualNativeNone_integral_le_paper
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (input : Configuration d (localM split small Hprev).molecule.data.incidence.lineCount → ℝ)
    (inputL1 : Integrable input) :
    ∀ᵐ root : MoleculeRootConfiguration d (localM split small Hprev).molecule.data ∂volume,
      |associatedIntegralEpsilonFactor d (localM split small Hprev).molecule.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d (localM split small Hprev).molecule.data,
          markedActualNativeLocalOperator split small Hprev roots hd positive tau none input
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))| ≤
      associatedIntegralEpsilonFactor d (localM split small Hprev).molecule.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d (localM split small Hprev).molecule.data,
          phaseFiberSumReal (fun initial => geometricTrajectory (markedActualDeletion split small Hprev roots none)
            Identity.equivFin hd positive tau initial tau.1)
            (fun initial => canonicalNativePaperWeight (localM split small Hprev)
              (markedActualDeletion split small Hprev roots none) (markedActualComponentBounds split small Hprev roots none)
              hd positive parameters.Lambda parameters.Gamma tau (localIndex split small Hprev) initial * |input initial|)
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) := by
  let M := localM split small Hprev
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.molecule.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.molecule.data)) := Measure.pi.sigmaFinite _
  have paperL1 : Integrable (nativePaper split small Hprev roots hd positive tau (fun initial => |input initial|)) :=
    (canonicalNativePaperOperator_L1_bound M (markedActualDeletion split small Hprev roots none)
      (markedActualComponentBounds split small Hprev roots none) (localClusterBounds split small Hprev)
      hd positive ((by decide : 1 ≤ 2).trans split.two_le_Lambda) tau (localIndex split small Hprev)
      f0 finite (fun initial => |input initial|) inputL1.abs).1
  let chart := moleculeConfigurationSplitMeasurableEquiv d M.molecule.data Identity.equivFin
  have inverse : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d M.molecule.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d M.molecule.data)))
      (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.molecule.data Identity.equivFin).symm
  have sections := (inverse.integrable_comp_of_integrable paperL1).prod_right_ae
  filter_upwards [sections] with root sectionL1
  simp only [Function.comp_apply, chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] at sectionL1
  let signed := fun nonroot : MoleculeNonrootConfiguration d M.molecule.data =>
    markedActualNativeLocalOperator split small Hprev roots hd positive tau none input
      (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))
  have bounded : (∫ nonroot, |signed nonroot|) ≤
      ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
        nativePaper split small Hprev roots hd positive tau (fun initial => |input initial|)
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) sectionL1
      (Filter.Eventually.of_forall (fun _ =>
        abs_markedActualNativeNone_le_paper split small Hprev roots hd positive tau input _))
  have integralBound := (show |∫ nonroot, signed nonroot| ≤ ∫ nonroot, |signed nonroot| by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm signed).trans bounded
  rw [abs_mul, abs_of_nonneg (associatedIntegralEpsilonFactor_pos positive).le]
  exact mul_le_mul_of_nonneg_left integralBound (associatedIntegralEpsilonFactor_pos positive).le

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
