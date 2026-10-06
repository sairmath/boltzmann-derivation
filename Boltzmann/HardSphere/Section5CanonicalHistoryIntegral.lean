module

public import Boltzmann.HardSphere.Section5CanonicalHistoryWeightedTransfer

/-!
# A genuine weighted history-integral interchange

The original paper operator commutes with integration over frozen history
coordinates. Joint input L1 supplies input sections; the actual null-image
law removes every bad section from each raw output fiber. Joint output L1
comes from the preceding actual weighted transfer theorem, not from an
extra conditional-integrability hypothesis.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The complete original chronological paper operator commutes with the
history integral at AE actual outputs. The history sections of the output
kernel are integrable, derived from joint input L1 and original cluster caps.
Neither a per-section L1 oracle nor an unweighted geometric measurability
premise is supplied. -/
theorem ae_canonicalPaperOperator_historyIntegral
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d N ell : ℕ} {parameters : Definition57Parameters}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing M)
    (density : Definition51FullConfiguration d N × R → ℝ) (inputL1 : Integrable density) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
    let weight := fun initial => paperWeight M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index
    let flow := canonicalGeometricUpdate M deleted bounds hd positive tau tau.1
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      Integrable (fun history : R => phaseFiberSumReal flow
        (fun initial => weight initial * density (initial, history)) output) ∧
      phaseFiberSumReal flow (fun initial => weight initial * ∫ history : R, density (initial, history)) output =
        ∫ history : R, phaseFiberSumReal flow (fun initial => weight initial * density (initial, history)) output := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let weight := fun initial => paperWeight M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index
  let flow := canonicalGeometricUpdate M deleted bounds hd positive tau tau.1
  have joint := (integrable_integral_canonicalPaperHistoryOperator M deleted bounds clusterBounds
    hd positive capPositive tau index density inputL1).1
  let bad := {initial : Definition51FullConfiguration d N |
    ¬ Integrable (fun history : R => density (initial, history))}
  have badNull : volume bad = 0 := ae_iff.mp inputL1.prod_right_ae
  have imageNull := canonicalGeometricUpdate_null_image M deleted bounds hd positive tau tau.1 bad badNull
  filter_upwards [joint.prod_right_ae, measure_eq_zero_iff_ae_notMem.mp imageNull]
    with output outputL1 outside
  refine ⟨outputL1, ?_⟩
  let Fiber := {initial : Definition51FullConfiguration d N // flow initial = output}
  haveI : Finite Fiber := (canonicalGeometricUpdate_finite_fiber M deleted bounds hd positive tau tau.1 output).to_subtype
  letI : Fintype Fiber := Fintype.ofFinite Fiber
  have fiberSection (initial : Fiber) : Integrable (fun history : R => weight initial.1 * density (initial.1, history)) := by
    have good : Integrable (fun history : R => density (initial.1, history)) := by
      by_contra absent
      exact outside ⟨initial.1, absent, initial.2⟩
    exact good.const_mul (weight initial.1)
  change (∑' initial : Fiber, weight initial.1 * ∫ history : R, density (initial.1, history)) =
    ∫ history : R, ∑' initial : Fiber, weight initial.1 * density (initial.1, history)
  simp_rw [tsum_fintype]
  rw [integral_finsetSum Finset.univ (fun initial _ => fiberSection initial)]
  apply Finset.sum_congr rfl
  intro initial _
  exact (integral_const_mul (weight initial.1) _).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
