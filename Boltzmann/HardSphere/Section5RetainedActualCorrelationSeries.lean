module

public import Boltzmann.HardSphere.Section5RetainedFixedAmbientIntegral
public import Boltzmann.HardSphere.Section5ActualInitialTailL1
public import Boltzmann.HardSphere.Section4ActualPositiveIteration

/-!
# The original factorial tail series inside the retained Penrose operator

Chapter 4 supplies actual input summability. The native geometric forward
null-image law removes every exceptional predecessor. Its genuine finite
fibers then justify the inner series exchange, before any nonroot integral.
No convergence of already integrated output rows is used backwards.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

variable {d ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (caps : ℕ → ℕ) (Gamma L : ℕ)
  (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (weight : Configuration d M.molecule.data.incidence.lineCount → ℝ)

local notation "m" => RawIncidence.lineCount (MoleculeData.incidence
  (LabeledMolecule.data (Definition57OneLayerMolecule.molecule M)))
local notation "flow" => fun initial => geometricTrajectory deleted
  Identity.equivFin hd positive tau initial (Subtype.val tau)
local notation "sector" => actualTruncatedInitialSector hd positive caps Gamma (Subtype.val tau) L f0

include capPositive finite in
private theorem ae_original_weighted_series :
    ∀ᵐ output : Configuration d m ∂volume,
      Summable (fun k : ℕ => (inverseFactorial k).toReal *
        phaseFiberSumReal flow (fun initial => weight initial *
          ∫ tail : Configuration d k, sector (m + k) (appendConfiguration initial tail)) output) ∧
      (∑' k : ℕ, (inverseFactorial k).toReal *
        phaseFiberSumReal flow (fun initial => weight initial *
          ∫ tail : Configuration d k, sector (m + k) (appendConfiguration initial tail)) output) =
        (epsilon ^ (m * (d - 1)))⁻¹ *
          phaseFiberSumReal flow (fun initial => weight initial *
            actualSignedCorrelation epsilon sector m initial) output := by
  let term (k : ℕ) (initial : Configuration d m) : ℝ :=
    (inverseFactorial k).toReal * ∫ tail : Configuration d k,
      sector (m + k) (appendConfiguration initial tail)
  have summableInputs : ∀ᵐ initial : Configuration d m ∂volume, Summable (fun k => term k initial) :=
    (ae_actualCorrelationSeries_summable hd positive caps Gamma tau.1 tau.2 L capPositive f0 finite m).mono
      (fun _ good => good.1)
  have badNull : volume {initial : Configuration d m | ¬ Summable (fun k => term k initial)} = 0 :=
    ae_iff.mp summableInputs
  have imageNull : volume (flow '' {initial : Configuration d m | ¬ Summable (fun k => term k initial)}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  have finiteFiber : {initial : Configuration d m | flow initial = output}.Finite :=
    finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 output
  letI : Fintype {initial : Configuration d m // flow initial = output} := finiteFiber.fintype
  let row (initial : {initial : Configuration d m // flow initial = output}) (k : ℕ) : ℝ :=
    weight initial.1 * term k initial.1
  have each (initial : {initial : Configuration d m // flow initial = output}) : Summable (row initial) := by
    have good : Summable (fun k => term k initial.1) := by
      by_contra bad
      exact outside ⟨initial.1, bad, initial.2⟩
    exact good.mul_left (weight initial.1)
  have scalarRead (k : ℕ) : (inverseFactorial k).toReal *
      phaseFiberSumReal flow (fun initial => weight initial *
        ∫ tail : Configuration d k, sector (m + k) (appendConfiguration initial tail)) output =
        ∑ initial : {initial : Configuration d m // flow initial = output}, row initial k := by
    simp only [phaseFiberSumReal, tsum_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro initial _
    dsimp only [row, term]
    ring
  have outerSummable : Summable (fun k => ∑ initial, row initial k) :=
    summable_sum (fun initial _ => each initial)
  refine ⟨outerSummable.congr (fun k => (scalarRead k).symm), ?_⟩
  simp_rw [scalarRead]
  rw [Summable.tsum_finsetSum (fun initial _ => each initial)]
  have rowRead (initial : {initial : Configuration d m // flow initial = output}) :
      (∑' k, row initial k) = weight initial.1 * (epsilon ^ (m * (d - 1)))⁻¹ *
        actualSignedCorrelation epsilon sector m initial.1 := by
    dsimp only [row]
    rw [tsum_mul_left]
    unfold actualSignedCorrelation
    dsimp only [term]
    have nonzero : epsilon ^ (m * (d - 1)) ≠ 0 := pow_ne_zero _ positive.ne'
    field_simp
  simp_rw [rowRead]
  simp only [phaseFiberSumReal, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro initial _
  ring


/-- The original complete signed native retained operator commutes with
its genuine previous factorial tail series, giving the original correlation
and its exact inverse epsilon normalization. -/
theorem ae_retainedOperator_actualCorrelationSeries
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let nativeM := retainedCanonicalOneLayer split
    let count := nativeM.molecule.data.incidence.lineCount
    let nativeFlow := fun initial => geometricTrajectory (retainedCanonicalDeletion split)
      Identity.equivFin hd positive tau initial tau.1
    let multiplier := retainedNativePenroseWeight hd positive tau split small
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    ∀ᵐ output : Configuration d count ∂volume,
      Summable (fun k : ℕ => (inverseFactorial k).toReal *
        phaseFiberSumReal nativeFlow (fun initial => multiplier initial *
          ∫ tail : Configuration d k, previous (count + k) (appendConfiguration initial tail)) output) ∧
      (∑' k : ℕ, (inverseFactorial k).toReal *
        phaseFiberSumReal nativeFlow (fun initial => multiplier initial *
          ∫ tail : Configuration d k, previous (count + k) (appendConfiguration initial tail)) output) =
        (epsilon ^ (count * (d - 1)))⁻¹ * phaseFiberSumReal nativeFlow
          (fun initial => multiplier initial * actualSignedCorrelation epsilon previous count initial) output :=
  ae_original_weighted_series (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
    hd positive tau caps parameters.Gamma L capPositive f0 finite (retainedNativePenroseWeight hd positive tau split small)

include capPositive finite in
/-- The full chronological error majorant has the same original series
identification with absolute previous correlation. Positivity comes from
actual Chapter 4 evolution of the original nonnegative initial law. -/
theorem ae_paperMajorant_actualCorrelationSeries
    {N : ℕ} (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (Lambda : ℕ) (index : Definition57ExactPaperOAtomIndexing M) :
    let multiplier := canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index
    ∀ᵐ output : Configuration d m ∂volume,
      Summable (fun k : ℕ => (inverseFactorial k).toReal *
        phaseFiberSumReal flow (fun initial => multiplier initial *
          ∫ tail : Configuration d k, |sector (m + k) (appendConfiguration initial tail)|) output) ∧
      (∑' k : ℕ, (inverseFactorial k).toReal *
        phaseFiberSumReal flow (fun initial => multiplier initial *
          ∫ tail : Configuration d k, |sector (m + k) (appendConfiguration initial tail)|) output) =
        (epsilon ^ (m * (d - 1)))⁻¹ * phaseFiberSumReal flow
          (fun initial => multiplier initial * |actualSignedCorrelation epsilon sector m initial|) output := by
  have nonnegative (count : ℕ) (point : Configuration d count) : 0 ≤ sector count point :=
    actualTruncatedIteration_nonneg hd positive caps Gamma tau.1 L _
      (fun _ => ENNReal.toReal_nonneg) point
  have correlationNonnegative (point : Configuration d m) : 0 ≤ actualSignedCorrelation epsilon sector m point :=
    mul_nonneg (pow_nonneg positive.le _) (tsum_nonneg (fun k =>
      mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun tail => nonnegative (m + k) _))))
  dsimp only
  simp_rw [abs_of_nonneg (nonnegative _ _), abs_of_nonneg (correlationNonnegative _)]
  exact ae_original_weighted_series M deleted hd positive tau caps Gamma L capPositive f0 finite
    (canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
