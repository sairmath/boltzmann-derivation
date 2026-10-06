module

public import Boltzmann.HardSphere.Section5ActualSectorAESymmetry
public import Boltzmann.HardSphere.Section5ActualGrandCanonicalSeries

/-!
# Sum the original normalized actual expansion over all particle numbers

Actual previous-layer data supplies the finite-sector expansion and both
complete regular/error norm-series bounds. Absolute convergence justifies
all infinite sums, addition, the unchanged actual error estimate, and the
original finite class/particle-number exchange. Further identification with
the retained Penrose operator in (5.34) is not part of this result.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal ENNReal BigOperators
noncomputable section

private theorem sum_expansion {I J : Type*} [Finite I] [Finite J]
    (term error : ℕ → ℝ) (regular : I → ℕ → ℝ) (majorant : J → ℕ → ℝ)
    (regularNorm : ∀ i, Summable (fun n => ‖regular i n‖))
    (majorantNorm : ∀ j, Summable (fun n => ‖majorant j n‖))
    (expansion : ∀ n, term n = (∑' i, regular i n) + error n)
    (bound : ∀ n, |error n| ≤ ∑' j, majorant j n) :
    Summable error ∧ Summable term ∧
      (∑' n, term n) = (∑' i, ∑' n, regular i n) + ∑' n, error n ∧
      |∑' n, error n| ≤ ∑' j, ∑' n, majorant j n := by
  have regularJoint : Summable (fun pair : I × ℕ => ‖regular pair.1 pair.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨regularNorm, Summable.of_finite⟩
  have majorantJoint : Summable (fun pair : J × ℕ => ‖majorant pair.1 pair.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨majorantNorm, Summable.of_finite⟩
  have regularSigned : Summable (Function.uncurry regular) := regularJoint.of_norm
  have majorantSigned : Summable (Function.uncurry majorant) := majorantJoint.of_norm
  have regularColumns : Summable (fun n => ∑' i, regular i n) := by
    simpa only [Function.uncurry_def, Prod.swap_prod_mk] using regularSigned.prod_symm.prod
  have majorantColumns : Summable (fun n => ∑' j, majorant j n) := by
    simpa only [Function.uncurry_def, Prod.swap_prod_mk] using majorantSigned.prod_symm.prod
  have errorAbs : Summable (fun n => |error n|) := majorantColumns.of_norm_bounded (fun n => by
    simpa only [Real.norm_eq_abs, abs_abs] using bound n)
  have errorNorm : Summable (fun n => ‖error n‖) := by simpa only [Real.norm_eq_abs] using errorAbs
  have errorSummable : Summable error := errorNorm.of_norm
  have termSummable := (regularColumns.add errorSummable).congr (fun n => (expansion n).symm)
  refine ⟨errorSummable, termSummable, ?_, ?_⟩
  · calc
      _ = ∑' n, ((∑' i, regular i n) + error n) := tsum_congr expansion
      _ = (∑' n, ∑' i, regular i n) + ∑' n, error n := regularColumns.tsum_add errorSummable
      _ = _ := congrArg (fun value => value + ∑' n, error n) regularSigned.tsum_comm
  · calc
      _ ≤ ∑' n, |error n| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (show Summable (fun n => ‖error n‖) by simpa only [Real.norm_eq_abs] using errorAbs)
      _ ≤ ∑' n, ∑' j, majorant j n := Summable.tsum_le_tsum bound errorAbs majorantColumns
      _ = _ := majorantSigned.tsum_comm

/-- Original complete normalized grand-canonical expansion for the actual
previous density: every displayed series converges, and the SAME original
actual error is bounded by the complete full error class series. -/
theorem ae_actualPrevious_normalized_grandCanonical_expansion
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (ellPositive : 1 ≤ ell) (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let density := actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0
    let term := fun n (head : Configuration d s) => definition48InverseFactorialReal n *
      ∫ tail : Configuration d n, actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma
        tau.1 (density (s + n)) (actualTailAppend head tail)
    let error := fun n (head : Configuration d s) => definition48InverseFactorialReal n *
      ∫ tail : Configuration d n, actualFullErrorSum (ell := ell) (s_le_N := Nat.le_add_right s n)
        two hd positive tau (density (s + n)) (actualTailAppend head tail)
    ∀ᵐ head : Configuration d s ∂volume,
      Summable (fun n => error n head) ∧ Summable (fun n => term n head) ∧
      (∑' n, term n head) =
        (∑' cls : Definition511F parameters ell s, ∑' n,
          normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls (density (s + n)) head) +
        ∑' n, error n head ∧
      |∑' n, error n head| ≤ ∑' cls : Definition511FError parameters ell s, ∑' n,
        normalizedFullErrorSectorTerm hd positive tau cls (density (s + n)) head := by
  letI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := definition511FError_finite (parameters := parameters) (ell := ell) (s := s)
  have finiteSectors := ae_all_iff.mpr (fun n => ae_actualPreviousSector_normalized_expansion
    (fits := Nat.le_add_right s n) two hd positive tau ellPositive caps L capPositive f0)
  have regular := ae_all_iff.mpr (fun cls : Definition511F parameters ell s =>
    (actualPreviousRegularSeries_boundary two hd positive tau caps L capPositive f0 finite cls).ae_summable_norm)
  have majorant := ae_all_iff.mpr (fun cls : Definition511FError parameters ell s =>
    (actualPreviousErrorSeries_boundary two hd positive tau caps L capPositive f0 finite cls).ae_summable_norm)
  filter_upwards [finiteSectors, regular, majorant] with head sectors regularNorm majorantNorm
  exact sum_expansion _ _ _ _ regularNorm majorantNorm (fun n => (sectors n).1) (fun n => (sectors n).2)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
