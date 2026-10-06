module

public import Boltzmann.HardSphere.Section5ActualCausalOperatorSymmetry
public import Boltzmann.HardSphere.Section4ActualGrandCanonical

/-!
# Original actual factorial marginals and correlations are AE symmetric

Extend a retained-coordinate permutation by the identity on the integrated
tail. Actual Chapter 4 symmetry and the original append Fubini chart give
marginal symmetry, and countably many such identities give symmetry of
the unchanged original correlation. No pointwise selected-flow symmetry
or replacement correlation is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal BigOperators
noncomputable section

private def headPermutation {m : ℕ} (permutation : Equiv.Perm (Fin m)) (k : ℕ) : Equiv.Perm (Fin (m + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr permutation (Equiv.refl (Fin k))).trans finSumFinEquiv)

private theorem append_permutation {d m k : ℕ} (permutation : Equiv.Perm (Fin m))
    (head : Configuration d m) (tail : Configuration d k) :
    relabelConfiguration (headPermutation permutation k) (appendConfiguration head tail) =
      appendConfiguration (relabelConfiguration permutation head) tail := by
  funext particle
  refine Fin.addCases (fun left => ?_) (fun right => ?_) particle
  · simp [relabelConfiguration, headPermutation]
  · simp [relabelConfiguration, headPermutation]

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (L : ℕ) (f0 : OneParticleProbabilityDensity d)

private theorem sector_symmetric (N : ℕ) (permutation : Equiv.Perm (Fin N)) :
    (fun initial => actualTruncatedInitialSector hd positive caps Gamma tau L f0 N
      (relabelConfiguration permutation initial)) =ᵐ[volume]
      actualTruncatedInitialSector hd positive caps Gamma tau L f0 N := by
  apply ae_actualTruncatedIteration_symmetric hd positive caps Gamma tau L
    (fun initial => (initialSectorDensity epsilon f0 initial).toReal)
  intro other
  exact Filter.Eventually.of_forall (fun initial => congrArg ENNReal.toReal
    (permutationInvariant_initialSectorDensity epsilon f0 other initial))

/-- Every original previous factorial-tail marginal is AE symmetric in
its retained variables, with the integrated tail left unchanged. -/
theorem ae_actualPreviousMarginal_symmetric (m k : ℕ) (permutation : Equiv.Perm (Fin m)) :
    (fun head => ∫ tail : Configuration d k, actualTruncatedInitialSector hd positive caps Gamma tau L f0 (m + k)
      (appendConfiguration (relabelConfiguration permutation head) tail)) =ᵐ[volume]
    (fun head => ∫ tail : Configuration d k, actualTruncatedInitialSector hd positive caps Gamma tau L f0 (m + k)
      (appendConfiguration head tail)) := by
  haveI : SigmaFinite (volume : Measure (Configuration d m)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d k)) := Measure.pi.sigmaFinite _
  have original := sector_symmetric hd positive caps Gamma tau L f0 (m + k) (headPermutation permutation k)
  have joint := (measurePreserving_configurationAppendMeasurableEquiv d m k).quasiMeasurePreserving.ae original
  filter_upwards [Measure.ae_ae_of_ae_prod joint] with head same
  apply integral_congr_ae
  filter_upwards [same] with tail equal
  simpa only [configurationAppendMeasurableEquiv_apply, append_permutation] using equal

/-- The literal previous actual signed correlation is AE invariant under
every retained particle permutation. Its original density, factorials and
epsilon factor are unchanged. -/
theorem ae_actualSignedCorrelation_symmetric (m : ℕ) (permutation : Equiv.Perm (Fin m)) :
    (fun head => actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps Gamma tau L f0) m
      (relabelConfiguration permutation head)) =ᵐ[volume]
    actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps Gamma tau L f0) m := by
  filter_upwards [ae_all_iff.mpr (fun k => ae_actualPreviousMarginal_symmetric hd positive caps Gamma tau L f0 m k permutation)]
    with head same
  unfold actualSignedCorrelation
  apply congrArg (fun value => epsilon ^ (m * (d - 1)) * value)
  exact tsum_congr (fun k => congrArg (fun value => (inverseFactorial k).toReal * value) (same k))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
