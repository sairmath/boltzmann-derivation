module

public import Boltzmann.HardSphere.Section5ActualTensorClassMarkedProducts
public import Boltzmann.HardSphere.Section5ActualNativeRegularMarginal

/-!
# Root symmetry of the original complete regular marked-product sum

Group the finite original class sum by its actual nonroot count. Each
group reads the corresponding native tensor sector with its unchanged
epsilon factor. The accepted filtered graph/marginal covariance applies
to that genuine symmetric integrable tensor input, and finite regrouping
returns the original class sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)

private def markedSector (n : ℕ) (head : Configuration d s) : ℝ :=
  ∑' cls : Definition511F parameters ell s,
    if definition537Definition511FParticleCount cls = s + n then
      actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head else 0

private def tensorSector (n : ℕ) (head : Configuration d s) : ℝ :=
  ∑' cls : Definition511F parameters ell s,
    if definition537Definition511FParticleCount cls = s + n then
      normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls
        (actualCoherentTensorDensity (s + n) fA cumulant) head else 0

private theorem ae_markedSector_eq_tensorSector
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA) (previousL1 : ∀ H, Integrable (cumulant.coherent.value H)) (n : ℕ) :
    ∀ᵐ head : Configuration d s ∂volume,
      markedSector (ell := ell) two hd positive tau fA cumulant n head =
        epsilon ^ (-(((d - 1) * n : ℕ) : ℤ)) * tensorSector (ell := ell) two hd positive tau fA cumulant n head := by
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := Fintype.ofFinite (Definition511F parameters ell s)
  have every := ae_all_iff.mpr (fun cls : Definition511F parameters ell s =>
    ae_actualRegularClassMarkedProducts_eq_tensorSector two hd positive tau cls
      f0 finite fA factorL1 cumulant previousL1)
  filter_upwards [every] with head read
  unfold markedSector tensorSector
  simp only [tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro cls _
  by_cases counted : definition537Definition511FParticleCount cls = s + n
  · have nonroot : definition537Definition511FParticleCount cls - s = n := by omega
    rw [ite_eq_left counted, ite_eq_left counted]
    let value : ℕ → ℝ := fun count =>
      epsilon ^ (-(((d - 1) * count : ℕ) : ℤ)) *
        normalizedFullRegularSectorTerm (fits := Nat.le_add_right s count) two hd positive tau cls
          (actualCoherentTensorDensity (s + count) fA cumulant) head
    have original : actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head =
        value (definition537Definition511FParticleCount cls - s) := read cls
    exact original.trans (congrArg value nonroot)
  · rw [ite_eq_right counted, ite_eq_right counted, mul_zero]

private theorem ae_markedSector_symmetric
    (ellPositive : 1 ≤ ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA) (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (n : ℕ) (permutation : Equiv.Perm (Fin s)) :
    (fun head => markedSector (ell := ell) two hd positive tau fA cumulant n
      (relabelConfiguration permutation head)) =ᵐ[volume]
      markedSector (ell := ell) two hd positive tau fA cumulant n := by
  have read := ae_markedSector_eq_tensorSector (ell := ell) (s := s) two hd positive tau fA cumulant
    f0 finite factorL1 previousL1 n
  have moved := (measurePreserving_relabelConfiguration (d := d) permutation).quasiMeasurePreserving.ae read
  have symmetric := ae_actualNativeNormalizedRegularSum_symmetric (ell := ell) (fits := Nat.le_add_right s n)
    two hd positive tau ellPositive (actualCoherentTensorDensity (s + n) fA cumulant)
    (actualCoherentTensorDensity_integrable (s + n) fA cumulant factorL1 previousL1)
    (actualCoherentTensorDensity_symmetric (s + n) fA cumulant) permutation
  filter_upwards [read, moved, symmetric] with head same shifted invariant
  exact shifted.trans ((congrArg (fun value : ℝ => epsilon ^ (-(((d - 1) * n : ℕ) : ℤ)) * value)
    invariant).trans same.symm)

private def sectorCounts : Finset ℕ := by
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := Fintype.ofFinite (Definition511F parameters ell s)
  exact Finset.univ.image (fun cls : Definition511F parameters ell s => definition537Definition511FParticleCount cls - s)

private theorem original_sum_eq_sector_sum (head : Configuration d s) :
    (∑' cls : Definition511F parameters ell s,
      actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head) =
      ∑ n ∈ sectorCounts (parameters := parameters) (ell := ell) (s := s),
        markedSector (ell := ell) two hd positive tau fA cumulant n head := by
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := Fintype.ofFinite (Definition511F parameters ell s)
  symm
  unfold markedSector
  simp only [tsum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro cls _
  have fits := definition537_rootIndex_le_definition511FParticleCount cls
  have counted : definition537Definition511FParticleCount cls = s + (definition537Definition511FParticleCount cls - s) := by omega
  rw [Finset.sum_eq_single (definition537Definition511FParticleCount cls - s)]
  · exact ite_eq_left counted
  · intro n _ different
    apply ite_eq_right
    intro same
    exact different (by omega)
  · intro absent
    exact False.elim (absent (Finset.mem_image.mpr ⟨cls, Finset.mem_univ _, rfl⟩))

/-- The unchanged complete original regular class products are root
symmetric on their original paper coordinates. This is the actual
product-sum input to the proper-subset recurrence for the raw cumulant. -/
theorem ae_actualRegularClassMarkedProducts_sum_symmetric
    (ellPositive : 1 ≤ ell)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factorL1 : Integrable fA) (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (permutation : Equiv.Perm (Fin s)) :
    (fun head : Configuration d s => ∑' cls : Definition511F parameters ell s,
      actualRegularClassMarkedProducts two hd positive tau cls fA cumulant
        (relabelConfiguration permutation head)) =ᵐ[volume]
      (fun head => ∑' cls : Definition511F parameters ell s,
        actualRegularClassMarkedProducts two hd positive tau cls fA cumulant head) := by
  have every := ae_all_iff.mpr (fun n : ℕ => ae_markedSector_symmetric (ell := ell)
    two hd positive tau fA cumulant ellPositive f0 finite factorL1 previousL1 n permutation)
  filter_upwards [every] with head sectors
  rw [original_sum_eq_sector_sum two hd positive tau fA cumulant,
    original_sum_eq_sector_sum two hd positive tau fA cumulant]
  exact Finset.sum_congr rfl (fun n _ => sectors n)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
