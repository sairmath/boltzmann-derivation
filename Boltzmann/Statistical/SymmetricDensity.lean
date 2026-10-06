module

public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Symmetric labeled configuration densities

Grand-canonical sector densities are functions on labeled configurations,
while the factor `1/N!` in equation (1.6) accounts for relabeling in the law.
This file keeps those two roles separate: permutation invariance is a property
of the density and no factorial is inserted into the density itself.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- An extended nonnegative density on the ambient labeled `N`-particle
configuration space. -/
abbrev ConfigurationDensity (d N : ℕ) :=
  Boltzmann.Configuration d N → ℝ≥0∞

/-- Pointwise invariance of a labeled density under every particle
permutation. -/
def PermutationInvariant {d N : ℕ} (W : ConfigurationDensity d N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (z : Boltzmann.Configuration d N),
    W (relabelConfiguration σ z) = W z

/-- A density is zero outside the paper's non-overlap domain. -/
def SupportedOnNonoverlap {d N : ℕ} (ε : ℝ)
    (W : ConfigurationDensity d N) : Prop :=
  ∀ z : Boltzmann.Configuration d N,
    ¬ Boltzmann.Nonoverlap ε z → W z = 0

/-- The product of one-particle factors on a labeled configuration. -/
def productDensity {d N : ℕ} (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    ConfigurationDensity d N :=
  fun z => ∏ i, f₀ (z i)

/-- The ambient zero-extension factor for `D_N^ε`. -/
noncomputable def nonoverlapIndicator (d N : ℕ) (ε : ℝ) :
    ConfigurationDensity d N := by
  classical
  exact fun z => if Boltzmann.Nonoverlap ε z then 1 else 0

@[simp]
theorem nonoverlapIndicator_of_nonoverlap {d N : ℕ} {ε : ℝ}
    {z : Boltzmann.Configuration d N} (hz : Boltzmann.Nonoverlap ε z) :
    nonoverlapIndicator d N ε z = 1 := by
  classical
  simp [nonoverlapIndicator, hz]

@[simp]
theorem nonoverlapIndicator_of_not_nonoverlap {d N : ℕ} {ε : ℝ}
    {z : Boltzmann.Configuration d N} (hz : ¬ Boltzmann.Nonoverlap ε z) :
    nonoverlapIndicator d N ε z = 0 := by
  classical
  simp [nonoverlapIndicator, hz]

/-- Every product density is symmetric because relabeling only permutes the
finite factors. -/
theorem permutationInvariant_productDensity {d N : ℕ}
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    PermutationInvariant (productDensity (N := N) f₀) := by
  classical
  intro σ z
  unfold productDensity relabelConfiguration
  simpa using σ.prod_comp Finset.univ (fun i => f₀ (z i)) (by simp)

/-- The non-overlap indicator is symmetric. -/
theorem permutationInvariant_nonoverlapIndicator (d N : ℕ) (ε : ℝ) :
    PermutationInvariant (nonoverlapIndicator d N ε) := by
  classical
  intro σ z
  change (if Boltzmann.Nonoverlap ε (relabelConfiguration σ z) then 1 else 0) =
    if Boltzmann.Nonoverlap ε z then 1 else 0
  rw [nonoverlap_relabelConfiguration_iff]

/-- The non-overlap indicator vanishes off `D_N^ε`. -/
theorem supportedOnNonoverlap_nonoverlapIndicator (d N : ℕ) (ε : ℝ) :
    SupportedOnNonoverlap ε (nonoverlapIndicator d N ε) := by
  intro z hz
  exact nonoverlapIndicator_of_not_nonoverlap hz

/-- Multiplying by the non-overlap indicator gives an ambient density
supported on `D_N^ε`. -/
theorem supportedOnNonoverlap_mul_indicator {d N : ℕ} (ε : ℝ)
    (W : ConfigurationDensity d N) :
    SupportedOnNonoverlap ε (fun z => W z * nonoverlapIndicator d N ε z) := by
  classical
  intro z hz
  simp [nonoverlapIndicator, hz]

/-- The non-overlap indicator is Borel measurable. -/
theorem measurable_nonoverlapIndicator (d N : ℕ) (ε : ℝ) :
    Measurable (nonoverlapIndicator d N ε) := by
  classical
  unfold nonoverlapIndicator
  exact Measurable.ite (Boltzmann.measurableSet_nonoverlapSet d N ε)
    measurable_const measurable_const

/-- A measurable one-particle factor has a measurable finite product density. -/
theorem measurable_productDensity {d N : ℕ}
    {f₀ : Boltzmann.PhasePoint d → ℝ≥0∞} (hf₀ : Measurable f₀) :
    Measurable (productDensity (N := N) f₀) := by
  classical
  unfold productDensity
  fun_prop

/-- Symmetry is preserved by pointwise multiplication. -/
theorem PermutationInvariant.mul {d N : ℕ}
    {W V : ConfigurationDensity d N}
    (hW : PermutationInvariant W) (hV : PermutationInvariant V) :
    PermutationInvariant (fun z => W z * V z) := by
  intro σ z
  change W (relabelConfiguration σ z) * V (relabelConfiguration σ z) = W z * V z
  rw [hW σ z, hV σ z]

/-- Multiplying a symmetric product density by the non-overlap indicator
remains symmetric. -/
theorem permutationInvariant_productDensity_mul_indicator {d N : ℕ}
    (ε : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) :
    PermutationInvariant (fun z =>
      productDensity (N := N) f₀ z * nonoverlapIndicator d N ε z) :=
  (permutationInvariant_productDensity f₀).mul
    (permutationInvariant_nonoverlapIndicator d N ε)

end

end Boltzmann.Statistical
