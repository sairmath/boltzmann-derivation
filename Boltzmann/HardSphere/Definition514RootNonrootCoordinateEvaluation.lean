module

public import Boltzmann.HardSphere.Definition514ConfigurationInputFactorization
public import Boltzmann.HardSphere.Definition514PaperRootNonrootCoordinates

/-!
# Coordinate evaluation for the Definition 5.14 root/nonroot maps

C479 and C478 give separate measurable equivalences for root and nonroot
coordinates.  This file exposes their literal pointwise action through the
actual restricted C461 decoders.  These formulas are the compatibility
lemmas needed to compare the full phase-dependent input split from C481 with
the fixed-root integration coordinates from C483.

No integrand locality, operator identity, integral factorization, or instance
of (5.58), (5.59), (5.61), or Proposition 5.16 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical

noncomputable section

private def visibleComponentPhaseEquiv
    {α β ι : Type*} {γ : ι → Type*} (d : ℕ)
    (e : α ≃ β ⊕ (Σ i, γ i)) :
    ((β → PhasePoint d) × (∀ i, γ i → PhasePoint d)) ≃ᵐ
      (α → PhasePoint d) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (β → PhasePoint d))
    (MeasurableEquiv.piCurry (fun (_i : ι) (_j : γ _i) => PhasePoint d)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : β ⊕ (Σ i, γ i) => PhasePoint d)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ : α => PhasePoint d) e.symm)

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residual := canonicalComponentRestrictionLabeledMolecule M.1
  (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev normalizedSingle (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

/-- Evaluation of the actual root-coordinate reconstruction at a decoded
residual or normalized-single root line. -/
theorem definition514RootConfigurationMeasurableEquiv_apply_inverseRootLine
    (d : ℕ)
    (z : MoleculeRootConfiguration d (residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeRootConfiguration d (normalizedSingle M Hprev root).data))
    (part : RootLine (residual M Hprev).data.layers ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        RootLine (normalizedSingle M Hprev root).data.layers)) :
    definition514RootConfigurationMeasurableEquiv M Hprev d z
        ((definition514RootLineEquivResidualAndNormalizedSingleComponents
          M Hprev).symm part) =
      Sum.elim z.1 (fun entry => z.2 entry.1 entry.2) part := by
  change visibleComponentPhaseEquiv d
      (definition514RootLineEquivResidualAndNormalizedSingleComponents M Hprev) z
        ((definition514RootLineEquivResidualAndNormalizedSingleComponents
          M Hprev).symm part) = _
  unfold visibleComponentPhaseEquiv
  simp only [MeasurableEquiv.trans_apply]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases part <;> rfl

/-- Evaluation of the actual normalized exact-`T` nonroot-coordinate
reconstruction at a decoded residual or single-component nonroot line. -/
theorem definition514NormalizedComponentNonrootConfigurationMeasurableEquiv_apply_inverseNonrootLine
    (d : ℕ)
    (z : MoleculeNonrootConfiguration d (residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (normalizedSingle M Hprev root).data))
    (part : NonrootLine (residual M Hprev).data.layers ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        NonrootLine (normalizedSingle M Hprev root).data.layers)) :
    definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
        M Hprev d z
        ((definition514NonrootLineEquivResidualAndSingleComponents
          M Hprev).symm part) =
      Sum.elim z.1 (fun entry => z.2 entry.1 entry.2) part := by
  change visibleComponentPhaseEquiv d
      (definition514NonrootLineEquivResidualAndSingleComponents M Hprev) z
        ((definition514NonrootLineEquivResidualAndSingleComponents
          M Hprev).symm part) = _
  unfold visibleComponentPhaseEquiv
  simp only [MeasurableEquiv.trans_apply]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases part <;> rfl

end

end Boltzmann.HardSphere
