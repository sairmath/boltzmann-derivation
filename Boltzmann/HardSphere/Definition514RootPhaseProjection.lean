module

public import Boltzmann.HardSphere.Definition514RootConfigurationDecomposition
public import Boltzmann.Molecule.Equation588AdjacentInterface

/-!
# The single-root phase in Definition 5.14

The normalized single-component representative has root-label set `{1}`.
We use its actual root-line/root-label equivalence, rather than identifying
label normalization with an identity map, to project its root configuration
onto one phase point.  Finite product volume is preserved, both for each
component and for the full residual-root/single-root decomposition.

This is a coordinate and measure statement only: no integrand localization,
operator factorization, (5.58), (5.61), or Proposition 5.16 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical

noncomputable section

private def singletonLabelEquivPUnit (S : Finset ℕ) (hS : S = {1}) :
    {label : ℕ // label ∈ S} ≃ PUnit.{1} where
  toFun := fun _ => PUnit.unit.{1}
  invFun := fun _ => ⟨1, by simp [hS]⟩
  left_inv := by
    intro label
    apply Subtype.ext
    exact (Finset.mem_singleton.mp (hS ▸ label.property)).symm
  right_inv := by intro point; cases point; rfl

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residual := canonicalComponentRestrictionLabeledMolecule M.1
  (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev normalizedSingle (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

/-- The actual normalized component's root carrier is a singleton, via its
root-label bijection and the proved root-label set `{1}`. -/
def definition514NormalizedSingleRootLineEquivPUnit
    (root : Definition514SingleRoot M Hprev) :
    RootLine (normalizedSingle M Hprev root).data.layers ≃ PUnit.{1} :=
  (LineLabeling.rootLineEquivRootLabelSet (normalizedSingle M Hprev root)).trans
    (singletonLabelEquivPUnit _
      (definition514NormalizedSingleComponent_rootLabelSet M Hprev root))

/-- The inverse singleton decoder is the root whose actual normalized
label is `1`; it is not an assumed identity on source labels. -/
theorem definition514NormalizedSingleRootLineEquivPUnit_symm_label
    (root : Definition514SingleRoot M Hprev) :
    (normalizedSingle M Hprev root).labels
      ((definition514NormalizedSingleRootLineEquivPUnit M Hprev root).symm
        PUnit.unit.{1}).1 = 1 := by
  change ((LineLabeling.rootLineEquivRootLabelSet
    (normalizedSingle M Hprev root))
      ((definition514NormalizedSingleRootLineEquivPUnit M Hprev root).symm
        PUnit.unit.{1})).1 = 1
  simp [definition514NormalizedSingleRootLineEquivPUnit, singletonLabelEquivPUnit]

/-- Root configurations of a normalized single component are exactly one
phase point, with the root decoded through its actual label bijection. -/
def definition514SingleRootPhaseMeasurableEquiv (d : ℕ)
    (root : Definition514SingleRoot M Hprev) :
    MoleculeRootConfiguration d (normalizedSingle M Hprev root).data ≃ᵐ
      PhasePoint d :=
  (MeasurableEquiv.piCongrLeft (fun _ : PUnit.{1} => PhasePoint d)
    (definition514NormalizedSingleRootLineEquivPUnit M Hprev root)).trans
      (MeasurableEquiv.funUnique PUnit.{1} (PhasePoint d))

/-- The phase projection literally evaluates the input at the unique
normalized root decoded above. -/
theorem definition514SingleRootPhaseMeasurableEquiv_apply (d : ℕ)
    (root : Definition514SingleRoot M Hprev)
    (z : MoleculeRootConfiguration d (normalizedSingle M Hprev root).data) :
    definition514SingleRootPhaseMeasurableEquiv M Hprev d root z =
      z ((definition514NormalizedSingleRootLineEquivPUnit M Hprev root).symm
        PUnit.unit.{1}) :=
  rfl

/-- A genuine one-coordinate finite product of phase volume becomes phase
volume under the actual singleton projection. -/
theorem measurePreserving_definition514SingleRootPhaseMeasurableEquiv (d : ℕ)
    (root : Definition514SingleRoot M Hprev) :
    MeasurePreserving
      (definition514SingleRootPhaseMeasurableEquiv M Hprev d root) := by
  exact (volume_preserving_funUnique PUnit.{1} (PhasePoint d)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : PUnit.{1} => PhasePoint d)
      (definition514NormalizedSingleRootLineEquivPUnit M Hprev root))

/-- Project every discarded normalized component onto its own root phase. -/
def definition514SingleRootPhasesMeasurableEquiv (d : ℕ) :
    (∀ root : Definition514SingleRoot M Hprev,
      MoleculeRootConfiguration d (normalizedSingle M Hprev root).data) ≃ᵐ
        (Definition514SingleRoot M Hprev → PhasePoint d) :=
  MeasurableEquiv.piCongrRight
    (fun root => definition514SingleRootPhaseMeasurableEquiv M Hprev d root)

/-- The finite family of single-root projections preserves product volume,
including when the discarded-component index is empty. -/
theorem measurePreserving_definition514SingleRootPhasesMeasurableEquiv (d : ℕ) :
    MeasurePreserving (definition514SingleRootPhasesMeasurableEquiv M Hprev d) := by
  exact volume_preserving_pi
    (fun root => measurePreserving_definition514SingleRootPhaseMeasurableEquiv
      M Hprev d root)

/-- The paper-shaped root coordinates: residual roots and one phase point
per discarded complete component reconstruct the original root configuration. -/
def definition514RootPhaseConfigurationMeasurableEquiv (d : ℕ) :
    (MoleculeRootConfiguration d (residual M Hprev).data ×
      (Definition514SingleRoot M Hprev → PhasePoint d)) ≃ᵐ
        MoleculeRootConfiguration d M.1.data :=
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.refl (MoleculeRootConfiguration d (residual M Hprev).data))
    (definition514SingleRootPhasesMeasurableEquiv M Hprev d).symm).trans
      (definition514RootConfigurationMeasurableEquiv M Hprev d)

/-- The complete residual-root/single-root-phase reconstruction preserves
the genuine finite product Lebesgue volume. -/
theorem measurePreserving_definition514RootPhaseConfigurationMeasurableEquiv
    (d : ℕ) :
    MeasurePreserving (definition514RootPhaseConfigurationMeasurableEquiv M Hprev d)
      ((volume : Measure (MoleculeRootConfiguration d (residual M Hprev).data)).prod
        (volume : Measure (Definition514SingleRoot M Hprev → PhasePoint d)))
      volume := by
  haveI : SigmaFinite (Measure.pi fun _ : RootLine (residual M Hprev).data.layers =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (Measure.pi fun _ : Definition514SingleRoot M Hprev =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  have hp := (MeasurePreserving.id
    (volume : Measure (MoleculeRootConfiguration d (residual M Hprev).data))).prod
      (MeasurePreserving.symm (definition514SingleRootPhasesMeasurableEquiv M Hprev d)
        (measurePreserving_definition514SingleRootPhasesMeasurableEquiv M Hprev d))
  exact (measurePreserving_definition514RootConfigurationMeasurableEquiv
    M Hprev d).comp hp

end

end Boltzmann.HardSphere
