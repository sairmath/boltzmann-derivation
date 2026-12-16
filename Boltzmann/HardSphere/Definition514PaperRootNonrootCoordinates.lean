module

public import Boltzmann.HardSphere.Definition514RootPhaseProjection
public import Boltzmann.HardSphere.Definition514NormalizedComponentMeasure

/-!
# Paper-shaped root and nonroot coordinates for Definition 5.14

C480 replaces the root configuration of every normalized single component by
its one physical phase point.  C478 independently splits all integrated
nonroot variables.  Here the two genuine measure-preserving maps are combined
without identifying either representation with the original molecule.

The final fixed-root change of variables displays precisely the residual root
configuration and one root phase per discarded component.  It remains an
arbitrary-integrand coordinate theorem: no Penrose locality, product
integrand, (5.58), (5.59), (5.61), or Proposition 5.16 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical
open scoped ENNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residual := canonicalComponentRestrictionLabeledMolecule M.1
  (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev normalizedSingle (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

/-- Simultaneously reconstruct the original root and nonroot blocks from the
paper-shaped residual roots, one phase per discarded component, residual
nonroots, and normalized exact-`T` nonroots. -/
def definition514PaperRootNonrootComponentMeasurableEquiv (d : ℕ) :
    ((MoleculeRootConfiguration d (residual M Hprev).data ×
        (Definition514SingleRoot M Hprev → PhasePoint d)) ×
      (MoleculeNonrootConfiguration d (residual M Hprev).data ×
        (∀ root : Definition514SingleRoot M Hprev,
          MoleculeNonrootConfiguration d
            (normalizedSingle M Hprev root).data))) ≃ᵐ
      (MoleculeRootConfiguration d M.1.data ×
        MoleculeNonrootConfiguration d M.1.data) :=
  MeasurableEquiv.prodCongr
    (definition514RootPhaseConfigurationMeasurableEquiv M Hprev d)
    (definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
      M Hprev d)

/-- The simultaneous paper-shaped coordinate reconstruction preserves the
literal product of root and integrated nonroot phase Lebesgue volumes. -/
theorem measurePreserving_definition514PaperRootNonrootComponentMeasurableEquiv
    (d : ℕ) :
    MeasurePreserving
      (definition514PaperRootNonrootComponentMeasurableEquiv M Hprev d)
      (((volume : Measure (MoleculeRootConfiguration d
          (residual M Hprev).data)).prod
          (volume : Measure (Definition514SingleRoot M Hprev → PhasePoint d))).prod
        ((volume : Measure (MoleculeNonrootConfiguration d
          (residual M Hprev).data)).prod
          (volume : Measure (∀ root : Definition514SingleRoot M Hprev,
            MoleculeNonrootConfiguration d
              (normalizedSingle M Hprev root).data))))
      ((volume : Measure (MoleculeRootConfiguration d M.1.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d M.1.data))) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d
      (residual M Hprev).data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure
      (Definition514SingleRoot M Hprev → PhasePoint d)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d
      (residual M Hprev).data)) := Measure.pi.sigmaFinite _
  haveI : ∀ root : Definition514SingleRoot M Hprev,
      SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d
        (normalizedSingle M Hprev root).data)) :=
    fun _ => Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (normalizedSingle M Hprev root).data)) :=
    Measure.pi.sigmaFinite _
  haveI : SFinite (volume : Measure (MoleculeRootConfiguration d
      (residual M Hprev).data)) := @instSFiniteOfSigmaFinite _ _ _ ‹_›
  haveI : SFinite (volume : Measure
      (Definition514SingleRoot M Hprev → PhasePoint d)) :=
    @instSFiniteOfSigmaFinite _ _ _ ‹_›
  haveI : SFinite (volume : Measure (MoleculeNonrootConfiguration d
      (residual M Hprev).data)) := @instSFiniteOfSigmaFinite _ _ _ ‹_›
  haveI : SFinite (volume : Measure
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (normalizedSingle M Hprev root).data)) :=
    @instSFiniteOfSigmaFinite _ _ _ ‹_›
  exact (measurePreserving_definition514RootPhaseConfigurationMeasurableEquiv
    M Hprev d).prod
      (measurePreserving_definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
        M Hprev d)

/-- At fixed paper-shaped component root data, integration over the original
nonroot carrier is exactly integration over residual and normalized exact-`T`
nonroot coordinates.  The original normalized chart is retained literally. -/
theorem definition514_paperRootPhase_fixedRoot_integrals (d : ℕ)
    (labels : NormalizedLineLabeling M.1.data.incidence)
    (componentRoots : MoleculeRootConfiguration d (residual M Hprev).data ×
      (Definition514SingleRoot M Hprev → PhasePoint d))
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (g : Configuration d M.1.data.incidence.lineCount → ℝ≥0∞) :
    let originalRoot :=
      definition514RootPhaseConfigurationMeasurableEquiv M Hprev d componentRoots
    let e := definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
      M Hprev d
    let μ := (volume : Measure (MoleculeNonrootConfiguration d
      (residual M Hprev).data)).prod
      (volume : Measure (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (normalizedSingle M Hprev root).data))
    (Integrable
      (fun z => f (assembleMoleculeConfiguration labels (originalRoot, e z))) μ ↔
      Integrable
        (fun z => f (assembleMoleculeConfiguration labels (originalRoot, z)))) ∧
    (∫ z, f (assembleMoleculeConfiguration labels (originalRoot, e z)) ∂μ) =
      (∫ z, f (assembleMoleculeConfiguration labels (originalRoot, z))) ∧
    (∫⁻ z, g (assembleMoleculeConfiguration labels (originalRoot, e z)) ∂μ) =
      (∫⁻ z, g (assembleMoleculeConfiguration labels (originalRoot, z))) :=
  definition514_normalizedComponent_fixedRoot_integrals
    M Hprev d labels
      (definition514RootPhaseConfigurationMeasurableEquiv M Hprev d componentRoots)
      f g

end

end Boltzmann.HardSphere
