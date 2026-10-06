module

public import Boltzmann.HardSphere.Section5CoherentRegularTailRow
public import Boltzmann.HardSphere.Section5CoherentErrorTailRow
public import Boltzmann.HardSphere.Section5ActualNonrootSeries

/-!
# Original coherent full-term series gives the original correlation integral

The original full-sector rows have already been identified with one fixed
native operator. Apply its genuine nonroot series theorem in the original
paper root coordinates. The unchanged factorials, epsilon prefactor and
complete regular/error weights remain in the resulting identity.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

private theorem pull_roots {d s : ℕ} (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    {P : MoleculeRootConfiguration d M.data → Prop} (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume, P (remark513PaperConfigurationToMoleculeRoot M s roots
      ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  let index := (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)
  have pulled := (volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d)
    index.symm).quasiMeasurePreserving.ae good
  filter_upwards [pulled] with head law
  have read : MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm head =
      remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  exact read ▸ law

/-- The original factorial sum of every complete coherent regular term
converges and equals the original correlation integral, with its exact
epsilon factor and the complete original retained Penrose weight. -/
theorem ae_coherentFullRegularSeries_eq_correlation
    {d ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511F parameters ell s)
    (oldFits : definition537Definition511FParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset oldN cls oldFits))
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let q := definition537Definition511FParticleCount cls - s
    let base := regularAnchorFullSectorClass cls oldFits anchor full permutation q le_rfl
    let pair := fullRegularRetainedPair (s_le_N := Nat.le_add_right s q) two base
    let split := actualRealizedPairSplit two pair
    let M := retainedCanonicalOneLayer split
    let roots := (actualRealizedPairRetainedPhysicalIso two pair).rootLabelSet_eq.symm.trans
      split.realization.retainedWithExternalRoots_rootLabelsAreInitialSegment
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    let term := fun k (head : Configuration d s) => (inverseFactorial k).toReal *
      ∫ tail : Configuration d (q + k), fullRegularRetainedComplementTerm (s_le_N := Nat.le_add_right s (q + k))
        two hd positive tau (regularAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k))
        (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + (q + k))) (actualTailAppend head tail)
    ∀ᵐ head : Configuration d s ∂volume,
      Summable (fun k => term k head) ∧ epsilon ^ (s * (d - 1)) * (∑' k, term k head) =
        associatedIntegralEpsilonFactor d M.molecule.data epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
            phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin hd positive tau initial tau.1)
              (fun initial => retainedNativePenroseWeight hd positive tau split (fullRegularRetainedPair_regular two base) initial *
                actualSignedCorrelation epsilon previous M.molecule.data.incidence.lineCount initial)
              (assembleMoleculeConfiguration Identity.equivFin
                (remark513PaperConfigurationToMoleculeRoot M.molecule s roots
                  ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  let q := definition537Definition511FParticleCount cls - s
  let base := regularAnchorFullSectorClass cls oldFits anchor full permutation q le_rfl
  let pair := fullRegularRetainedPair (s_le_N := Nat.le_add_right s q) two base
  let split := actualRealizedPairSplit two pair
  have roots := (actualRealizedPairRetainedPhysicalIso two pair).rootLabelSet_eq.symm.trans
    split.realization.retainedWithExternalRoots_rootLabelsAreInitialSegment
  have native := pull_roots (retainedCanonicalOneLayer split).molecule roots
    (ae_actualRegularNonrootSeries two hd positive tau pair (fullRegularRetainedPair_regular two base) caps L capPositive f0 finite)
  have rows := ae_all_iff.mpr (fun k => ae_coherentFullRegularTail_eq_fixedNativeRow cls oldFits anchor full permutation
    two hd positive tau caps L capPositive f0 k)
  filter_upwards [rows, native] with head each law
  simpa only [each] using law

/-- The original factorial series of broad complete error terms converges
to the original absolute correlation under its complete chronological weight. -/
theorem ae_coherentFullErrorSeries_eq_correlation
    {d ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511FError parameters ell s)
    (oldFits : definition537Definition511FErrorParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset oldN cls oldFits))
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (previousCaps : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let q := definition537Definition511FErrorParticleCount cls - s
    let base := errorAnchorFullSectorClass cls oldFits anchor full permutation q le_rfl
    let M := fullErrorRetainedOneLayer base
    let roots := (fullErrorRetainedRepresentative_conditions base).1.1.1.2.2.1
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    let term := fun k (head : Configuration d s) => (inverseFactorial k).toReal *
      ∫ tail : Configuration d (q + k), fullErrorRetainedComplementMajorant
        (errorAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)) hd positive tau
        (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + (q + k))) (actualTailAppend head tail)
    ∀ᵐ head : Configuration d s ∂volume,
      Summable (fun k => term k head) ∧ epsilon ^ (s * (d - 1)) * (∑' k, term k head) =
        associatedIntegralEpsilonFactor d M.molecule.data epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
            phaseFiberSumReal (fun initial => geometricTrajectory (fullErrorRetainedDeletion base) Identity.equivFin hd positive tau initial tau.1)
              (fun initial => canonicalNativePaperWeight M (fullErrorRetainedDeletion base) (fullErrorRetained_labelBounds base)
                hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex base) initial *
                |actualSignedCorrelation epsilon previous M.molecule.data.incidence.lineCount initial|)
              (assembleMoleculeConfiguration Identity.equivFin
                (remark513PaperConfigurationToMoleculeRoot M.molecule s roots
                  ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  let q := definition537Definition511FErrorParticleCount cls - s
  let base := errorAnchorFullSectorClass cls oldFits anchor full permutation q le_rfl
  have native := pull_roots (fullErrorRetainedOneLayer base).molecule
    (fullErrorRetainedRepresentative_conditions base).1.1.1.2.2.1
    (ae_actualPaperNonrootSeries (fullErrorRetainedOneLayer base) (fullErrorRetainedDeletion base)
      (fullErrorRetained_labelBounds base) (fullErrorRetainedRepresentative_conditions base).1.1.1.2.2.2.2.1
      (fullErrorRetainedRepresentative_conditions base).1.1.1.2.2.1 hd positive capPositive tau
      (fullErrorRetainedIndex base) caps L previousCaps f0 finite)
  have rows := ae_all_iff.mpr (fun k => ae_coherentFullErrorTail_eq_fixedNativeRow cls oldFits anchor full permutation
    hd positive capPositive tau caps L previousCaps f0 k)
  filter_upwards [rows, native] with head each law
  simpa only [each] using law

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
