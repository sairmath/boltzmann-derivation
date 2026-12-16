module

public import Boltzmann.HardSphere.Section5CoherentFullPlacementFamily
public import Boltzmann.HardSphere.Section5FullActualStandardTail
public import Boltzmann.HardSphere.Section5NativeRootIntegralPhysical
public import Boltzmann.HardSphere.Section5NativeActualMarginalPhysical

/-!
# Each original full regular sector uses one fixed native molecule

For a fixed original nonroot permutation, compare the actual selected native
molecule in each sector with its selection in the minimal containing sector.
Their full original root marginals are exactly the standard k-tail rows of
that one fixed native operator. This is the row consumed by the already
proved original nonroot correlation series.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

private theorem roots {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda)
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    (retainedCanonicalOneLayer (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained))).molecule.labels.rootLabelSet
      (retainedCanonicalOneLayer (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained))).molecule.data.layers = Finset.Icc 1 s :=
  (actualRealizedPairRetainedPhysicalIso two (fullRegularRetainedPair (s_le_N := fits) two retained)).rootLabelSet_eq.symm.trans
    (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained)).realization.retainedWithExternalRoots_rootLabelsAreInitialSegment

/-- Every complete original regular k-sector term is the standard k-tail
row of one fixed complete native operator at the original paper root point. -/
theorem ae_coherentFullRegularTail_eq_fixedNativeRow
    {d ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511F parameters ell s)
    (oldFits : definition537Definition511FParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset oldN cls oldFits))
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (k : ℕ) :
    let q := definition537Definition511FParticleCount cls - s
    let base := regularAnchorFullSectorClass cls oldFits anchor full permutation q le_rfl
    let baseSplit := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := Nat.le_add_right s q) two base)
    let M := retainedCanonicalOneLayer baseSplit
    let current := regularAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d (q + k), fullRegularRetainedComplementTerm (s_le_N := Nat.le_add_right s (q + k))
        two hd positive tau current (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + (q + k)))
        (actualTailAppend head tail)) =
      ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
        phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion baseSplit) Identity.equivFin hd positive tau initial tau.1)
          (fun initial => retainedNativePenroseWeight hd positive tau baseSplit
            (fullRegularRetainedPair_regular two base) initial *
            ∫ tail : Configuration d k, previous (M.molecule.data.incidence.lineCount + k) (appendConfiguration initial tail))
          (assembleMoleculeConfiguration Identity.equivFin
            (remark513PaperConfigurationToMoleculeRoot M.molecule s (roots (fits := Nat.le_add_right s q) two base)
              ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  let q := definition537Definition511FParticleCount cls - s
  let base := regularAnchorFullSectorClass cls oldFits anchor full permutation q le_rfl
  let current := regularAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)
  let baseSplit := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := Nat.le_add_right s q) two base)
  let currentSplit := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := Nat.le_add_right s (q + k)) two current)
  obtain ⟨baseIso⟩ := (regularAnchorFullSectorClass_native cls oldFits anchor full permutation q le_rfl two).1
  have currentData := regularAnchorFullSectorClass_native cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k) two
  obtain ⟨currentIso⟩ := currentData.1
  let iso := baseIso.trans currentIso.symm
  have count : (s + (q + k)) - (retainedCanonicalOneLayer currentSplit).molecule.data.incidence.lineCount = k := by
    rw [currentData.2]
    have rootBound := definition537_rootIndex_le_definition511FParticleCount cls
    dsimp only [q]
    omega
  have original := ae_fullActualRegularTerm_standardTail (fits := Nat.le_add_right s (q + k))
    two hd positive tau current caps L capPositive f0
  have operators := ae_retainedNativeActualMarginal_physical iso
    (fullRegularRetainedPair_regular two base) (fullRegularRetainedPair_regular two current)
    hd positive tau caps L f0 k
  have native := ae_actualPaperNonrootIntegral_physical iso
    (roots (fits := Nat.le_add_right s q) two base) (roots (fits := Nat.le_add_right s (q + k)) two current) _ _ operators
  filter_upwards [original, native] with head first second
  rw [count] at first
  exact first.trans second.symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
