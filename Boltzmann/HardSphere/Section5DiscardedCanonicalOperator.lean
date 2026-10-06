module

public import Boltzmann.HardSphere.Section5DiscardedActualOperator

/-!
# The discarded factor on its own canonical C molecule

The already proved complete physical isomorphism identifies both the
literal particle subset and the actual BODY. Thus the discarded operator
uses its own genuine C molecule, rather than a source-dependent flow.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ}

/-- The actual subset BODY operator is pointwise independent of physical
presentation, on every output and every signed density. -/
theorem actualSubsetBodyOperator_physicalIso
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) = first.particleLabel line)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) :
    actualSubsetBodyOperator first hd positive Lambda Gamma tau density output =
      actualSubsetBodyOperator second hd positive Lambda Gamma tau density output := by
  have sets := section5ParticleSet_eq_of_labelMap iso labels
  unfold actualSubsetBodyOperator
  rw [sets]
  apply tsum_congr
  intro initial
  dsimp only
  rw [propext (actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau.1 iso labels initial.1)]

variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Read the existing discarded physical isomorphism at every actual
Definition-5.3 particle label, including all isolated particle lines. -/
theorem discardedCanonicalBase_particleLabel
    (line : (discardedCanonicalCMolecule split).data.incidence.Line) :
    (restrictedCBaseMolecule (retainedBaseOriginal split) (discardedBaseRegion split)).particleLabel
        ((discardedCanonicalBasePhysicalIso split).dataIso.incidenceIso.lineEquiv line) =
      (discardedCanonicalCMolecule split).particleLabel line := by
  apply Subtype.ext
  exact (discardedCanonicalBasePhysicalIso split).label_map line

/-- The own discarded C molecule has precisely the complementary base's
literal physical particle subset. -/
theorem discardedCanonicalCMolecule_particleSet :
    (discardedCanonicalCMolecule split).particleSet =
      (restrictedCBaseMolecule (retainedBaseOriginal split) (discardedBaseRegion split)).particleSet :=
  (section5ParticleSet_eq_of_labelMap
    (first := discardedCanonicalCMolecule split)
    (second := restrictedCBaseMolecule (retainedBaseOriginal split) (discardedBaseRegion split))
    (discardedCanonicalBasePhysicalIso split).dataIso (discardedCanonicalBase_particleLabel split)).symm

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The full original discarded factor acts by its OWN C molecule's
actual subset BODY operator, in both forest regimes. -/
theorem ae_sourceDiscardedOperator_eq_ownC :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (sourceDiscardedGeometricFlow hd positive tau split.source tau.1)
            (fun initial => sourceDiscardedForestFactor hd positive tau split.source initial * density initial) output =
          actualSubsetBodyOperator (discardedCanonicalCMolecule split)
            hd positive parameters.Lambda parameters.Gamma tau density output := by
  filter_upwards [ae_sourceDiscardedOperator_eq_actualBody split hd positive tau
    (by have := split.two_le_Lambda; omega)] with output same
  intro density
  exact (same density).trans (actualSubsetBodyOperator_physicalIso hd positive parameters.Lambda parameters.Gamma tau
    (first := discardedCanonicalCMolecule split)
    (second := restrictedCBaseMolecule (retainedBaseOriginal split) (discardedBaseRegion split))
    (discardedCanonicalBasePhysicalIso split).dataIso (discardedCanonicalBase_particleLabel split) density output).symm

/-- The old realized-pair discarded factor is now its own actual C-body
operator, on ONE output set before every pair and every density. -/
theorem ae_actualRealizedPairDiscardedOperator_eq_ownC (two : 2 ≤ parameters.Lambda) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
        (density : Definition51FullConfiguration d N → ℝ),
        actualRealizedPairDiscardedOperator two hd positive tau pair density output =
          actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two pair))
            hd positive parameters.Lambda parameters.Gamma tau density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  exact ae_all_iff.mpr (fun pair => ae_sourceDiscardedOperator_eq_ownC
    (actualRealizedPairSplit two pair) hd positive tau)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
