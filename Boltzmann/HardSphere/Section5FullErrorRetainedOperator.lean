module

public import Boltzmann.HardSphere.Section5FullErrorRetainedCarrier
public import Boltzmann.HardSphere.Section5ActualRetainedComplementExpansion

/-!
# The own unsigned operator of every full error retained class

Each molecule uses its own actual geometric update, complete chronological
paper weight and literal complementary particle subset. These definitions
apply to the whole full error quotient without an actual-image condition.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))

/-- The exact original carrier boundary reconstructed from this molecule's
own complete O-deletion and physical labels. -/
abbrev fullErrorRetainedBoundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
  (fullErrorRetained_labelBounds retained) (fullErrorRetainedOneLayer retained).molecule.labels.injective

/-- The complement is the actual missing ambient particle set. -/
def fullErrorComplementParticles : Definition51ParticleSubset N :=
  Finset.univ \ definition510Equation517LabeledMoleculeParticleSubset N (fullErrorRetainedOneLayer retained).molecule

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Original full chronological unsigned transport of the error molecule itself. -/
def fullErrorRetainedUnsignedOperator
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  phaseFiberSumReal (canonicalGeometricUpdate (fullErrorRetainedOneLayer retained)
    (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained) hd positive tau tau.1)
    (fun initial => paperWeight (fullErrorRetainedOneLayer retained) (fullErrorRetainedBoundary retained)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (fullErrorRetainedIndex retained) * density initial) output

/-- The original unsigned retained operator followed by full complementary
truncated dynamics applied to the absolute density. -/
def fullErrorRetainedComplementMajorant
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  fullErrorRetainedUnsignedOperator retained hd positive tau
    (phaseFiberSumReal (actualSubsetExtendedFlow (fullErrorComplementParticles retained)
      hd positive parameters.Lambda parameters.Gamma tau.1) (fun initial => |density initial|)) output

/-- Every term of the broad original unsigned bound is nonnegative. -/
theorem fullErrorRetainedComplementMajorant_nonneg
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) :
    0 ≤ fullErrorRetainedComplementMajorant retained hd positive tau density output := by
  unfold fullErrorRetainedComplementMajorant fullErrorRetainedUnsignedOperator phaseFiberSumReal
  apply tsum_nonneg
  intro initial
  apply mul_nonneg (paperWeight_mem_Icc _ _ hd positive parameters.Lambda parameters.Gamma tau.1 _ _).1
  exact tsum_nonneg (fun _ => abs_nonneg _)

variable {s_le_N : s ≤ N} (two : 2 ≤ parameters.Lambda)
  (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
  (same : actualPairRetainedClass two pair = retained.1)

include same in
/-- The actual coordinate and the independently chosen full error
representative are completely physically isomorphic. -/
theorem fullErrorRetained_physicalIso_of_actualClass :
    Nonempty (PhysicalLabeledMoleculeIso
      (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule
      (fullErrorRetainedOneLayer retained).molecule) := by
  have classes := same.trans (fullErrorRetainedRepresentative_class retained).symm
  unfold actualPairRetainedClass at classes
  rw [← actualRealizedPairSplit_pairProjection two pair] at classes
  obtain ⟨iso⟩ := (definition510Equation517PhysicalRetainedClass_eq_iff _ _).mp classes
  exact ⟨(actualRealizedPairRetainedPhysicalIso two pair).trans iso⟩

include same in
/-- Read the literal actual discarded subset from the full error coordinate. -/
theorem actualDiscarded_particleSet_eq_fullErrorComplement :
    (discardedCanonicalCMolecule (actualRealizedPairSplit two pair)).particleSet =
      fullErrorComplementParticles retained := by
  obtain ⟨iso⟩ := fullErrorRetained_physicalIso_of_actualClass retained two pair same
  change definition510Equation517LabeledMoleculeParticleSubset N
    (discardedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule =
      Finset.univ \ definition510Equation517LabeledMoleculeParticleSubset N (fullErrorRetainedOneLayer retained).molecule
  ext label
  simp only [mem_definition510Equation517LabeledMoleculeParticleSubset_iff,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [discardedCanonical_labels, ← retainedCanonical_labelSet_eq_base, ← iso.labelSet_eq]
  simp only [Finset.mem_sdiff, label.2, true_and]

include same in
/-- On one output conull set for all densities, the original actual
unsigned retained operator is this full error molecule's own operator. -/
theorem ae_actualRetainedUnsignedOperator_eq_fullError :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        retainedCanonicalUnsignedOperator hd positive tau (actualRealizedPairSplit two pair) density output =
          fullErrorRetainedUnsignedOperator retained hd positive tau density output := by
  obtain ⟨iso⟩ := fullErrorRetained_physicalIso_of_actualClass retained two pair same
  exact ae_canonicalWeightedOperator_physical
    (retainedCanonicalDeletion (actualRealizedPairSplit two pair)) (fullErrorRetainedDeletion retained)
    (retainedCanonical_labelBounds (actualRealizedPairSplit two pair)) (fullErrorRetained_labelBounds retained)
    iso hd positive tau _ _
    (ae_canonicalPhysical_paperWeight_eq hd positive parameters.Lambda parameters.Gamma tau.1
      (retainedCanonicalDeletion (actualRealizedPairSplit two pair)) (fullErrorRetainedDeletion retained)
      (retainedCanonical_labelBounds (actualRealizedPairSplit two pair)) (fullErrorRetained_labelBounds retained)
      iso (retainedCanonicalIndex (actualRealizedPairSplit two pair)) (fullErrorRetainedIndex retained))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
