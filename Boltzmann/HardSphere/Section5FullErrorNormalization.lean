module

public import Boltzmann.HardSphere.Section5CanonicalOperatorRelabel
public import Boltzmann.HardSphere.Section5FullErrorRetainedOperator
public import Boltzmann.HardSphere.Definition537NormalizedRetainedFiberProjection

/-!
# Nonroot normalization of the complete full error quotient

Use the original quotient action, its already proved error preservation,
and the same full ends. The actual own unsigned operator is independent of
representative and complete deletion choices. Its normalization law has the
original physical input and output pullbacks and one output AE domain.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
  (sigma : Equiv.Perm ℕ) (admissible : Definition537AmbientNormalizationPermutation N s sigma)

/-- The existing physical normalization action restricted to full error classes. -/
def fullErrorRetainedNormalize : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters) := by
  refine ⟨retained.1.normalize sigma admissible,
    definition510Equation517PhysicalRetainedClassIsError_normalize retained.1 sigma admissible retained.2.1, ?_⟩
  rw [← fullErrorRetainedRepresentative_class retained,
    Definition510Equation517PhysicalRetainedClass.normalize_mk]
  exact (fullErrorRetainedRepresentative_conditions retained).2

/-- The chosen normalized representative is completely physically isomorphic
to the original representative with exactly the given ambient label action. -/
theorem fullErrorRetainedNormalize_physicalIso :
    Nonempty (PhysicalLabeledMoleculeIso
      (canonicalRelabeledOneLayer (fullErrorRetainedOneLayer retained) sigma).molecule
      (fullErrorRetainedOneLayer (fullErrorRetainedNormalize retained sigma admissible)).molecule) := by
  let normalized := (fullErrorRetainedRepresentative retained).normalize sigma admissible
  have classes : definition510Equation517PhysicalRetainedClass normalized =
      definition510Equation517PhysicalRetainedClass
        (fullErrorRetainedRepresentative (fullErrorRetainedNormalize retained sigma admissible)) := by
    rw [fullErrorRetainedRepresentative_class]
    change definition510Equation517PhysicalRetainedClass
      ((fullErrorRetainedRepresentative retained).normalize sigma admissible) = retained.1.normalize sigma admissible
    rw [← Definition510Equation517PhysicalRetainedClass.normalize_mk, fullErrorRetainedRepresentative_class]
  exact (definition510Equation517PhysicalRetainedClass_eq_iff _ _).mp classes

/-- The full error molecule's own unsigned operator descends through the
original normalized quotient, with all complete raw fibers retained. -/
theorem ae_fullErrorRetainedUnsignedOperator_normalize
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        fullErrorRetainedUnsignedOperator retained hd positive tau density
            (fun label => output (admissible.toParticleLabelPerm label)) =
          fullErrorRetainedUnsignedOperator (fullErrorRetainedNormalize retained sigma admissible) hd positive tau
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  let target := fullErrorRetainedNormalize retained sigma admissible
  let M := fullErrorRetainedOneLayer retained
  let renamed := canonicalRelabeledOneLayer M sigma
  let renamedBounds := canonicalRelabeled_labelBounds M sigma admissible (fullErrorRetained_labelBounds retained)
  obtain ⟨iso⟩ := fullErrorRetainedNormalize_physicalIso retained sigma admissible
  have weights := ae_canonicalPhysical_paperWeight_eq hd positive parameters.Lambda parameters.Gamma tau.1
    (first := renamed) (second := fullErrorRetainedOneLayer target)
    (fullErrorRetainedDeletion retained) (fullErrorRetainedDeletion target) renamedBounds
    (fullErrorRetained_labelBounds target) iso
    (canonicalRelabeledIndex M sigma (fullErrorRetainedIndex retained)) (fullErrorRetainedIndex target)
  have presentations := ae_canonicalWeightedOperator_physical
    (first := renamed) (second := fullErrorRetainedOneLayer target)
    (fullErrorRetainedDeletion retained) (fullErrorRetainedDeletion target) renamedBounds
    (fullErrorRetained_labelBounds target) iso hd positive tau _ _ weights
  filter_upwards [ae_canonicalPaperOperator_relabel M sigma admissible
    (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained) hd positive tau
    parameters.Lambda parameters.Gamma (fullErrorRetainedIndex retained), presentations]
    with output rename compare
  intro density
  exact (rename density).trans (compare _)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
