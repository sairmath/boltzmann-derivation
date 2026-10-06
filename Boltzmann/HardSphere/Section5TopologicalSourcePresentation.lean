module

public import Boltzmann.HardSphere.Section5TopologicalPaperPresentation
public import Boltzmann.HardSphere.Section5ActualAEPenrosePresentation

/-!
# Complete body source weight on physical source presentations

The original source sign, all three created-target paper factors and the
complete original AL multiplier are retained. Their physical presentation
invariance follows from the actual contact transport and existing exact
forest/allowed-set maps. This is an initial-input AE identity; replacement
inside raw output fibers requires the separately proved null-image laws.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The full original signed source weight agrees almost everywhere under
the existing physical source-presentation isomorphism, for regular and
error sources alike. The original sign and entire AL product are included. -/
theorem ae_physicalSourceWeight_presentation_eq
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0)
    {first second : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N}
    (iso : Definition510Equation525PhysicalExtensionalSourcePresentationIso first second) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      physicalSourceWeight hd positive two tau first initial =
        physicalSourceWeight hd positive two tau second initial := by
  have forestCard : first.2.1.1.card = second.2.1.1.card := by
    have mapped := congrArg Finset.card iso.forest_map
    simpa only [Finset.card_map] using mapped
  filter_upwards [ae_physicalCreatedPaperWeight_presentation_eq
    (first := definition510Equation525PhysicalForget first)
    (second := definition510Equation525PhysicalForget second)
    hd positive parameters.Lambda parameters.Gamma tau iso.targetIso
    (definition510PhysicalCreatedPaperOAtomIndexing two (definition510Equation525PhysicalForget first))
    (definition510PhysicalCreatedPaperOAtomIndexing two (definition510Equation525PhysicalForget second))]
    with initial paper
  dsimp only [physicalSourceWeight]
  rw [forestCard, paper, allowedNoninteractionMultiplier_presentation_eq hd positive two tau iso initial]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
