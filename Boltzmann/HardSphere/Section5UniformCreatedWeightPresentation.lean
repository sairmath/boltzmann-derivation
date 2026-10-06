module

public import Boltzmann.HardSphere.Section5SupportedSourceForestWeight
public import Boltzmann.HardSphere.Section5TopologicalSourcePresentation
public import Boltzmann.HardSphere.Section5TopologicalCreatedWeight
public import Boltzmann.HardSphere.Section5PhysicalSourceClassFinite

/-!
# Uniform actual weight comparison on the original finite created carrier

The existing finite created carrier makes the established presentation law
simultaneous before every representative, including one constructed from
the current input. The original source reconstruction and full AL law are
reused unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem ae_createdWeight_presentation
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0)
    (first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      Nonempty (PhysicalLabeledMoleculeIso first.1 second.1) →
        physicalCreatedWeight hd positive two tau first initial =
          physicalCreatedWeight hd positive two tau second initial := by
  by_cases equivalent : Nonempty (PhysicalLabeledMoleculeIso first.1 second.1)
  · let firstSource := definition510Equation525PhysicalChosenSourceOfCreated first
    let secondSource := definition510Equation525PhysicalChosenSourceOfCreated second
    have targetIso : PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget firstSource).1
        (definition510Equation525PhysicalForget secondSource).1 := by
      simpa only [firstSource, secondSource, definition510Equation525PhysicalForget_chosenSourceOfCreated,
        PhysicalLabeledMoleculeEquivalent]
        using equivalent
    obtain ⟨sourceIso⟩ := definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_reconstruction
      definition510Equation525PhysicalExtensionalReconstructionCriterion_proved firstSource secondSource targetIso
    filter_upwards [ae_physicalSourceWeight_presentation_eq hd positive two tau sourceIso] with initial weights
    intro _
    simpa only [physicalSourceWeight_eq_createdWeight, firstSource, secondSource,
      definition510Equation525PhysicalForget_chosenSourceOfCreated] using weights
  · exact Filter.Eventually.of_forall fun _ same => (equivalent same).elim

/-- ONE input conull set precedes all original created representatives and
all physical identifications, even if the representatives depend on that input. -/
theorem ae_physicalCreatedWeight_all_presentations
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N,
        Nonempty (PhysicalLabeledMoleculeIso first.1 second.1) →
          physicalCreatedWeight hd positive two tau first initial =
            physicalCreatedWeight hd positive two tau second initial := by
  letI := definition510PhysicalCreatedRepresentative_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  exact ae_all_iff.mpr fun first => ae_all_iff.mpr fun second =>
    ae_createdWeight_presentation hd positive two tau first second

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
