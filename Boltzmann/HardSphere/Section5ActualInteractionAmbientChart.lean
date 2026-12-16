module

public import Boltzmann.HardSphere.Section5ActualTimedInteractionChart

/-!
# Actual AE interaction transport across ambient particle numbers

The existing actual molecule-history comparison is pulled back through
the literal selected-coordinate projection. One original source-input
conull set works before all target ambient inputs, full edge carriers,
closed windows and original contact clocks.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
local instance timedAmbientComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem restriction_preserving {d N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasureTheory.QuasiMeasurePreserving (definition51RestrictConfiguration (d := d) lambda) volume volume := by
  haveI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d lambda)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) := Measure.pi.sigmaFinite _
  have split := (measurePreserving_definition51SplitConfigurationMeasurableEquiv d lambda).quasiMeasurePreserving
  simpa only [Function.comp_def, definition51SplitConfigurationMeasurableEquiv_apply,
    definition51SplitConfiguration, Equiv.coe_fn_mk] using MeasureTheory.QuasiMeasurePreserving.fst split

variable {d K N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  {source : Definition53DisjointMoleculePair K ell} {target : Definition53DisjointMoleculePair N ell}
  (firstIso : MoleculeDataIso source.first.data target.first.data)
  (secondIso : MoleculeDataIso source.second.data target.second.data)

/-- Genuine actual histories supply complete timed-interaction transport
before all matching target inputs; no flow or event comparison is an input. -/
theorem ae_pairDataIso_timedInteraction_allInputs :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput (target.first.particleLabel (firstIso.incidenceIso.lineEquiv line)) =
        firstInput (source.first.particleLabel line)) →
      (∀ line, secondInput (target.second.particleLabel (secondIso.incidenceIso.lineEquiv line)) =
        firstInput (source.second.particleLabel line)) →
      ∀ (tau : ℝ≥0) (firstEdge : source.first.data.incidence.Edge)
        (secondEdge : source.second.data.incidence.Edge) (time : ℝ≥0),
      (∃ context : EdgeContext hd positive Lambda Gamma tau source firstInput,
        EdgeInteraction context firstEdge secondEdge ∧ EdgePrecollisionAt context firstEdge secondEdge time) ↔
      (∃ context : EdgeContext hd positive Lambda Gamma tau target secondInput,
        EdgeInteraction context (firstIso.incidenceIso.edgeEquiv firstEdge) (secondIso.incidenceIso.edgeEquiv secondEdge) ∧
          EdgePrecollisionAt context (firstIso.incidenceIso.edgeEquiv firstEdge)
            (secondIso.incidenceIso.edgeEquiv secondEdge) time) := by
  have firstCompare := (restriction_preserving (d := d) source.first.particleSet).ae
    (ae_moleculeDataIso_trajectory_allInputs hd positive Lambda Gamma firstIso)
  have secondCompare := (restriction_preserving (d := d) source.second.particleSet).ae
    (ae_moleculeDataIso_trajectory_allInputs hd positive Lambda Gamma secondIso)
  filter_upwards [firstCompare, secondCompare] with firstInput firstGood secondGood
  intro secondInput firstPhases secondPhases tau firstEdge secondEdge time
  exact exists_interaction_contact_dataIso firstIso secondIso
    (firstGood firstInput secondInput rfl firstPhases)
    (secondGood firstInput secondInput rfl secondPhases) firstEdge secondEdge time

/-- The same actual source-input set also transports the full untimed
interaction, including the neutral off-BODY extension used by AL-prime. -/
theorem ae_pairDataIso_interaction_allInputs :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput (target.first.particleLabel (firstIso.incidenceIso.lineEquiv line)) =
        firstInput (source.first.particleLabel line)) →
      (∀ line, secondInput (target.second.particleLabel (secondIso.incidenceIso.lineEquiv line)) =
        firstInput (source.second.particleLabel line)) →
      ∀ (tau : ℝ≥0) (firstEdge : source.first.data.incidence.Edge) (secondEdge : source.second.data.incidence.Edge),
      (∃ context : EdgeContext hd positive Lambda Gamma tau source firstInput,
        EdgeInteraction context firstEdge secondEdge) ↔
      (∃ context : EdgeContext hd positive Lambda Gamma tau target secondInput,
        EdgeInteraction context (firstIso.incidenceIso.edgeEquiv firstEdge) (secondIso.incidenceIso.edgeEquiv secondEdge)) := by
  filter_upwards [ae_pairDataIso_timedInteraction_allInputs hd positive Lambda Gamma firstIso secondIso]
    with firstInput compare
  intro secondInput firstPhases secondPhases tau firstEdge secondEdge
  constructor
  · rintro ⟨context, interaction⟩
    obtain ⟨time, contact⟩ := interaction.naturalOverlap
    obtain ⟨mapped, mappedInteraction, _contact⟩ :=
      (compare secondInput firstPhases secondPhases tau firstEdge secondEdge time).mp ⟨context, interaction, contact⟩
    exact ⟨mapped, mappedInteraction⟩
  · rintro ⟨context, interaction⟩
    obtain ⟨time, contact⟩ := interaction.naturalOverlap
    obtain ⟨mapped, mappedInteraction, _contact⟩ :=
      (compare secondInput firstPhases secondPhases tau firstEdge secondEdge time).mpr ⟨context, interaction, contact⟩
    exact ⟨mapped, mappedInteraction⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
