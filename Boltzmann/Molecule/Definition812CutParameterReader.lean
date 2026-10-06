module

public import Boltzmann.Molecule.Definition812CutParameterCarrier

/-!
# Actual outer-dependent cut parameters and ordered ordinary integrals

Locked source: arXiv:2408.07818v3, Definition 8.3(1), Definition 8.12(2)
and Proposition 8.14, printed pages 68--73. This is the C-only ordinary cut,
not the general O-segment surgery in Definition 8.3(2)/8.12(3).

Actual edge identities prove that free-output fixed ends are inherited
parameters, and remainder fixed ends read only inherited parameters or
the OUTER free integrated phases. They never read INNER integration
coordinates. Both actual standalone states are reconstructed exactly.
Ordinary Tonelli/Fubini retains the same original Q through the inverse
coordinate chart. This is not singular contact-operator composition.
No fullness, physical acceptance, unrestricted Delta or full Proposition
8.14 closure is asserted. See docs/CUT_ORDERED_INTEGRATION_C542.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical MeasureTheory
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Free" => MoleculeData.incidence (data.toyCutOutput wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (data.toyCutOutput wellFormed selection false)

/-- The free output's fixed block depends only on inherited original fixed
parameters, never on either integrated block. -/
def toyCutFreeFixedParameters (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Definition73FixedPhaseConfiguration d Free :=
  fun edge => originalFixed (data.toyCutFreeFixedEdgeOriginal wellFormed selection edge)

/-- The fixed remainder's parameters depend on the OUTER free integrated
block and inherited fixed parameters, never on its own INNER integration
variables. The actual edge decoder constructs that dependence. -/
def toyCutRemainderFixedParameters (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (freePhase : Definition73StarPhaseConfiguration d Free) :
    Definition73FixedPhaseConfiguration d Fixed :=
  fun edge => match data.toyCutRemainderFixedEdgeSource wellFormed selection edge with
    | Sum.inl inherited => originalFixed inherited
    | Sum.inr free => freePhase free

/-- The parameter assignment is jointly measurable in the original fixed
block and actual free integrated phases. -/
theorem measurable_toyCutRemainderFixedParameters (d : ℕ) :
    Measurable (fun parameters : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73StarPhaseConfiguration d Free =>
      data.toyCutRemainderFixedParameters wellFormed selection d parameters.1 parameters.2) := by
  apply measurable_pi_lambda
  intro edge
  unfold toyCutRemainderFixedParameters
  cases data.toyCutRemainderFixedEdgeSource wellFormed selection edge with
  | inl inherited => exact (measurable_pi_apply inherited).comp measurable_fst
  | inr free => exact (measurable_pi_apply free).comp measurable_snd

/-- The constructed free fixed block is exactly the actual output reader
on each fixed edge, with arbitrary inherited parameters. -/
theorem toyCutFreeFixedParameters_eq_reader (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : Definition73FixedEdge Free) :
    data.toyCutFreeFixedParameters wellFormed selection d originalFixed edge =
      (data.toyCutOutputReader wellFormed selection true d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)).1 edge.val := by
  exact (definition73GlueFixedPhase_apply_fixed d data.incidence originalFixed input.1
    (data.toyCutFreeFixedEdgeOriginal wellFormed selection edge)).symm

/-- The constructed remainder fixed block reads the SAME original phase
at each inherited or newly fixed edge. No inner-variable dependence is
assumed away. -/
theorem toyCutRemainderFixedParameters_eq_reader (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : Definition73FixedEdge Fixed) :
    data.toyCutRemainderFixedParameters wellFormed selection d originalFixed
        (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.1 edge =
      (data.toyCutOutputReader wellFormed selection false d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)).1 edge.val := by
  have same := data.toyCutRemainderFixedEdgeSource_original wellFormed selection edge
  cases source : data.toyCutRemainderFixedEdgeSource wellFormed selection edge with
  | inl inherited =>
    rw [source] at same
    change inherited.val = _ at same
    simp only [toyCutRemainderFixedParameters, source]
    change originalFixed inherited =
      definition73GlueFixedPhase d data.incidence originalFixed input.1
        (data.toyCutOutputEdgeOriginal wellFormed selection false edge.val)
    rw [← same, definition73GlueFixedPhase_apply_fixed]
  | inr free =>
    rw [source] at same
    change (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inl free)).val = _ at same
    simp only [toyCutRemainderFixedParameters, source]
    change (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.1 free =
      definition73GlueFixedPhase d data.incidence originalFixed input.1
        (data.toyCutOutputEdgeOriginal wellFormed selection false edge.val)
    rw [← same, definition73GlueFixedPhase_apply_star]
    exact data.toyCutOutputRealAssociatedMeasurableEquiv_free_phase wellFormed selection d input free

/-- Exact triangular reconstruction of the actual free output from only
its own integrated variables and inherited original fixed parameters. -/
theorem toyCutOutputReader_free_eq_glue (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    data.toyCutOutputReader wellFormed selection true d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) =
      (definition73GlueFixedPhase d Free
          (data.toyCutFreeFixedParameters wellFormed selection d originalFixed)
          (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.1,
        (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.2) := by
  apply Prod.ext
  · funext edge
    change _ = definition73GlueFixedPhase d Free
      (data.toyCutFreeFixedParameters wellFormed selection d originalFixed)
      (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.1 edge
    by_cases star : edge ∈ (Free).starEdges
    · let integrated : Definition73StarEdge Free := ⟨edge, star⟩
      rw [definition73GlueFixedPhase_apply_star d Free _ _ integrated,
        data.toyCutOutputRealAssociatedMeasurableEquiv_free_phase wellFormed selection]
      exact definition73GlueFixedPhase_apply_star d data.incidence originalFixed input.1
        (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inl integrated))
    · let parameter : Definition73FixedEdge Free :=
        ⟨edge, ((Free).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
      rw [definition73GlueFixedPhase_apply_fixed d Free _ _ parameter]
      exact (data.toyCutFreeFixedParameters_eq_reader wellFormed selection d originalFixed input parameter).symm
  · funext atom
    exact (data.toyCutOutputRealAssociatedMeasurableEquiv_free_time wellFormed selection d input atom).symm

/-- Exact reconstruction of the actual inner remainder. Its fixed block
depends on the outer free phases, while its star phases and clocks are
precisely its own actual integrated block. -/
theorem toyCutOutputReader_fixed_eq_glue (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    data.toyCutOutputReader wellFormed selection false d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) =
      (definition73GlueFixedPhase d Fixed
          (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed
            (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.1)
          (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).2.1,
        (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).2.2) := by
  apply Prod.ext
  · funext edge
    change _ = definition73GlueFixedPhase d Fixed
      (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed
        (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.1)
      (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).2.1 edge
    by_cases star : edge ∈ (Fixed).starEdges
    · let integrated : Definition73StarEdge Fixed := ⟨edge, star⟩
      rw [definition73GlueFixedPhase_apply_star d Fixed _ _ integrated,
        data.toyCutOutputRealAssociatedMeasurableEquiv_fixed_phase wellFormed selection]
      exact definition73GlueFixedPhase_apply_star d data.incidence originalFixed input.1
        (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inr integrated))
    · let parameter : Definition73FixedEdge Fixed :=
        ⟨edge, ((Fixed).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
      rw [definition73GlueFixedPhase_apply_fixed d Fixed _ _ parameter]
      exact (data.toyCutRemainderFixedParameters_eq_reader wellFormed selection d originalFixed input parameter).symm
  · funext atom
    exact (data.toyCutOutputRealAssociatedMeasurableEquiv_fixed_time wellFormed selection d input atom).symm

end
end Boltzmann.Molecule.MoleculeData
