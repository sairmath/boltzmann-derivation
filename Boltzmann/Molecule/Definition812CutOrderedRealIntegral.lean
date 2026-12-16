module

public import Boltzmann.Molecule.Definition812CutParameterReader
public import Mathlib.MeasureTheory.Integral.Prod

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

set_option maxHeartbeats 800000 in
/-- Signed ordered ordinary integration derives the actual paired L1
condition from ORIGINAL integrated-variable L1 before applying Fubini.
It retains the same Q and the constructed outer-dependent fixed phases.
No separate output-factor integrability or singular-operator identity is
assumed. -/
theorem integrable_and_integral_toyCutOutput_ordered (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (freeFactor : Definition73AllEdgeRealAssociatedVariables d Free → ℝ)
    (fixedFactor : Definition73AllEdgeRealAssociatedVariables d Fixed → ℝ)
    (sourceL1 : Integrable (fun input =>
      Q input * freeFactor (data.toyCutOutputReader wellFormed selection true d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)) *
        fixedFactor (data.toyCutOutputReader wellFormed selection false d
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)))
      (definition73RealAssociatedLebesgueVolume d data.incidence)) :
    let chart := data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d
    let left := fun outer : Definition73RealAssociatedVariables d Free =>
      (definition73GlueFixedPhase d Free
        (data.toyCutFreeFixedParameters wellFormed selection d originalFixed) outer.1, outer.2)
    let right := fun pair : Definition73RealAssociatedVariables d Free ×
        Definition73RealAssociatedVariables d Fixed =>
      (definition73GlueFixedPhase d Fixed
        (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed pair.1.1)
        pair.2.1, pair.2.2)
    Integrable (fun pair =>
        freeFactor (left pair.1) * (Q (chart.symm pair) * fixedFactor (right pair)))
      ((definition73RealAssociatedLebesgueVolume d Free).prod
        (definition73RealAssociatedLebesgueVolume d Fixed)) ∧
    (∫ input,
      Q input * freeFactor (data.toyCutOutputReader wellFormed selection true d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)) *
        fixedFactor (data.toyCutOutputReader wellFormed selection false d
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2))
      ∂definition73RealAssociatedLebesgueVolume d data.incidence) =
      ∫ outer, freeFactor (left outer) *
        ∫ inner, Q (chart.symm (outer, inner)) * fixedFactor (right (outer, inner))
          ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := by
  dsimp only
  let chart := data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d
  let left := fun outer : Definition73RealAssociatedVariables d Free =>
    (definition73GlueFixedPhase d Free
      (data.toyCutFreeFixedParameters wellFormed selection d originalFixed) outer.1, outer.2)
  let right := fun pair : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed =>
    (definition73GlueFixedPhase d Fixed
      (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed pair.1.1)
      pair.2.1, pair.2.2)
  let density := fun pair : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed =>
    freeFactor (left pair.1) * (Q (chart.symm pair) * fixedFactor (right pair))
  have same (input : Definition73RealAssociatedVariables d data.incidence) :
      density (chart input) =
        Q input * freeFactor (data.toyCutOutputReader wellFormed selection true d
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)) *
        fixedFactor (data.toyCutOutputReader wellFormed selection false d
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)) := by
    simp only [density, chart.symm_apply_apply, left, right]
    rw [data.toyCutOutputReader_free_eq_glue wellFormed selection,
      data.toyCutOutputReader_fixed_eq_glue wellFormed selection]
    ac_rfl
  have pullL1 : Integrable (density ∘ chart) (definition73RealAssociatedLebesgueVolume d data.incidence) := by
    simpa only [Function.comp_def, same] using sourceL1
  have pairedL1 := (data.measurePreserving_toyCutOutputRealAssociatedMeasurableEquiv
    wellFormed selection d).integrable_comp_emb chart.measurableEmbedding |>.mp pullL1
  refine ⟨pairedL1, ?_⟩
  calc
    _ = ∫ input, density (chart input) ∂definition73RealAssociatedLebesgueVolume d data.incidence :=
      integral_congr_ae (Filter.Eventually.of_forall fun input => (same input).symm)
    _ = ∫ pair, density pair ∂(definition73RealAssociatedLebesgueVolume d Free).prod
        (definition73RealAssociatedLebesgueVolume d Fixed) :=
      (data.measurePreserving_toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d).integral_comp
        chart.measurableEmbedding density
    _ = ∫ outer, ∫ inner, density (outer, inner)
        ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := integral_prod density pairedL1
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun outer =>
        integral_const_mul (freeFactor (left outer))
          (fun inner => Q (chart.symm (outer, inner)) * fixedFactor (right (outer, inner)))

end
end Boltzmann.Molecule.MoleculeData
