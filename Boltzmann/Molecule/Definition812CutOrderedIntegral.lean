module

public import Boltzmann.Molecule.Definition812CutParameterReader
public import Mathlib.MeasureTheory.Measure.Prod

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
open scoped ENNReal
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Free" => MoleculeData.incidence (data.toyCutOutput wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (data.toyCutOutput wellFormed selection false)

set_option maxHeartbeats 800000 in
/-- Actual ordered ordinary integration with dependent fixed parameters.
The outer free block feeds the inner remainder; the SAME source Q is read
through the exact inverse chart. Infinite nonnegative integrals are allowed.
This is an ordinary factor/variable theorem, NOT singular-Delta composition. -/
theorem lintegral_toyCutOutput_ordered (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞)
    (freeFactor : Definition73AllEdgeRealAssociatedVariables d Free → ℝ≥0∞)
    (fixedFactor : Definition73AllEdgeRealAssociatedVariables d Fixed → ℝ≥0∞)
    (hQ : Measurable Q) (hfree : Measurable freeFactor) (hfixed : Measurable fixedFactor) :
    (∫⁻ input,
      Q input * freeFactor (data.toyCutOutputReader wellFormed selection true d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)) *
        fixedFactor (data.toyCutOutputReader wellFormed selection false d
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2))
      ∂definition73RealAssociatedLebesgueVolume d data.incidence) =
      ∫⁻ outer,
        freeFactor (definition73GlueFixedPhase d Free
          (data.toyCutFreeFixedParameters wellFormed selection d originalFixed) outer.1, outer.2) *
        ∫⁻ inner,
          Q ((data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d).symm (outer, inner)) *
          fixedFactor (definition73GlueFixedPhase d Fixed
            (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed outer.1)
            inner.1, inner.2)
          ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := by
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
  have hleft : Measurable left :=
    ((measurable_definition73GlueFixedPhase d Free _).comp measurable_fst).prodMk measurable_snd
  have parameters : Measurable (fun pair : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed =>
    data.toyCutRemainderFixedParameters wellFormed selection d originalFixed pair.1.1) :=
    (data.measurable_toyCutRemainderFixedParameters wellFormed selection d).comp
      (measurable_const.prodMk measurable_fst.fst)
  have hright : Measurable right :=
    ((definition73StarFixedPhaseMeasurableEquiv d Fixed).measurable.comp
      (measurable_snd.fst.prodMk parameters)).prodMk measurable_snd.snd
  have hdensity : Measurable density :=
    (hfree.comp (hleft.comp measurable_fst)).mul
      ((hQ.comp chart.symm.measurable).mul (hfixed.comp hright))
  calc
    _ = ∫⁻ input, density (chart input) ∂definition73RealAssociatedLebesgueVolume d data.incidence := by
      apply lintegral_congr
      intro input
      simp only [density, chart.symm_apply_apply, left, right]
      rw [data.toyCutOutputReader_free_eq_glue wellFormed selection,
        data.toyCutOutputReader_fixed_eq_glue wellFormed selection]
      ac_rfl
    _ = ∫⁻ pair, density pair ∂(definition73RealAssociatedLebesgueVolume d Free).prod
        (definition73RealAssociatedLebesgueVolume d Fixed) :=
      (data.measurePreserving_toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d).lintegral_comp
        hdensity
    _ = ∫⁻ outer, ∫⁻ inner, density (outer, inner)
        ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := lintegral_prod density hdensity.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro outer
      exact lintegral_const_mul (freeFactor (left outer))
        (((hQ.comp chart.symm.measurable).mul (hfixed.comp hright)).comp measurable_prodMk_left)

end
end Boltzmann.Molecule.MoleculeData
