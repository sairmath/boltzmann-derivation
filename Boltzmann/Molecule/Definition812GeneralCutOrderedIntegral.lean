module

public import Boltzmann.Molecule.Definition812GeneralCutOrderedCoordinates
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Same-Q ordered lower integrals for the actual whole general cut

The source is actual generalCutData and the target pair is its actual free
and fixed standalone outputs. The exact volume chart and exact pointwise
state/factor bridges precede Tonelli. The SAME global measurable Q is read
through that chart's inverse, never replaced by a product of two weights.
In particular a whole strict-domain indicator can remain inside Q; its
factorization is neither assumed nor asserted.

The explicit whole-cut fixed parameter block may depend measurably on the
OUTER free input, including its real times. Both outputs restrict this same
block through actual fixed-edge identities; the inner input does not become
a free parameter. This is generality of a supplied parameter function, not
a construction of the paper's prescribed anchors or a proof that a physical
assignment has this dependence. Constant fixed blocks are included.

The profile theorem retains arbitrary atom-indexed measurable ENNReal
profiles, all printed fluxes, signed clocks, real epsilon, infinite lower
integrals and empty carriers. It is an ordinary regularized factor theorem,
NOT pre-cut singular Proposition 8.14 or a contact-measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutOrderedIntegral

open Classical MeasureTheory GeneralCutData GeneralCutComponents GeneralCutOutputFactors
open GeneralCutOrderedCoordinates
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- Keep every whole-cut fixed parameter explicit, permitting dependence
on precisely the actual outer integrated block. -/
def generalCutWholeParameterizedState (d : ℕ)
    (parameters : Definition73RealAssociatedVariables d Free → Definition73FixedPhaseConfiguration d Whole)
    (input : Definition73RealAssociatedVariables d Whole) :
    Definition73AllEdgeRealAssociatedVariables d Whole :=
  (definition73GlueFixedPhase d Whole
    (parameters (generalCutWholeOutputMeasurableEquiv data wellFormed selection d input).1)
    input.1, input.2)

private theorem wholeParameterizedState_free (d : ℕ)
    (parameters : Definition73RealAssociatedVariables d Free → Definition73FixedPhaseConfiguration d Whole)
    (input : Definition73RealAssociatedVariables d Whole) :
    generalCutOutputState data wellFormed selection true
      (generalCutWholeParameterizedState data wellFormed selection d parameters input) =
    generalCutOutputParameterizedState data wellFormed selection d true
      (parameters (generalCutWholeOutputMeasurableEquiv data wellFormed selection d input).1)
      (generalCutWholeOutputMeasurableEquiv data wellFormed selection d input).1 :=
  generalCutOutputState_eq_parameterized data wellFormed selection d true _ input

private theorem wholeParameterizedState_fixed (d : ℕ)
    (parameters : Definition73RealAssociatedVariables d Free → Definition73FixedPhaseConfiguration d Whole)
    (input : Definition73RealAssociatedVariables d Whole) :
    generalCutOutputState data wellFormed selection false
      (generalCutWholeParameterizedState data wellFormed selection d parameters input) =
    generalCutOutputParameterizedState data wellFormed selection d false
      (parameters (generalCutWholeOutputMeasurableEquiv data wellFormed selection d input).1)
      (generalCutWholeOutputMeasurableEquiv data wellFormed selection d input).2 :=
  generalCutOutputState_eq_parameterized data wellFormed selection d false _ input

private theorem ordered_chart_lintegral {X A B : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (source : Measure X) (outerMeasure : Measure A) (innerMeasure : Measure B)
    [SFinite outerMeasure] [SFinite innerMeasure]
    (chart : X ≃ᵐ A × B) (preserving : MeasurePreserving chart source (outerMeasure.prod innerMeasure))
    (Q : X → ℝ≥0∞) (left : A → ℝ≥0∞) (right : A × B → ℝ≥0∞)
    (hQ : Measurable Q) (hleft : Measurable left) (hright : Measurable right) :
    (∫⁻ input, Q input * left (chart input).1 * right (chart input) ∂source) =
      ∫⁻ outer, left outer * ∫⁻ inner, Q (chart.symm (outer, inner)) * right (outer, inner)
        ∂innerMeasure ∂outerMeasure := by
  let density := fun pair : A × B => left pair.1 * (Q (chart.symm pair) * right pair)
  have hdensity : Measurable density :=
    (hleft.comp measurable_fst).mul ((hQ.comp chart.symm.measurable).mul hright)
  calc
    _ = ∫⁻ input, density (chart input) ∂source := by
      apply lintegral_congr
      intro input
      simp only [density, chart.symm_apply_apply]
      ac_rfl
    _ = ∫⁻ pair, density pair ∂outerMeasure.prod innerMeasure := preserving.lintegral_comp hdensity
    _ = ∫⁻ outer, ∫⁻ inner, density (outer, inner) ∂innerMeasure ∂outerMeasure :=
      lintegral_prod density hdensity.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro outer
      exact lintegral_const_mul (left outer)
        (((hQ.comp chart.symm.measurable).mul hright).comp measurable_prodMk_left)

/-- Actual standalone factorization followed by free-outer/fixed-inner
Tonelli. No product-Q, split strict-domain or output-integrability premise
is introduced. Both fixed blocks restrict the same outer-dependent block. -/
theorem lintegral_generalCutWholeOutput_ordered (d : ℕ)
    (parameters : Definition73RealAssociatedVariables d Free → Definition73FixedPhaseConfiguration d Whole)
    (measurableParameters : Measurable parameters)
    (Q : Definition73RealAssociatedVariables d Whole → ℝ≥0∞) (hQ : Measurable Q)
    (freeFactor : Definition73AllEdgeRealAssociatedVariables d Free → ℝ≥0∞)
    (fixedFactor : Definition73AllEdgeRealAssociatedVariables d Fixed → ℝ≥0∞)
    (hfree : Measurable freeFactor) (hfixed : Measurable fixedFactor) :
    (∫⁻ input, Q input *
      freeFactor (generalCutOutputState data wellFormed selection true
        (generalCutWholeParameterizedState data wellFormed selection d parameters input)) *
      fixedFactor (generalCutOutputState data wellFormed selection false
        (generalCutWholeParameterizedState data wellFormed selection d parameters input))
      ∂definition73RealAssociatedLebesgueVolume d Whole) =
    ∫⁻ outer, freeFactor (generalCutOutputParameterizedState data wellFormed selection d true
        (parameters outer) outer) *
      ∫⁻ inner, Q ((generalCutWholeOutputMeasurableEquiv data wellFormed selection d).symm
          (outer, inner)) *
        fixedFactor (generalCutOutputParameterizedState data wellFormed selection d false
          (parameters outer) inner)
        ∂definition73RealAssociatedLebesgueVolume d Fixed
      ∂definition73RealAssociatedLebesgueVolume d Free := by
  let chart : Definition73RealAssociatedVariables d Whole ≃ᵐ
      (Definition73RealAssociatedVariables d Free × Definition73RealAssociatedVariables d Fixed) :=
    generalCutWholeOutputMeasurableEquiv data wellFormed selection d
  let left : Definition73RealAssociatedVariables d Free → Definition73AllEdgeRealAssociatedVariables d Free :=
    fun outer =>
    generalCutOutputParameterizedState data wellFormed selection d true (parameters outer) outer
  let right : (Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed) → Definition73AllEdgeRealAssociatedVariables d Fixed :=
    fun pair =>
    generalCutOutputParameterizedState data wellFormed selection d false (parameters pair.1) pair.2
  have hleft : Measurable left :=
    (measurable_generalCutOutputParameterizedState data wellFormed selection d true).comp
      (f := fun outer : Definition73RealAssociatedVariables d Free => (parameters outer, outer))
      (measurableParameters.prodMk measurable_id)
  have hright : Measurable right :=
    (measurable_generalCutOutputParameterizedState data wellFormed selection d false).comp
      (f := fun pair : Definition73RealAssociatedVariables d Free ×
        Definition73RealAssociatedVariables d Fixed => (parameters pair.1, pair.2))
      ((measurableParameters.comp measurable_fst).prodMk measurable_snd)
  calc
    _ = ∫⁻ input, Q input * freeFactor (left (chart input).1) * fixedFactor (right (chart input))
        ∂definition73RealAssociatedLebesgueVolume d Whole := by
      apply lintegral_congr
      intro input
      rw [wholeParameterizedState_free, wholeParameterizedState_fixed]
    _ = _ := ordered_chart_lintegral
      (definition73RealAssociatedLebesgueVolume d Whole)
      (definition73RealAssociatedLebesgueVolume d Free)
      (definition73RealAssociatedLebesgueVolume d Fixed) chart
      (measurePreserving_generalCutWholeOutputMeasurableEquiv data wellFormed selection d)
      Q (fun outer => freeFactor (left outer)) (fun pair => fixedFactor (right pair))
      hQ (hfree.comp hleft) (hfixed.comp hright)

/-- The literal printed residual-profile/flux product obeys the ordered
formula on actual whole-cut coordinates. Every original atom and flux
occurs once, with the same global Q and the same explicit fixed parameters. -/
theorem lintegral_generalCutWholeOutput_profileFlux_ordered (d : ℕ)
    (parameters : Definition73RealAssociatedVariables d Free → Definition73FixedPhaseConfiguration d Whole)
    (measurableParameters : Measurable parameters)
    (original : (Whole).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (Q : Definition73RealAssociatedVariables d Whole → ℝ≥0∞) (hQ : Measurable Q) :
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
    let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let chart := generalCutWholeOutputMeasurableEquiv data wellFormed selection d
    (∫⁻ input, Q input * definition73AllEdgeProfileFluxProduct original epsilon profiles
      (generalCutWholeParameterizedState data wellFormed selection d parameters input)
      ∂definition73RealAssociatedLebesgueVolume d Whole) =
      ∫⁻ outer, definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
          (generalCutOutputParameterizedState data wellFormed selection d true (parameters outer) outer) *
        ∫⁻ inner, Q (chart.symm (outer, inner)) *
          definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
            (generalCutOutputParameterizedState data wellFormed selection d false (parameters outer) inner)
          ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := by
  dsimp only
  let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
  let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
  let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
  let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
  have ordered := lintegral_generalCutWholeOutput_ordered data wellFormed selection d parameters
    measurableParameters Q hQ
    (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles)
    (definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles)
    (measurable_definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
      (fun atom => measurableProfiles _))
    (measurable_definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
      (fun atom => measurableProfiles _))
  apply Eq.trans _ ordered
  apply lintegral_congr
  intro input
  rw [← generalCutOutputs_profileFluxProduct_mul data wellFormed selection original epsilon profiles]
  exact (mul_assoc _ _ _).symm

end
end Boltzmann.Molecule.MoleculeData.GeneralCutOrderedIntegral
