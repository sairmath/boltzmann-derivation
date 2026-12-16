module

public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates
public import Boltzmann.Molecule.Definition73AtomOutputHistoryCoordinates
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The original literal real-time input in exact history coordinates

Locked source: arXiv:2408.07818v3, equations (7.5), (7.6) and (7.8),
printed pages 64--65. The input remains the existing real-time zero
extension of the original literal equation-(7.8) input. Its spatial shift
has the printed minus sign and each one-particle density retains its own
absolute value. The initial-link factor is the supplied exact equation-(3.9)
factor, including its boundary convention, not a Boolean indicator.

At every real associated input, the orthant zero extension is exactly the
literal bottom weight with the complete real strict-domain indicator.
The existing positive-lowest-layer premise is essential here: it ensures
that the real domain lies inside the nonnegative orthant. Outside the
orthant both sides vanish pointwise; no measure-null exception is used.

After the exact full-real and history inverse charts, the entire weight
depends only on the supplied actual bottom tuple. The time domain reads
the original time at every atom from the history. All bottom ends, including
empty ends, normalized labels, real diameters and natural dimensions remain.
No positivity of epsilon, physical realization, plus-sign compatibility,
new input function, integral identity, prefactor or endpoint replacement
is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped NNReal

noncomputable section

variable {d : ℕ} {data : MoleculeData}
  {wellFormed : data.WellFormed} {epsilon : ℝ}

/-- The exact bottom-only factor from literal equation (7.8), excluding
only its time-domain indicator. The normalized configuration and all actual
bottom factors use the original bottom tuple and printed minus shift. -/
def definition73LiteralEquation78BottomWeight
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) : ℝ :=
  initialLinks.value
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        wellFormed.lineEndWellFormed labels d bottom) *
    ∏ endEdge : data.incidence.BottomEnd,
      |fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
        ((bottom endEdge).1 -
          (definition73BottomEndStartTime lowestLayerPositive tau endEdge : ℝ) •
            (bottom endEdge).2,
          (bottom endEdge).2)|

/-- The original literal input's real-time zero extension has precisely the
whole real strict-domain indicator and its actual bottom-phase weight. -/
theorem definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowestLayerPositive
          labels tau fA initialLinks) input =
      if input.2 ∈ definition73RealAssociatedTimeDomain data.layers tau then
        definition73LiteralEquation78BottomWeight lowestLayerPositive labels tau fA initialLinks
          (definition73BottomEndPhaseRestriction
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1)
      else 0 := by
  by_cases horthant : input.2 ∈ definition73NonnegativeTimeOrthant data.incidence
  · have hinput : input ∈ definition73LiftedNonnegativeTimeOrthant d data.incidence :=
      mem_definition73LiftedNonnegativeTimeOrthant_iff.mpr horthant
    have htime : definition73AtomTimeToNNReal data.incidence input.2 ∈
        definition73AssociatedTimeDomain data.layers tau ↔
        input.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
      rw [← definition73AtomTimeCoe_mem_realAssociatedTimeDomain_iff
        data.layers tau,
        definition73AtomTimeCoe_toNNReal_of_mem data.incidence input.2 horthant]
    rw [definition73RealTimeZeroExtension, Set.indicator_of_mem hinput]
    change associatedInputQMLiteralEquation78 hfull lowestLayerPositive labels tau fA
      initialLinks (definition73FullStarPhaseMeasurableEquiv hfull d input.1)
        (definition73AtomTimeToNNReal data.incidence input.2) = _
    simp only [associatedInputQMLiteralEquation78, htime,
      definition73LiteralEquation78BottomWeight,
      definition73NormalizedBottomEndConfiguration,
      associatedInputQMLiteralEquation78Phase, definition73BottomEndPhaseRestriction,
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_apply,
      Boltzmann.position, Boltzmann.velocity]
  · have hinput : input ∉ definition73LiftedNonnegativeTimeOrthant d data.incidence :=
      fun h ↦ horthant (mem_definition73LiftedNonnegativeTimeOrthant_iff.mp h)
    have htime : input.2 ∉ definition73RealAssociatedTimeDomain data.layers tau :=
      fun h ↦ horthant
        (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant
          data.layers tau lowestLayerPositive h)
    rw [definition73RealTimeZeroExtension, Set.indicator_of_notMem hinput, ite_eq_right htime]

/-- After the exact inverse full-real and history charts, the original
literal input is its supplied-bottom weight times the full real time-domain
indicator, with every atom time read literally from the history. -/
theorem definition73RealTimeZeroExtension_literalEquation78_history
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d) :
    definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowestLayerPositive
          labels tau fA initialLinks)
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
          ((definition73AtomOutputHistoryMeasurableEquiv
            wellFormed.linePathWellFormed presentations).symm (bottom, outputs))) =
      if (fun atom ↦ (outputs atom).2) ∈
          definition73RealAssociatedTimeDomain data.layers tau then
        definition73LiteralEquation78BottomWeight lowestLayerPositive labels tau fA
          initialLinks bottom
      else 0 := by
  let state := (definition73AtomOutputHistoryMeasurableEquiv
    wellFormed.linePathWellFormed presentations).symm (bottom, outputs)
  have hbottom : definition73BottomEndPhaseRestriction state.1 = bottom :=
    congrArg Prod.fst (definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates
      wellFormed.linePathWellFormed presentations (bottom, outputs))
  have h := definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight
    hfull lowestLayerPositive labels tau fA initialLinks
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
  have htimes :
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state).2 =
        (fun atom ↦ (outputs atom).2) := rfl
  simpa only [MeasurableEquiv.apply_symm_apply, hbottom, htimes] using h

end

end Boltzmann.Molecule
