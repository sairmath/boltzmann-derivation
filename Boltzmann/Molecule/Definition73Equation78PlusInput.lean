module

public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates
public import Boltzmann.Molecule.Definition73AtomOutputHistoryCoordinates
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# User-approved equation (7.8) plus input in original real history coordinates

The user explicitly selected the plus reading on 2026-09-28. Consume the
EXISTING definition73FullProofPlusMagnitudeInput, retaining each |fA|,
the exact initial-link factor, all bottom ends, and the same strict time
domain. The frozen literal-minus definitions and proofs remain untouched.
Only the bottom phase uses x + (ell_1 - 1) tau v. Existing full-real,
nonnegative-orthant and history charts supply the exact coordinate laws.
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

/-- The exact bottom-only factor from user-approved equation (7.8), excluding
only its time-domain indicator. The normalized configuration and all actual
bottom factors use the original bottom tuple and approved plus shift. -/
def definition73Equation78PlusBottomWeight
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
        ((bottom endEdge).1 +
          (definition73BottomEndStartTime lowestLayerPositive tau endEdge : ℝ) •
            (bottom endEdge).2,
          (bottom endEdge).2)|

/-- The approved plus bottom-only weight is measurable using only the original
fixed-time phase measurability of the approximate density. -/
theorem measurable_definition73Equation78PlusBottomWeight
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73Equation78PlusBottomWeight
      lowestLayerPositive labels tau fA initialLinks) := by
  unfold definition73Equation78PlusBottomWeight
  apply (initialLinks.measurable_value.comp
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      wellFormed.lineEndWellFormed labels d).measurable).mul
  apply Finset.measurable_prod
  intro endEdge _
  apply Measurable.abs
  apply (fA.measurable_phase _).comp
  fun_prop

/-- The source's positive diameter makes the actual link factor positive;
all original absolute density factors then give a nonnegative weight. -/
theorem definition73Equation78PlusBottomWeight_nonneg
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    0 ≤ definition73Equation78PlusBottomWeight
      lowestLayerPositive labels tau fA initialLinks bottom := by
  unfold definition73Equation78PlusBottomWeight
  apply mul_nonneg (le_of_lt ((initialLinks.satisfies _).pos hepsilon))
  exact Finset.prod_nonneg (fun _ _ ↦ abs_nonneg _)

/-- The approved plus input's real-time zero extension has precisely the
whole real strict-domain indicator and its actual bottom-phase weight. -/
theorem definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive
          labels tau fA initialLinks) input =
      if input.2 ∈ definition73RealAssociatedTimeDomain data.layers tau then
        definition73Equation78PlusBottomWeight lowestLayerPositive labels tau fA initialLinks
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
    change associatedInputQMProofCompatiblePlusMagnitude hfull lowestLayerPositive labels tau fA
      initialLinks (definition73FullStarPhaseMeasurableEquiv hfull d input.1)
        (definition73AtomTimeToNNReal data.incidence input.2) = _
    simp only [associatedInputQMProofCompatiblePlusMagnitude, htime,
      definition73Equation78PlusBottomWeight,
      definition73NormalizedBottomEndConfiguration,
      associatedInputQMProofCompatiblePlusPhase, definition73BottomEndPhaseRestriction,
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_apply,
      Boltzmann.position, Boltzmann.velocity]
  · have hinput : input ∉ definition73LiftedNonnegativeTimeOrthant d data.incidence :=
      fun h ↦ horthant (mem_definition73LiftedNonnegativeTimeOrthant_iff.mp h)
    have htime : input.2 ∉ definition73RealAssociatedTimeDomain data.layers tau :=
      fun h ↦ horthant
        (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant
          data.layers tau lowestLayerPositive h)
    rw [definition73RealTimeZeroExtension, Set.indicator_of_notMem hinput, ite_eq_right htime]

/-- After the exact inverse full-real and history charts, the approved
plus input is its supplied-bottom weight times the full real time-domain
indicator, with every atom time read literally from the history. -/
theorem definition73RealTimeZeroExtension_equation78Plus_history
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d) :
    definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive
          labels tau fA initialLinks)
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
          ((definition73AtomOutputHistoryMeasurableEquiv
            wellFormed.linePathWellFormed presentations).symm (bottom, outputs))) =
      if (fun atom ↦ (outputs atom).2) ∈
          definition73RealAssociatedTimeDomain data.layers tau then
        definition73Equation78PlusBottomWeight lowestLayerPositive labels tau fA
          initialLinks bottom
      else 0 := by
  let state := (definition73AtomOutputHistoryMeasurableEquiv
    wellFormed.linePathWellFormed presentations).symm (bottom, outputs)
  have hbottom : definition73BottomEndPhaseRestriction state.1 = bottom :=
    congrArg Prod.fst (definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates
      wellFormed.linePathWellFormed presentations (bottom, outputs))
  have h := definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight
    hfull lowestLayerPositive labels tau fA initialLinks
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
  have htimes :
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state).2 =
        (fun atom ↦ (outputs atom).2) := rfl
  simpa only [MeasurableEquiv.apply_symm_apply, hbottom, htimes] using h

end

end Boltzmann.Molecule
