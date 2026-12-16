module

public import Boltzmann.Molecule.ActualSelectedAngularSiteOrder
public import Boltzmann.Molecule.ActualWholeThreeAngularSource

/-!
# Actual selected-terminal names for the literal angular source

The recursive selected angles are indexed by their literal terminal owners,
using the existing head-first selected-site equivalence rather than any
cardinality-chosen permutation. The chart preserves the finite product of
the original unnormalized angular measures and has pointwise site readback.

The whole-three literal source consumer keeps the SAME choices, incoming
witnesses, complete Q, original epsilon factor and current-state native word.
Only independent angular coordinates are renamed. This is not chronological
operator order, arbitrary-tree coverage or identification of the paper R.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNamedAngularSource

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualNormalThreeAngularChart MixedSelectedAngularCoordinates
open ActualSelectedAngularSiteOrder ActualWholeThreeAngularSource
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Rename the SAME recursive angles by the actual selected-terminal owner
of each head-first site, using its proved literal bijection. -/
def terminalCoordinates (selection : Selection tree) (d : ℕ) :
    Angles selection d ≃ᵐ (↥(selectedTerminalComponents selection) → AngularVariables d) :=
  (angularCoordinates selection d).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥(selectedTerminalComponents selection) => AngularVariables d)
      (selectedTerminalEquiv selection))

/-- The named value at the literal owner of selectedAtomAt is exactly the
existing angular value at that same site, not at a cardinality-chosen slot. -/
theorem terminalCoordinates_apply (selection : Selection tree) (d : ℕ)
    (theta : Angles selection d) (index : Fin (selectedCount selection)) :
    terminalCoordinates selection d theta (selectedTerminalEquiv selection index) =
      angularCoordinates selection d theta index := by
  change (MeasurableEquiv.piCongrLeft
    (fun _ : ↥(selectedTerminalComponents selection) => AngularVariables d)
    (selectedTerminalEquiv selection)) (angularCoordinates selection d theta)
      (selectedTerminalEquiv selection index) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => AngularVariables d)
    (selectedTerminalEquiv selection)
    (angularCoordinates selection d theta) index

/-- Recovering recursive angles reads the supplied variable at the SAME
actual terminal owner. Combined with C2434's atom decoder, this is per-site. -/
theorem terminalCoordinates_symm_apply (selection : Selection tree) (d : ℕ)
    (named : ↥(selectedTerminalComponents selection) → AngularVariables d)
    (index : Fin (selectedCount selection)) :
    angularCoordinates selection d ((terminalCoordinates selection d).symm named) index =
      named (selectedTerminalEquiv selection index) := by
  calc
    angularCoordinates selection d ((terminalCoordinates selection d).symm named) index =
        terminalCoordinates selection d ((terminalCoordinates selection d).symm named)
          (selectedTerminalEquiv selection index) :=
      (terminalCoordinates_apply selection d ((terminalCoordinates selection d).symm named) index).symm
    _ = named (selectedTerminalEquiv selection index) :=
      congrFun ((terminalCoordinates selection d).apply_symm_apply named)
        (selectedTerminalEquiv selection index)

/-- Exact unnormalized angular Pi law on ACTUAL selected terminal names.
No nonempty-selection or positive-dimension hypothesis is needed. -/
theorem measurePreserving_terminalCoordinates (selection : Selection tree) (d : ℕ) :
    MeasurePreserving (terminalCoordinates selection d)
      (selectedAngleMeasure selection d)
      (Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d)) := by
  letI : SigmaFinite (angularMeasure d) := by
    unfold angularMeasure
    infer_instance
  exact (measurePreserving_piCongrLeft
    (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d)
    (selectedTerminalEquiv selection)).comp
      (measurePreserving_angularCoordinates selection d)

theorem map_terminalCoordinates (selection : Selection tree) (d : ℕ) :
    Measure.map (terminalCoordinates selection d) (selectedAngleMeasure selection d) =
      Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d) :=
  (measurePreserving_terminalCoordinates selection d).map_eq

/-- The SAME complete nonnegative integrand under actual terminal-named
coordinates. The measurable equivalence needs no measurable-test premise. -/
theorem lintegral_selectedAngleMeasure_eq_terminal
    (selection : Selection tree) (d : ℕ) (F : Angles selection d → ℝ≥0∞) :
    (∫⁻ theta, F theta ∂selectedAngleMeasure selection d) =
      ∫⁻ named, F ((terminalCoordinates selection d).symm named)
        ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d) :=
  (measurePreserving_terminalCoordinates selection d).symm.lintegral_map_equiv F

/-- All actual whole-three terminals are selected internally, and their
literal names index the independent angular variables of the original
Q_M 1_P integral. Choices and SAME incoming witnesses precede analytic data. -/
theorem exists_literal_indicator_eq_wholeThree_terminal_pi
    (skeleton : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    let selected := wholeThreeTerminals tree
    let marked := markSelected skeleton selected
    ∃ (choices : Choices marked) (orientations : Orientations marked),
      selectedTerminalComponents marked = selected ∧
      selectedCount marked = selected.card ∧
      IncomingWitness marked choices orientations ∧
      ∀ (d : ℕ), 0 < d →
        ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
          (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
          (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
          ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
            (event : Set (Definition73RealAssociatedVariables d data.incidence)),
            MeasurableSet event →
            let originalQ := event.indicator (fun input => ENNReal.ofReal
              (definition73RealTimeZeroExtension
                (definition73FullLiteralEquation78Input
                  full lowest labels tau fA initialLinks) input))
            let allEdgeQ := fun state :
                Definition73AllEdgeRealAssociatedVariables d data.incidence =>
              originalQ
                ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state)
            schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
                presentations epsilon originalQ =
              ∫⁻ named, normalizedPairing marked choices full d epsilon
                  ((terminalCoordinates marked d).symm named) allEdgeQ
                ∂Measure.pi
                  (fun _ : ↥(selectedTerminalComponents marked) => angularMeasure d) := by
  dsimp only
  obtain ⟨choices, orientations, sameSet, sameCount, incoming, law⟩ :=
    exists_literal_indicator_eq_wholeThree_pi skeleton full schedule presentations
  refine ⟨choices, orientations, sameSet, sameCount, incoming, ?_⟩
  intro d hd lowest labels tau fA epsilon he initialLinks event hevent
  let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state)
  let F := fun theta : Angles (markSelected skeleton (wholeThreeTerminals tree)) d =>
    normalizedPairing (markSelected skeleton (wholeThreeTerminals tree)) choices full
      d epsilon theta allEdgeQ
  exact (law d hd lowest labels tau fA epsilon he initialLinks event hevent).trans
    ((lintegral_selectedAngleMeasure_eq_pi
      (markSelected skeleton (wholeThreeTerminals tree)) d F).symm.trans
      (lintegral_selectedAngleMeasure_eq_terminal
        (markSelected skeleton (wholeThreeTerminals tree)) d F))

end

end Boltzmann.Molecule.ActualTerminalNamedAngularSource
