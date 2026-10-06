module

public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer
public import Boltzmann.Molecule.Definition814TerminalCutTopCoordinates
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# Exact raw/star reconstruction on every top-only retained fixed fiber

When every original fixed end is top, the supplied fixed-top tuple gives
ALL original fixed phases through the existing literal edge reclassification.
The actual retained-top kernel reads those phases back on EACH supplied
fiber. Its complete raw state is therefore recovered from the original
star phases, all real atom times, and that SAME supplied fixed tuple by
the existing nonfull fixed-coordinate measurable equivalence.

Pushing this existing fiber to star/time coordinates loses no information:
mapping back by the exact inverse chart recovers the original raw measure.
This is coordinate transport of a genuine constructed fiber, not a new
source law, product volume on a fixed slice, or ambient-AE restriction.
No fullness, terminality, all-C, positive dimension, positive epsilon or
mass normalization is required. Empty carriers and signed clocks remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedTopStarFiber

open Classical MeasureTheory
open NonfullFixedCoordinateTransfer TerminalCutTopCoordinates
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (hpath : data.incidence.LinePathWellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)

local notation "Raw" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Integrated" => Definition73RealAssociatedVariables d data.incidence
local notation "chart" => nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
local notation "fiber" =>
  retainedFixedTopKernel (M := data.incidence) (d := d) schedule hpath presentations epsilon

/-- ALL fixed phases, not merely a selected subset, equal the supplied
literal fixed-top parameters on EACH actual retained-top fiber. -/
theorem retainedFixedTopKernel_ae_allFixed
    (fixed : FixedTopPhase d data.incidence) :
    ∀ᵐ state ∂fiber fixed,
      definition73RestrictFixedPhase d data.incidence state.1 =
        fixedTopToAllFixed data fixedAreTop fixed := by
  filter_upwards [retainedFixedTopKernel_ae_readback
    schedule hpath presentations epsilon fixed] with state readback
  exact (fixedTopToAllFixed_readback data fixedAreTop state).symm.trans
    (congrArg (fixedTopToAllFixed (d := d) data fixedAreTop) readback)

/-- The EXISTING nonfull chart reconstructs the whole raw state from
literal star/time coordinates and the SAME supplied all-fixed tuple.
The AE statement is derived on this fiber, never from ambient volume. -/
theorem retainedFixedTopKernel_ae_starInverse
    (fixed : FixedTopPhase d data.incidence) :
    ∀ᵐ state ∂fiber fixed,
      (chart).symm
        ((definition73RestrictStarPhase d data.incidence state.1, state.2),
          fixedTopToAllFixed data fixedAreTop fixed) = state := by
  filter_upwards [retainedFixedTopKernel_ae_allFixed
    data hpath schedule fixedAreTop presentations epsilon fixed] with state readback
  have inverse := (chart).symm_apply_apply state
  rw [nonfullFixedCoordinateMeasurableEquiv_apply, readback] at inverse
  exact inverse

/-- The star/time image of the actual retained-top fiber has a genuine
inverse image back to its SAME complete raw law. The displayed gluing map
is the pre-existing chart, not an assumed slice or source equivalence. -/
theorem retainedFixedTopKernel_starImage_map_inverse
    (fixed : FixedTopPhase d data.incidence) :
    ((fiber fixed).map (fun state : Raw =>
      (definition73RestrictStarPhase d data.incidence state.1, state.2))).map
        (fun integrated : Integrated =>
          (chart).symm (integrated, fixedTopToAllFixed data fixedAreTop fixed)) =
      fiber fixed := by
  have hread : Measurable (fun state : Raw =>
      (definition73RestrictStarPhase d data.incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d data.incidence).comp measurable_fst).prodMk measurable_snd
  have hrestore : Measurable (fun integrated : Integrated =>
      (chart).symm (integrated, fixedTopToAllFixed data fixedAreTop fixed)) :=
    (chart).symm.measurable.comp
      (measurable_prodMk_right (y := fixedTopToAllFixed (d := d) data fixedAreTop fixed))
  rw [Measure.map_map hrestore hread]
  exact (Measure.map_congr (retainedFixedTopKernel_ae_starInverse
    data hpath schedule fixedAreTop presentations epsilon fixed)).trans Measure.map_id

/-- SAME arbitrary measurable test of the entire original raw state,
including every fixed label and signed clock, on the actual star-image
measure. Zero or infinite fiber masses are retained without division. -/
theorem lintegral_retainedFixedTopKernel_starInverse
    (fixed : FixedTopPhase d data.incidence) {Q : Raw → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂fiber fixed) =
      ∫⁻ integrated, Q ((chart).symm
        (integrated, fixedTopToAllFixed data fixedAreTop fixed))
        ∂(fiber fixed).map (fun state : Raw =>
          (definition73RestrictStarPhase d data.incidence state.1, state.2)) := by
  have hrestore : Measurable (fun integrated : Integrated =>
      (chart).symm (integrated, fixedTopToAllFixed data fixedAreTop fixed)) :=
    (chart).symm.measurable.comp
      (measurable_prodMk_right (y := fixedTopToAllFixed (d := d) data fixedAreTop fixed))
  calc
    _ = ∫⁻ state, Q state
        ∂((fiber fixed).map (fun state : Raw =>
          (definition73RestrictStarPhase d data.incidence state.1, state.2))).map
            (fun integrated : Integrated =>
              (chart).symm (integrated, fixedTopToAllFixed data fixedAreTop fixed)) :=
      congrArg (fun measure : Measure Raw => ∫⁻ state, Q state ∂measure)
        (retainedFixedTopKernel_starImage_map_inverse
          data hpath schedule fixedAreTop presentations epsilon fixed).symm
    _ = _ := lintegral_map hQ hrestore

end

end Boltzmann.Molecule.RetainedTopStarFiber
