module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration

/-!
# Exact raw/STAR reconstruction on every bottom-only retained fixed fiber

When ALL original fixed ends are bottom, the supplied fixed-bottom tuple
gives every original fixed phase through literal edge reclassification.
The independently constructed retained-bottom kernel reads those SAME
parameters back on EACH supplied fiber. Its complete raw state is therefore
reconstructed by the existing nonfull chart from its STAR phases, signed
real atom clocks, and that SAME supplied all-fixed tuple.

The actual STAR/time image maps back to the original raw measure, retaining
its zero or infinite mass. No top-kernel renaming, ambient-AE restriction,
source equality, fullness, all-C, noEmpty, positive dimension/epsilon,
finite mass or normalization premise is used. Empty carriers remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedBottomStarFiber

open Classical MeasureTheory
open NonfullFixedCoordinateTransfer RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Reclassify the SAME literal original fixed edge as a fixed bottom end,
using exactly the bottom-only boundary hypothesis. No label is chosen. -/
def fixedEdgeAsBottom (data : MoleculeData)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (edge : Definition73FixedEdge data.incidence) : FixedBottomEdge data.incidence :=
  ⟨⟨edge.val, fixedAreBottom edge.val edge.property⟩, edge.property⟩

/-- Every original fixed phase is the supplied phase at that SAME edge;
no fixed coordinate is introduced as an integrated replacement. -/
def fixedBottomToAllFixed (data : MoleculeData)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (fixed : FixedBottomPhase d data.incidence) :
    Definition73FixedPhaseConfiguration d data.incidence :=
  fun edge => fixed (fixedEdgeAsBottom data fixedAreBottom edge)

theorem measurable_fixedBottomToAllFixed (data : MoleculeData)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge) :
    Measurable (fixedBottomToAllFixed (d := d) data fixedAreBottom) :=
  measurable_pi_lambda _ fun edge =>
    measurable_pi_apply (fixedEdgeAsBottom data fixedAreBottom edge)

/-- Expanding the actual bottom reader gives exactly the complete literal
fixed-coordinate restriction of the SAME raw state, pointwise. -/
theorem fixedBottomToAllFixed_readback (data : MoleculeData)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    fixedBottomToAllFixed data fixedAreBottom (fixedBottomReader state) =
      definition73RestrictFixedPhase d data.incidence state.1 := rfl

variable (data : MoleculeData) (hpath : data.incidence.LinePathWellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (fixedAreBottom : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)

local notation "Raw" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Integrated" => Definition73RealAssociatedVariables d data.incidence
local notation "chart" => nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
local notation "fiber" =>
  retainedFixedBottomKernel (M := data.incidence) (d := d) schedule presentations epsilon

include hpath

/-- ALL original fixed phases equal the supplied bottom-only tuple on EACH
independently defined retained-bottom fiber, from that law's OWN readback. -/
theorem retainedFixedBottomKernel_ae_allFixed
    (fixed : FixedBottomPhase d data.incidence) :
    ∀ᵐ state ∂fiber fixed,
      definition73RestrictFixedPhase d data.incidence state.1 =
        fixedBottomToAllFixed data fixedAreBottom fixed := by
  filter_upwards [retainedFixedBottomKernel_ae_readback
    schedule hpath presentations epsilon fixed] with state readback
  exact (fixedBottomToAllFixed_readback data fixedAreBottom state).symm.trans
    (congrArg (fixedBottomToAllFixed (d := d) data fixedAreBottom) readback)

/-- The EXISTING chart recovers the whole raw state from its literal
STAR/time coordinates and the SAME supplied fixed phases. This AE statement
is on the actual bottom fiber, not a specialization of ambient-volume AE. -/
theorem retainedFixedBottomKernel_ae_starInverse
    (fixed : FixedBottomPhase d data.incidence) :
    ∀ᵐ state ∂fiber fixed,
      (chart).symm
        ((definition73RestrictStarPhase d data.incidence state.1, state.2),
          fixedBottomToAllFixed data fixedAreBottom fixed) = state := by
  filter_upwards [retainedFixedBottomKernel_ae_allFixed
    data hpath schedule fixedAreBottom presentations epsilon fixed] with state readback
  have inverse := (chart).symm_apply_apply state
  rw [nonfullFixedCoordinateMeasurableEquiv_apply, readback] at inverse
  exact inverse

/-- Pushing the genuine retained-bottom law to STAR/time and back through
the existing chart gives the SAME complete raw measure at every fixed input.
Neither a source correspondence nor a conditional-kernel choice is assumed. -/
theorem retainedFixedBottomKernel_starImage_map_inverse
    (fixed : FixedBottomPhase d data.incidence) :
    ((fiber fixed).map (fun state : Raw =>
      (definition73RestrictStarPhase d data.incidence state.1, state.2))).map
        (fun integrated : Integrated =>
          (chart).symm (integrated, fixedBottomToAllFixed data fixedAreBottom fixed)) =
      fiber fixed := by
  have hread : Measurable (fun state : Raw =>
      (definition73RestrictStarPhase d data.incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d data.incidence).comp
      measurable_fst).prodMk measurable_snd
  have hrestore : Measurable (fun integrated : Integrated =>
      (chart).symm (integrated, fixedBottomToAllFixed data fixedAreBottom fixed)) :=
    (chart).symm.measurable.comp
      (measurable_prodMk_right (y := fixedBottomToAllFixed (d := d) data fixedAreBottom fixed))
  rw [Measure.map_map hrestore hread]
  exact (Measure.map_congr (retainedFixedBottomKernel_ae_starInverse
    data hpath schedule fixedAreBottom presentations epsilon fixed)).trans Measure.map_id

/-- SAME arbitrary measurable complete raw-state Q on the actual STAR/time
image. Every fixed phase and signed clock is recovered; zero and infinite
fiber masses remain untouched, with no division or probability convention. -/
theorem lintegral_retainedFixedBottomKernel_starInverse
    (fixed : FixedBottomPhase d data.incidence) {Q : Raw → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂fiber fixed) =
      ∫⁻ integrated, Q ((chart).symm
        (integrated, fixedBottomToAllFixed data fixedAreBottom fixed))
        ∂(fiber fixed).map (fun state : Raw =>
          (definition73RestrictStarPhase d data.incidence state.1, state.2)) := by
  have hrestore : Measurable (fun integrated : Integrated =>
      (chart).symm (integrated, fixedBottomToAllFixed data fixedAreBottom fixed)) :=
    (chart).symm.measurable.comp
      (measurable_prodMk_right (y := fixedBottomToAllFixed (d := d) data fixedAreBottom fixed))
  calc
    _ = ∫⁻ state, Q state
        ∂((fiber fixed).map (fun state : Raw =>
          (definition73RestrictStarPhase d data.incidence state.1, state.2))).map
            (fun integrated : Integrated =>
              (chart).symm (integrated, fixedBottomToAllFixed data fixedAreBottom fixed)) :=
      congrArg (fun measure : Measure Raw => ∫⁻ state, Q state ∂measure)
        (retainedFixedBottomKernel_starImage_map_inverse
          data hpath schedule fixedAreBottom presentations epsilon fixed).symm
    _ = _ := lintegral_map hQ hrestore

end

end Boltzmann.Molecule.RetainedBottomStarFiber
