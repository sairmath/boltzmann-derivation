module

public import Boltzmann.Estimates.ActualOriginalClockHorizon
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback

/-!
# Necessary actual free-output boxes with original lattice centers

The actual original tube and original horizon provide the fixed spatial
bounds transported through the literal free STAR reader here.

Every actual free edge is a star by inherited fullness. The existing whole
cut star equivalence identifies its phase with a literal ORIGINAL edge,
including empty edges. Thus the original graph, literal-minus sector,
strict original time domain and original all-edge speed cap imply fixed
boxes on the complete free reader. Centers and radii use the ORIGINAL
owner line, original alpha and original upper-layer clock horizon.

The final equality only inserts this necessary box indicator into the
SAME original graph/sector/event unit test. It neither replaces that test
by a named child event nor identifies original bottoms with free bottoms.
No kernel assumption, ambient almost-everywhere transfer, spatial support
premise, finite trace, tail estimate or global sector coverage is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualFreeOriginalPositionTube

open Classical Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutPhaseReader
open ActualGeneralFreeFullness ActualNativeKeptFreeReadback
open ActualOriginalClockHorizon ActualBottomSectorTrace
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedParameterReader
open ActualMixedParameterGraphMajorant
open scoped ENNReal

noncomputable section

section Coordinates

variable (data : MoleculeData) (wf : data.WellFormed)
  (cut : Finset data.incidence.Atom) (full : data.IsFull)

local notation "Free" =>
  MoleculeData.incidence (generalCutOutputData data wf cut true)

/-- Every actual free edge, including empty ends, reads this literal
original star. No bottom-end identification enters this definition. -/
def originalFreeEdge (edge : (Free).Edge) : data.incidence.Edge :=
  (generalCutOutputOriginalStarSumEquiv data wf cut
    (Sum.inl ((definition73FullStarEdgeEquiv
      (generalCutOutput_free_isFull data wf cut full)).symm edge))).val

private theorem freeReader_phase_original {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : (Free).Edge) :
    (freeReader data wf cut d state).1 edge =
      state.1 (originalFreeEdge data wf cut full edge) := by
  let star : Definition73StarEdge Free :=
    (definition73FullStarEdgeEquiv
      (generalCutOutput_free_isFull data wf cut full)).symm edge
  have star_val : star.val = edge := rfl
  have read := generalCutPhaseReader_star wf.linePathWellFormed
    wf.parentAcyclic cut d state.1
    (generalCutOutputStarSumEquiv data wf cut (Sum.inl star))
  change (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic cut d state.1)
      (generalCutOutputEdgeEquiv data wf cut true edge).val =
    state.1 (generalCutOutputOriginalStarSumEquiv data wf cut (Sum.inl star)).val
  rw [generalCutOutputStarSumEquiv_inl_val, star_val] at read
  exact read

/-- Fixed boxes for ALL free-output edges at their ORIGINAL owner-line
alpha centers. The radius depends on original data and tau, never a state. -/
def freeOriginalPositionBox {d : ℕ} (ctx : MainEstimateCommonContext d)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ)) (L : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d Free) :=
  {state | ∀ edge : (Free).Edge,
    ‖(state.1 edge).1 - latticePosition
      (alpha (wf.linePathWellFormed.lineEnds.bottomEndOf
        (data.incidence.lineOfEdge (originalFreeEdge data wf cut full edge))))‖ ≤
      originalLineTubeRadius d data wf.linePathWellFormed ctx.parameters.tau L
        (data.incidence.lineOfEdge (originalFreeEdge data wf cut full edge))}

/-- Original regular contact and the actual one-sector clock/cap test
produce the necessary complete free-state box, without a support input. -/
theorem freeReader_mem_originalPositionBox {d : ℕ}
    (ctx : MainEstimateCommonContext d)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet ctx.parameters.epsilon)
    (sector : state ∈ originalBottomCellSector ctx data lowest alpha)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau)
    (L : ℝ) (hL : 0 ≤ L)
    (cap : ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L) :
    freeReader data wf cut d state ∈ freeOriginalPositionBox data wf cut full ctx alpha L := by
  intro edge
  change ‖((freeReader data wf cut d state).1 edge).1 - latticePosition
      (alpha (wf.linePathWellFormed.lineEnds.bottomEndOf
        (data.incidence.lineOfEdge (originalFreeEdge data wf cut full edge))))‖ ≤ _
  rw [freeReader_phase_original data wf cut full state edge]
  exact original_edge_position_fixed_tube_of_sector ctx data wf.linePathWellFormed
    lowest alpha presentations state hregular sector domain L hL cap
      (originalFreeEdge data wf cut full edge)

end Coordinates

/-- Insert only a necessary FREE box into C855's SAME original unit test,
with its all-original-edge cap retained. Original graph, dyadic radii,
literal-minus sector, arbitrary original event and whole strict time
domain stay on the left and inside the unchanged test on the right. -/
theorem graph_unit_eq_free_box_mul {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (cut : Finset data.incidence.Atom)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (tree : CutTree data wf) (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) (L : ℝ) (hL : 0 ≤ L)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let radiusSector := {original : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ edge : ↥data.incidence.endEdges, ‖(original.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge} ∩
        originalBottomCellSector ctx data lowest alpha
    let unitTest := fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      if (parameterProjection selection d theta, original) ∈
          readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
      then radiusSector.indicator (fun original =>
        if chart.symm original ∈ event ∧ (chart.symm original).2 ∈
            definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau ∧
            (∀ edge : data.incidence.Edge, ‖(original.1 edge).2‖ ≤ L)
        then (1 : ℝ≥0∞) else 0) original else 0
    unitTest state =
      (freeOriginalPositionBox data wf cut full ctx alpha L).indicator (fun _ => (1 : ℝ≥0∞))
        (freeReader data wf cut d state) * unitTest state := by
  intro chart radiusSector unitTest
  by_cases onGraph : (parameterProjection selection d theta, state) ∈
      readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
  · by_cases inRadius : state ∈ radiusSector
    · by_cases inUnit : chart.symm state ∈ event ∧ (chart.symm state).2 ∈
          definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau ∧
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L)
      · have box := freeReader_mem_originalPositionBox data wf cut full ctx lowest alpha
          presentations state onGraph.1 inRadius.2 inUnit.2.1 L hL inUnit.2.2
        simp only [unitTest, ite_eq_left onGraph, Set.indicator_of_mem inRadius,
          ite_eq_left inUnit, Set.indicator_of_mem box, mul_one]
      · simp only [unitTest, ite_eq_left onGraph, Set.indicator_of_mem inRadius,
          ite_eq_right inUnit, mul_zero]
    · simp only [unitTest, ite_eq_left onGraph, Set.indicator_of_notMem inRadius, mul_zero]
  · simp only [unitTest, ite_eq_right onGraph, mul_zero]

end

end Boltzmann.Estimates.ActualFreeOriginalPositionTube
