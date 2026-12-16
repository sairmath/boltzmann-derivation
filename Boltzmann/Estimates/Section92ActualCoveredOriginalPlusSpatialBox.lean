module

public import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSource
public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordTransport
public import Boltzmann.Estimates.ActualOriginalClockHorizon
public import Boltzmann.Estimates.LatticeBallsCoverDimension
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# Original PLUS spatial sectors at the same actual C-three frame

The sectors use the original positive free-transport shift. Genuine lattice
coverage retains every original bottom end, including empty ends. The
existing original C/O path and clock-horizon estimates give every original
edge's fixed box. This box is a necessary indicator of the SAME sector and
speed-capped Covered payload; it does not replace that payload by a smaller
test. Actual child ports and prefix phase readback transport those boxes
to every edge of the actual unselected C-three child.

Coverage does not prove summability of the cell coefficients. The velocity
cap's high tail and the co-spine joint transport into each native fiber are
separate obligations. No source AE is restricted to a copied boundary,
and no reader alignment or desired box is a qualification hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSpatialBox

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open Section92ActualWordCanonicalThreeFrameReadback
open Section92ActualCoveredOriginalPlusSource
open ActualOriginalEdgePositionTube ActualOriginalClockHorizon
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualNormalCNativeState
open scoped ENNReal BigOperators

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- These are cells of the actual PLUS bottom coordinates, not of an
unshifted or minus-shifted representative. -/
def plusBottomCellSector (input : QualifiedSourceInput source family d epsilon)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ bottom : source.molecule.data.incidence.BottomEnd,
    freeTransport (definition73BottomEndStartTime input.lowest input.tau bottom)
      (raw.1 bottom.val) ∈ latticeCell d (alpha bottom)}

theorem measurableSet_plusBottomCellSector
    (input : QualifiedSourceInput source family d epsilon)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) :
    MeasurableSet (plusBottomCellSector input alpha) := by
  simp only [plusBottomCellSector, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro bottom
  change MeasurableSet {raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence |
    ‖(raw.1 bottom.val).1 +
        (definition73BottomEndStartTime input.lowest input.tau bottom : ℝ) •
          (raw.1 bottom.val).2 - latticePosition (alpha bottom)‖ ≤ Real.sqrt (d : ℝ)}
  apply measurableSet_le _ measurable_const
  fun_prop

/-- Every original all-edge state has a PLUS sector. No support or
nonempty carrier assumption is used. -/
theorem plusBottomCellSector_cover
    (input : QualifiedSourceInput source family d epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ∃ alpha, raw ∈ plusBottomCellSector input alpha := by
  have cover (bottom : source.molecule.data.incidence.BottomEnd) :=
    latticeBallsCover_all_dimensions d
      (freeTransport (definition73BottomEndStartTime input.lowest input.tau bottom)
        (raw.1 bottom.val)).1
  refine ⟨fun bottom => Classical.choose (cover bottom), ?_⟩
  intro bottom
  exact Classical.choose_spec (cover bottom)

private theorem original_bottom_plus_position_bound
    (input : QualifiedSourceInput source family d epsilon)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (sector : raw ∈ plusBottomCellSector input alpha)
    (V : ℝ) (cap : ∀ edge : source.molecule.data.incidence.Edge, ‖(raw.1 edge).2‖ ≤ V)
    (bottom : source.molecule.data.incidence.BottomEnd) :
    ‖(raw.1 bottom.val).1 - latticePosition (alpha bottom)‖ ≤
      Real.sqrt (d : ℝ) +
        |(definition73BottomEndStartTime input.lowest input.tau bottom : ℝ)| * V := by
  have cell := sector bottom
  change ‖(raw.1 bottom.val).1 +
      (definition73BottomEndStartTime input.lowest input.tau bottom : ℝ) •
        (raw.1 bottom.val).2 - latticePosition (alpha bottom)‖ ≤ Real.sqrt (d : ℝ) at cell
  let start : ℝ := definition73BottomEndStartTime input.lowest input.tau bottom
  have displacement : ‖start • (raw.1 bottom.val).2‖ ≤ |start| * V := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (cap bottom.val) (abs_nonneg _)
  calc
    _ = ‖((raw.1 bottom.val).1 + start • (raw.1 bottom.val).2 -
        latticePosition (alpha bottom)) - start • (raw.1 bottom.val).2‖ := by
      congr 1
      abel
    _ ≤ ‖(raw.1 bottom.val).1 + start • (raw.1 bottom.val).2 -
        latticePosition (alpha bottom)‖ + ‖start • (raw.1 bottom.val).2‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add cell displacement

/-- The original PLUS cell, actual clock domain and actual C/O contact
give all original edge boxes. Their centers and radii precede the state. -/
theorem original_plus_sector_all_edge_box
    (input : QualifiedSourceInput source family d epsilon)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (regular : ∀ atom, raw ∈
      (input.presentations atom).definition73RegularContactStateSet epsilon)
    (sector : raw ∈ plusBottomCellSector input alpha)
    (domain : raw.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau)
    (V : ℝ) (nonnegativeV : 0 ≤ V)
    (cap : ∀ edge : source.molecule.data.incidence.Edge, ‖(raw.1 edge).2‖ ≤ V)
    (edge : source.molecule.data.incidence.Edge) :
    let path := source.molecule.wellFormed.linePathWellFormed
    let line := source.molecule.data.incidence.lineOfEdge edge
    ‖(raw.1 edge).1 - latticePosition (alpha (path.lineEnds.bottomEndOf line))‖ ≤
      originalLineTubeRadius d source.molecule.data path input.tau V line := by
  intro path line
  let bottom := path.lineEnds.bottomEndOf line
  have tube := original_edge_position_tube path input.presentations epsilon raw regular V
    nonnegativeV cap
    (fun l => latticePosition (alpha (path.lineEnds.bottomEndOf l)))
    (fun l => Real.sqrt (d : ℝ) +
      |(definition73BottomEndStartTime input.lowest input.tau
        (path.lineEnds.bottomEndOf l) : ℝ)| * V)
    (fun l => original_bottom_plus_position_bound input alpha raw sector V cap
      (path.lineEnds.bottomEndOf l)) edge
  apply tube.trans
  change (Real.sqrt (d : ℝ) +
      |(definition73BottomEndStartTime input.lowest input.tau bottom : ℝ)| * V) +
        2 * V * originalLineClockSum path raw.2 line ≤
    (Real.sqrt (d : ℝ) + originalClockHorizon source.molecule.data input.tau * V) +
      2 * V * ((originalLineAtomCount path line : ℝ) *
        originalClockHorizon source.molecule.data input.tau)
  exact add_le_add
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (original_bottom_start_abs_le_horizon source.molecule.data input.tau input.lowest bottom)
      nonnegativeV))
    (mul_le_mul_of_nonneg_left
      (original_line_clock_sum_le_horizon source.molecule.data path input.tau input.lowest
        raw.2 domain line) (mul_nonneg (by norm_num) nonnegativeV))

private theorem original_support_domain
    (input : QualifiedSourceInput source family d epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (inside : (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw ∈
      input.support) :
    raw.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau ∧
      ∀ atom, raw ∈ (input.presentations atom).definition73RegularContactStateSet epsilon := by
  refine ⟨?_, ?_⟩
  · by_contra outside
    apply inside.1
    unfold QualifiedSourceInput.originalPlusQ
    have outsideInput :
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw).2 ∉
          definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau := outside
    rw [ite_eq_right outsideInput, mul_zero]
  · intro atom
    simpa only [MeasurableEquiv.apply_symm_apply] using inside.2 atom

section CoveredPayload

variable (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

/-- The original Covered payload is covered by its original PLUS sector
restrictions. This alone does not bound the sector sum. -/
theorem covered_payload_le_tsum_plus_sectors
    (input : QualifiedSourceInput source family d p.epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    coveredPlusPayload p hd two f0 finite input raw ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        (plusBottomCellSector input alpha).indicator
          (coveredPlusPayload p hd two f0 finite input) raw := by
  obtain ⟨alpha, inside⟩ := plusBottomCellSector_cover input raw
  have term := ENNReal.le_tsum (f := fun alpha =>
    (plusBottomCellSector input alpha).indicator (coveredPlusPayload p hd two f0 finite input) raw)
    alpha
  simpa only [Set.indicator_of_mem inside] using term

/-- Inserting the derived original all-edge box leaves this SAME
sector/cap payload pointwise unchanged. Original support is not dropped. -/
theorem covered_sector_payload_eq_original_box_indicator
    (input : QualifiedSourceInput source family d p.epsilon)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (V : ℝ) (nonnegativeV : 0 ≤ V)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    let payload := (plusBottomCellSector input alpha).indicator
      ({raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        ∀ edge, ‖(raw.1 edge).2‖ ≤ V}.indicator (coveredPlusPayload p hd two f0 finite input))
    let path := source.molecule.wellFormed.linePathWellFormed
    let box : Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
      {raw | ∀ edge, ‖(raw.1 edge).1 - latticePosition
          (alpha (path.lineEnds.bottomEndOf (source.molecule.data.incidence.lineOfEdge edge)))‖ ≤
        originalLineTubeRadius d source.molecule.data path input.tau V
          (source.molecule.data.incidence.lineOfEdge edge)}
    payload raw = box.indicator payload raw := by
  classical
  intro payload path box
  by_cases sector : raw ∈ plusBottomCellSector input alpha
  · by_cases cap : ∀ edge : source.molecule.data.incidence.Edge, ‖(raw.1 edge).2‖ ≤ V
    · by_cases zero : coveredPlusPayload p hd two f0 finite input raw = 0
      · have payloadZero : payload raw = 0 := by
          simp only [payload, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left sector, ite_eq_left cap,
            zero]
        simp only [Set.indicator_apply, payloadZero, ite_self]
      · have support : (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
          raw ∈ input.support := by
          by_contra outside
          apply zero
          have outsideRaw : raw ∉
              (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
                input.support := outside
          exact Set.indicator_of_notMem outsideRaw _
        obtain ⟨domain, regular⟩ := original_support_domain input raw support
        have inBox : raw ∈ box := fun edge => original_plus_sector_all_edge_box input alpha raw
          regular sector domain V nonnegativeV cap edge
        rw [Set.indicator_of_mem inBox]
    · have payloadZero : payload raw = 0 := by
        simp only [payload, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left sector, ite_eq_right cap]
      simp only [Set.indicator_apply, payloadZero, ite_self]
  · have payloadZero : payload raw = 0 := Set.indicator_of_notMem sector _
    simp only [Set.indicator_apply, payloadZero, ite_self]

end CoveredPayload

/-- All edges of the same actual C-three fixed child read original phases
and hence the original PLUS boxes. The original-edge map is chosen before
states through genuine child ports and the actual deletion prefix. -/
theorem actual_c_three_original_plus_box
    {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    let R := actualComponentFreeRemainder output leaf no33B i
    ∃ s : R.data.incidence.Atom, R.atom s = site ∧
      ∃ _kindR : R.data.incidence.atomKind s = .C,
        let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
        ∃ _shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ,
          ∃ original : fixed.incidence.Edge → source.molecule.data.incidence.Edge,
            ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
              (V : ℝ), 0 ≤ V →
              ∀ raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence,
                (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw ∈
                  input.support ∩ originalCell input output.word leaf →
                raw ∈ plusBottomCellSector input alpha →
                (∀ edge, ‖(raw.1 edge).2‖ ≤ V) →
                let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s
                  (actualComponentState output leaf no33B i d
                    ((output.word.trace leaf.1).stateTransport raw))
                ∀ edge : fixed.incidence.Edge,
                  child.1 edge = raw.1 (original edge) ∧
                    ‖(child.1 edge).1 - latticePosition
                      (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
                        (source.molecule.data.incidence.lineOfEdge (original edge))))‖ ≤
                      originalLineTubeRadius d source.molecule.data
                        source.molecule.wellFormed.linePathWellFormed input.tau V
                        (source.molecule.data.incidence.lineOfEdge (original edge)) ∧
                    ‖(child.1 edge).2‖ ≤ V := by
  intro R
  obtain ⟨_good, s, atSite, kindR, shape, _fixedPort, _originalFixed, _uniqueFixed,
    _nativeSlot, childRead⟩ := actual_unselected_c_three_frame_fixed_slot
      output leaf no33B i X site lookup atoms three kind unselected
  let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
  let portOf (edge : fixed.incidence.Edge) : fixed.incidence.Port :=
    Classical.choose ((fixed.incidence.edge_ne_emptyEnd_iff_exists_port
      (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) false).linePathWellFormed
      edge).mp (fixed_noEmpty R.data R.wf s edge))
  have portRead (edge : fixed.incidence.Edge) : fixed.incidence.portEdge (portOf edge) = edge :=
    Classical.choose_spec ((fixed.incidence.edge_ne_emptyEnd_iff_exists_port
      (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) false).linePathWellFormed
      edge).mp (fixed_noEmpty R.data R.wf s edge))
  let trace := output.word.trace leaf.1
  let targetEdge (edge : fixed.incidence.Edge) :=
    (output.word.target leaf.1).incidence.portEdge
      (R.port (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false (portOf edge)).val)
  let original (edge : fixed.incidence.Edge) :=
    Classical.choose (trace.edgeMap_surjective (targetEdge edge))
  have originalRead (edge : fixed.incidence.Edge) : trace.edgeMap (original edge) = targetEdge edge :=
    Classical.choose_spec (trace.edgeMap_surjective (targetEdge edge))
  refine ⟨s, atSite, kindR, shape, original, ?_⟩
  intro alpha V nonnegativeV raw inside sector cap child edge
  obtain ⟨domain, regular⟩ := original_support_domain input raw inside.1
  have targetRegular := regular_stateTransport trace input.presentations
    (ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed) epsilon raw regular
  have phases := (childRead d (trace.stateTransport raw) targetRegular).1 (portOf edge)
  have phase : child.1 edge = raw.1 (original edge) := by
    calc
      _ = (trace.stateTransport raw).1 (targetEdge edge) := by
        change child.1 (fixed.incidence.portEdge (portOf edge)) =
          (trace.stateTransport raw).1 (targetEdge edge) at phases
        rw [portRead edge] at phases
        exact phases
      _ = raw.1 (original edge) := by
        rw [← originalRead edge]
        exact stateTransport_phase_edgeMap_of_regular trace input.presentations epsilon raw regular _
  refine ⟨phase, ?_, ?_⟩
  · rw [phase]
    exact original_plus_sector_all_edge_box input alpha raw regular sector domain V nonnegativeV
      cap (original edge)
  · rw [phase]
    exact cap (original edge)

end
end Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSpatialBox
