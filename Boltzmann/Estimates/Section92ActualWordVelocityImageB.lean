module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordB
public import Boltzmann.Estimates.ActualOverlapVelocityImage
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The actual word's velocity image with ORIGINAL end radii, on the extended co-spine

The `{33B}`-carrying analog of `Section92ActualWordVelocityImage`: the
existing P9.9 source contraction applied to the SAME extended refined word
tree `outputCoSpineBCore output leaf select noTwo`, in which every `{33B}`
component is one `thirtyThreeB` node. The extended W4
(`wordOverlapVelocityImage_inputsB`) reads the genuine selected slots as the
external velocities; the extended W6 (`wordShapesB`) supplies every
unselected terminal's elementary/empty shape, a `{33B}` leaf's components
being atom-free or `{33}`. The deletion prefix chooses an original end
representative before states are read; those representatives are injective,
and regular original contact reads their actual phases, so the radius
product is bounded by the product over ALL original ends. The prefix's
retained-atom embedding supplies the original atom-count constant. Every
terminal all-edge cutoff follows from the exact terminal original-edge
reader, followed by the prefix phase map.

The set Y precedes presentations and source states. Its nonselected-terminal
count remains literal, including empty components and the components of
`{33B}` leaves.

## Nonclaims

No `NoThirtyThreeB` is assumed and no premise is added (`select` and `noTwo`
are the parameters of `outputCoSpineBCore`). No gain/count estimate or whole
(9.75)/(9.81) rate is asserted; original time/Q are unchanged and there is no
alternate kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordVelocityImageB

open Classical MeasureTheory Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB
open Section92ActualSelectedAtomsB Section92ActualWordReadbackB
open MixedFixedRootCompositionReorderWordB
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalAllEdgeOrigin
open scoped ENNReal BigOperators

noncomputable section

-- copy of the private originalEnd in Section92ActualWordVelocityImage
private def originalEnd {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (edge : ↥target.incidence.endEdges) :
    ↥source.incidence.endEdges :=
  ⟨Classical.choose (exists_endEdge_preimage trace edge.1 edge.2),
    (Classical.choose_spec (exists_endEdge_preimage trace edge.1 edge.2)).1⟩

-- copy of the private originalEnd_map in Section92ActualWordVelocityImage
private theorem originalEnd_map {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (edge : ↥target.incidence.endEdges) :
    trace.edgeMap (originalEnd trace edge).1 = edge.1 :=
  (Classical.choose_spec (exists_endEdge_preimage trace edge.1 edge.2)).2

-- copy of the private originalEnd_injective in Section92ActualWordVelocityImage
private theorem originalEnd_injective {source target : MoleculeData}
    (trace : ODeletionPrefix source target) : Function.Injective (originalEnd trace) := by
  intro first second equal
  apply Subtype.ext
  calc
    first.1 = trace.edgeMap (originalEnd trace first).1 := (originalEnd_map trace first).symm
    _ = trace.edgeMap (originalEnd trace second).1 := congrArg (fun e => trace.edgeMap e.1) equal
    _ = second.1 := originalEnd_map trace second

-- copy of the private original_radius_product in Section92ActualWordVelocityImage
private theorem original_radius_product {source target : MoleculeData} (d : ℕ)
    (trace : ODeletionPrefix source target) (X : ↥source.incidence.endEdges → ℝ)
    (one : ∀ edge, 1 ≤ X edge) :
    (∏ edge : ↥target.incidence.endEdges, X (originalEnd trace edge) ^ d) ≤
      ∏ edge : ↥source.incidence.endEdges, X edge ^ d := by
  let image := Finset.univ.image (originalEnd trace)
  have product : (∏ edge ∈ image, X edge ^ d) =
      ∏ edge : ↥target.incidence.endEdges, X (originalEnd trace edge) ^ d :=
    Finset.prod_image (originalEnd_injective trace).injOn
  rw [← product]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ image)
    (fun edge _ => pow_nonneg (le_trans zero_le_one (one edge)) d)
    (fun edge _ _ => one_le_pow₀ (one edge))

-- copy of the private glue_restricted_phase in Section92ActualWordVelocityImage
private theorem glue_restricted_phase {M : RawIncidence} {d : ℕ}
    (raw : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M raw)
      (definition73RestrictStarPhase d M raw) = raw := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M _ _ ⟨edge, star⟩
  · have fixed : edge ∈ M.fixedEndEdges :=
      (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star
    exact definition73GlueFixedPhase_apply_fixed d M _ _ ⟨edge, fixed⟩

-- copy of the private flattened_velocity_mem in Section92ActualWordVelocityImage
private theorem flattened_velocity_mem {Index : Type*} {d n : ℕ}
    (name : Fin d × Index ≃ Fin n) (first second : Index → Velocity d)
    (read : ∀ index, first index = second index)
    (Y : Set (EuclideanSpace ℝ (Fin n)))
    (member : WithLp.toLp 2
      (fun i => first (name.symm i).2 (name.symm i).1) ∈ Y) :
    WithLp.toLp 2 (fun i => second (name.symm i).2 (name.symm i).1) ∈ Y := by
  have equal : WithLp.toLp 2 (fun i => first (name.symm i).2 (name.symm i).1) =
      WithLp.toLp 2 (fun i => second (name.symm i).2 (name.symm i).1) := by
    congr 1
    funext i
    exact congrArg (fun v : Velocity d => v (name.symm i).1) (read (name.symm i).2)
  exact equal ▸ member

/-- One measurable P9.9 image on the actual original word graph of the
extended co-spine. Its radius and atom-count budget belongs to the ORIGINAL
source, and its terminal cutoffs are read from the SAME original state. Y is
fixed before that state. -/
theorem exists_actual_word_velocity_imageB
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    {constants : Constants} {input : QualifiedSourceInput source family d epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    let spine := outputCoSpineBCore output leaf select noTwo
    let selected := selectedTerminalComponentsB spine.2
    ∀ (choices : ChoicesB spine.2) (orientations : OrientationsB spine.2),
      IncomingWitnessB spine.2 choices orientations →
      ∀ (omega : ↥selected → HardSphere.CollisionNormal d) (Cv L : ℝ),
        3 ≤ L → (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L →
        ∀ (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
          let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
            (Fintype.equivFin (Fin d × ↥selected)).trans
              (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
          ∃ Y : Set (EuclideanSpace ℝ (Fin (d * selected.card))), MeasurableSet Y ∧
            volume Y ≤ ENNReal.ofReal
              (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                  source.molecule.data.incidence.atomCount *
                L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) ∧
            ∀ (presentations :
                source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
              (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d)
              (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence),
              (parameterProjectionB spine.2 d ((terminalCoordinatesB spine.2 d).symm
                (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
                  wordReadbackGraphB output leaf select noTwo choices orientations presentations →
              (∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(state.1 edge.1).2‖ ≤ X edge) →
              (∀ edge : source.molecule.data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L ^ Cv) →
              WithLp.toLp 2 (fun i => velocity (outputName.symm i).2 (outputName.symm i).1) ∈ Y := by
  intro spine selected choices orientations witness omega Cv L large threshold X one outputName
  let trace := output.word.trace leaf.1
  let target := output.word.target leaf.1
  let Xtarget : ↥target.incidence.endEdges → ℝ := fun edge => X (originalEnd trace edge)
  obtain ⟨atom, p, side, H, F, R, _one, _fixed, slots, _free, _injectF, _injectR,
    _disjoint, image⟩ := ActualOverlapVelocityImage.exists_overlap_selected_velocity_image
      spine.1 selected (selectedTerminalComponents_pieceIsThreeB spine.2)
  obtain ⟨Y, measurableY, volumeY, includes⟩ := image d (fun t => (omega t : Velocity d))
    (fun t => HardSphere.CollisionNormal.norm_coe (omega t)) Cv L large threshold
    (wordShapesB output leaf select noTwo) Xtarget (fun edge => one (originalEnd trace edge))
  refine ⟨Y, measurableY, volumeY.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have atoms : target.incidence.atomCount ≤ source.molecule.data.incidence.atomCount := by
      simpa only [Identity.card] using Fintype.card_le_of_injective
        trace.retainedAtomEmbedding trace.retainedAtomEmbedding.injective
    have baseOne : (1 : ℝ) ≤ 6 * Real.exp (2 * Real.pi) := by
      have lower := Real.add_one_le_exp (2 * Real.pi)
      nlinarith [Real.pi_pos]
    have aOne : (1 : ℝ) ≤ (6 * Real.exp (2 * Real.pi)) ^ (5 * d) := one_le_pow₀ baseOne
    have atomBudget : ((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
        target.incidence.atomCount ≤ ((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
        source.molecule.data.incidence.atomCount := pow_le_pow_right₀ aOne atoms
    have radiusBudget := original_radius_product d trace X one
    change _ ≤ _
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right atomBudget
        (Real.rpow_nonneg (by linarith : 0 ≤ L) _)
    · exact radiusBudget
    · exact Finset.prod_nonneg fun edge _ => pow_nonneg (le_trans zero_le_one (one _)) d
    · exact mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  · intro presentations time velocity state graph endBound allEdgeBound
    let raw := trace.stateTransport state
    let fixed := definition73RestrictFixedPhase d target.incidence raw.1
    let star := (definition73RestrictStarPhase d target.incidence raw.1, raw.2)
    let targetPresentations := trace.target_wellFormed.definition73AtomBranchPresentationFamily
    have read := glue_restricted_phase raw.1
    have inputs := wordOverlapVelocityImage_inputsB output leaf select noTwo choices orientations
      witness presentations targetPresentations omega time velocity state graph atom p side H F
      (fun t => ⟨(slots t).1, (slots t).2.1⟩)
    have targetEndBound (edge : ↥target.incidence.endEdges) :
        ‖(definition73GlueFixedPhase d target.incidence fixed star.1 edge.1).2‖ ≤ Xtarget edge := by
      change ‖(definition73GlueFixedPhase d target.incidence
        (definition73RestrictFixedPhase d target.incidence raw.1)
        (definition73RestrictStarPhase d target.incidence raw.1) edge.1).2‖ ≤ _
      rw [read, ← originalEnd_map trace edge]
      rw [stateTransport_phase_edgeMap_of_regular trace presentations epsilon state graph.1]
      exact endBound (originalEnd trace edge)
    have targetAllEdgeBound (edge : target.incidence.Edge) : ‖(raw.1 edge).2‖ ≤ L ^ Cv := by
      obtain ⟨original, rfl⟩ := trace.edgeMap_surjective edge
      rw [stateTransport_phase_edgeMap_of_regular trace presentations epsilon state graph.1]
      exact allEdgeBound original
    have terminalBound (terminal : TerminalComponent spine.1) (_ : terminal ∉ selected)
        (edge : (terminalData spine.1 terminal).incidence.Edge) :
        ‖((terminalState spine.1 d fixed star terminal).1 edge).2‖ ≤ L ^ Cv := by
      rw [terminalState_phase_eq_original spine.1 terminal edge d fixed star]
      change ‖(definition73GlueFixedPhase d target.incidence
        (definition73RestrictFixedPhase d target.incidence raw.1)
        (definition73RestrictStarPhase d target.incidence raw.1) _).2‖ ≤ _
      rw [read]
      exact targetAllEdgeBound _
    have member := includes targetPresentations fixed star inputs.1 inputs.2.1
      inputs.2.2.1 targetEndBound terminalBound
    let nativeVelocity : ↥selected → Velocity d := fun terminal =>
      ((terminalState spine.1 d fixed star terminal.1).1 (F terminal).1).2
    have velocityRead : ∀ terminal, nativeVelocity terminal = velocity terminal := inputs.2.2.2
    exact flattened_velocity_mem outputName nativeVelocity velocity velocityRead Y member

end

end Boltzmann.Estimates.Section92ActualWordVelocityImageB
