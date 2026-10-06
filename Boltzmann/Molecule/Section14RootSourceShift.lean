module

public import Boltzmann.Molecule.Section14RootPhaseShift
public import Boltzmann.Molecule.ActualTerminalClassStarSource

/-!
# Root translation on the actual mixed tree source

Section 14 uses the already constructed original split-class source. Its
independent native roots admit a common phase translation with scalar one.
The exact all-edge reader commutes with this translation, including every
original fixed end and unchanged signed clocks. Thus the complete profile
pairing at a translated root is the pairing of the shifted SAME test.
This is the source covariance needed to localize the existing joint limit
at the single original root before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSourceShift

open Classical MeasureTheory
open ActualProfileCutTree ActualTerminalClassStarSource ActualTerminalAtomPartition
open Section14RootPhaseShift
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)

/-- Translate each independent original root once, including untouched STAR ends. -/
def rootShift (offset : PhasePoint d) (roots : RootBlocks tree d) : RootBlocks tree d :=
  (fun edge => roots.1 edge + offset, fun edgeClass => roots.2 edgeClass + offset)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- The actual root law is preserved, without replacing any chain by ambient volume. -/
theorem measurePreserving_rootShift (offset : PhasePoint d) :
    MeasurePreserving (rootShift tree d offset) (rootBlockMeasure tree d)
      (rootBlockMeasure tree d) := by
  have phase : MeasurePreserving (fun point : PhasePoint d => point + offset)
      (volume : Measure (PhasePoint d)) (volume : Measure (PhasePoint d)) :=
    (measurePreserving_add_right (volume : Measure (Position d)) offset.1).prod
      (measurePreserving_add_right (volume : Measure (Velocity d)) offset.2)
  have indexed (I : Type) [Fintype I] :
      MeasurePreserving (fun roots : I → PhasePoint d => fun i => roots i + offset)
        (volume : Measure (I → PhasePoint d)) (volume : Measure (I → PhasePoint d)) := by
    rw [volume_pi]
    exact measurePreserving_pi _ _ (fun _ => phase)
  exact (indexed (UntouchedStar tree)).prod (indexed (OriginalSplitClass tree))

private theorem starReader_shift (offset : PhasePoint d) (roots : RootBlocks tree d)
    (edge : Definition73StarEdge data.incidence) :
    starReader tree d (rootBlockReader tree d (rootShift tree d offset roots)) edge =
      starReader tree d (rootBlockReader tree d roots) edge + offset := by
  unfold starReader
  cases (starBlockEquiv tree).symm edge <;> rfl

/-- Exact original-state readback after shifting the supplied boundary and roots. -/
theorem allEdgeReader_shift (offset : PhasePoint d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (roots : RootBlocks tree d) :
    allEdgeReader tree d (fun edge => fixed edge + offset)
        (rootBlockReader tree d (rootShift tree d offset roots)) =
      fun edge => allEdgeReader tree d fixed (rootBlockReader tree d roots) edge + offset := by
  funext edge
  obtain ⟨entry, rfl⟩ := (definition73EdgeEquivStarSumFixed data.incidence).symm.surjective edge
  cases entry with
  | inl star =>
      simpa only [allEdgeReader, definition73EdgeEquivStarSumFixed_symm_inl,
        definition73GlueFixedPhase_apply_star] using starReader_shift tree d offset roots star
  | inr fixedEdge =>
      simp only [allEdgeReader, definition73EdgeEquivStarSumFixed_symm_inr,
        definition73GlueFixedPhase_apply_fixed]

/-- At every supplied original fixed tuple, arbitrary measurable local profiles
and the complete common Q have the exact translated source pairing. -/
theorem lintegral_profile_source_shift
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (offset : PhasePoint d) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    let mu := (rootBlockMeasure tree d).prod
      (volume : Measure (Definition73RealAtomTimes data.incidence))
    let state := fun boundary (input : RootBlocks tree d ×
        Definition73RealAtomTimes data.incidence) =>
      (allEdgeReader tree d boundary (rootBlockReader tree d input.1), input.2)
    (∫⁻ input, definition73AllEdgeProfileFluxProduct presentations epsilon profiles
        (state (fun edge => fixed edge + offset) input) *
      Q (state (fun edge => fixed edge + offset) input) ∂mu) =
      ∫⁻ input, definition73AllEdgeProfileFluxProduct presentations epsilon profiles
        (state fixed input) * Q (stateShift offset (state fixed input)) ∂mu := by
  intro mu state
  let translated := fun input : RootBlocks tree d × Definition73RealAtomTimes data.incidence =>
    (rootShift tree d offset input.1, input.2)
  letI : SigmaFinite (rootBlockMeasure tree d) := by
    unfold rootBlockMeasure
    infer_instance
  have preserving : MeasurePreserving translated mu mu :=
    (measurePreserving_rootShift tree d offset).prod (MeasurePreserving.id _)
  have measurableState (boundary : Definition73FixedPhaseConfiguration d data.incidence) :
      Measurable (state boundary) :=
    (((measurable_allEdgeReader tree d boundary).comp
      (measurable_rootBlockReader tree d)).comp measurable_fst).prodMk measurable_snd
  have reader (input : RootBlocks tree d × Definition73RealAtomTimes data.incidence) :
      state (fun edge => fixed edge + offset) (translated input) =
        stateShift offset (state fixed input) := by
    apply Prod.ext
    · exact allEdgeReader_shift tree d offset fixed input.1
    · rfl
  have measurableIntegrand : Measurable (fun input =>
      definition73AllEdgeProfileFluxProduct presentations epsilon profiles
        (state (fun edge => fixed edge + offset) input) *
      Q (state (fun edge => fixed edge + offset) input)) :=
    ((measurable_definition73AllEdgeProfileFluxProduct presentations epsilon profiles measurableProfiles).mul
      hQ).comp (measurableState (fun edge => fixed edge + offset))
  rw [← preserving.lintegral_comp measurableIntegrand]
  apply lintegral_congr
  intro input
  rw [reader, profileFluxProduct_shift]

end
end Boltzmann.Molecule.Section14RootSourceShift
