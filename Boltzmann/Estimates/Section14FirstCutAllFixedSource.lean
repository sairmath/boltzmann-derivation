module

public import Boltzmann.Estimates.Section14FirstCutFixedLines
public import Boltzmann.Molecule.Definition814TerminalFixedLineEmbedding
public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# The actual first remainder's source with ALL fixed inputs retained

All literal fixed top and bottom edges of this actual remainder occupy
distinct native lines. The independently constructed backward source is
therefore pinned at those line coordinates and integrates only the actual
complementary line volume. Every supplied copied tuple retains all its
fixed inputs through the original O equations, within its OWN source.

The source is defined before any tuple or observable. Its full joint law
uses the SAME actual regular remainder measure and keeps every signed
clock. This is the necessary fixed-child source for the 14.28 physical
cut word, not yet equality with the original root's whole cut image.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutAllFixedSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open Section14FirstCutFixedLines TerminalCutSchedule TerminalFixedLineEmbedding
open RegularJointBackwardAssembly BackwardRawTopReadback FixedTopContactSupport
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last

private def fixedLine (edge : Definition73FixedEdge Fixed) : (Fixed).Line :=
  (Fixed).lineOfEdge edge.val

private abbrev SelectedLine :=
  {line : (Fixed).Line // line ∈ Set.range (fixedLine data wf schedule last)}

private abbrev OtherLine :=
  {line : (Fixed).Line // line ∉ Set.range (fixedLine data wf schedule last)}

private def fixedLineEquiv : SelectedLine data wf schedule last ≃ Definition73FixedEdge Fixed :=
  (Equiv.ofInjective (fixedLine data wf schedule last)
    (remainder_fixed_lines_injective data wf schedule last hlast fixedAreTop)).symm

private theorem fixedLineEquiv_symm_val (edge : Definition73FixedEdge Fixed) :
    ((fixedLineEquiv data wf schedule last hlast fixedAreTop).symm edge).val =
      (Fixed).lineOfEdge edge.val := rfl

variable {d : ℕ}

private abbrev OtherPhase := OtherLine data wf schedule last → PhasePoint d

/-- The actual native phase chart used by the physical first-cut source. -/
def allFixedSplit : Definition73LinePhaseConfiguration d (Fixed) ≃ᵐ
    Definition73FixedPhaseConfiguration d (Fixed) × OtherPhase (d := d) data wf schedule last :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : (Fixed).Line => PhasePoint d)
    (fun line => line ∈ Set.range (fixedLine data wf schedule last))).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Definition73FixedEdge Fixed => PhasePoint d)
          (fixedLineEquiv data wf schedule last hlast fixedAreTop))
        (MeasurableEquiv.refl (OtherPhase (d := d) data wf schedule last)))

/-- Literal fixed-line and complementary-line reads of the actual chart. -/
theorem allFixedSplit_apply (top : Definition73LinePhaseConfiguration d (Fixed)) :
    allFixedSplit data wf schedule last hlast fixedAreTop top =
      ((fun edge : Definition73FixedEdge Fixed => top ((Fixed).lineOfEdge edge.val)),
        fun line : OtherLine data wf schedule last => top line.val) := by
  apply Prod.ext
  · funext edge
    obtain ⟨line, rfl⟩ := (fixedLineEquiv data wf schedule last hlast fixedAreTop).surjective edge
    change MeasurableEquiv.piCongrLeft (fun _ : Definition73FixedEdge Fixed => PhasePoint d)
      (fixedLineEquiv data wf schedule last hlast fixedAreTop) (fun line => top line.val)
        (fixedLineEquiv data wf schedule last hlast fixedAreTop line) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    have val := fixedLineEquiv_symm_val data wf schedule last hlast fixedAreTop
      (fixedLineEquiv data wf schedule last hlast fixedAreTop line)
    rw [Equiv.symm_apply_apply] at val
    exact congrArg top val
  · rfl

private instance phase_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance other_sigmaFinite :
    SigmaFinite (volume : Measure (OtherPhase (d := d) data wf schedule last)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance fixed_sigmaFinite :
    SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d (Fixed))) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance line_sigmaFinite :
    SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d (Fixed))) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private theorem measurePreserving_allFixedSplit :
    MeasurePreserving (allFixedSplit (d := d) data wf schedule last hlast fixedAreTop)
      (volume : Measure (Definition73LinePhaseConfiguration d (Fixed)))
      ((volume : Measure (Definition73FixedPhaseConfiguration d (Fixed))).prod
        (volume : Measure (OtherPhase (d := d) data wf schedule last))) := by
  letI : Fintype (SelectedLine data wf schedule last) :=
    Subtype.fintype (fun line => line ∈ Set.range (fixedLine data wf schedule last))
  letI : SigmaFinite (volume : Measure (SelectedLine data wf schedule last → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : (Fixed).Line => PhasePoint d)
    (fun line => line ∈ Set.range (fixedLine data wf schedule last))
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge Fixed => PhasePoint d)
    (fixedLineEquiv data wf schedule last hlast fixedAreTop)
  exact (reindex.prod (MeasurePreserving.id
    (volume : Measure (OtherPhase (d := d) data wf schedule last)))).comp split

/-- The concrete actual remainder kernel retains ALL literal fixed inputs.
Only the proved complementary native line volume is integrated. -/
def allFixedKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d (Fixed))
      (Definition73AllEdgeRealAssociatedVariables d (Fixed)) :=
  ((backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon).comap
    (allFixedSplit data wf schedule last hlast fixedAreTop).symm
    (allFixedSplit data wf schedule last hlast fixedAreTop).symm.measurable) ∘ₖ
      (Kernel.id ×ₖ Kernel.const (Definition73FixedPhaseConfiguration d (Fixed))
        (volume : Measure (OtherPhase (d := d) data wf schedule last)))

private instance kernel_sfinite
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel (allFixedKernel (d := d) data wf schedule last hlast fixedAreTop presentations epsilon) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    fixedSchedule fixedPath (fixedP presentations) epsilon
  unfold allFixedKernel
  infer_instance

private def fixedReader (state : Definition73AllEdgeRealAssociatedVariables d (Fixed)) :
    Definition73FixedPhaseConfiguration d (Fixed) := fun edge => state.1 edge.val

private theorem measurable_fixedReader : Measurable (fixedReader (d := d) data wf schedule last) :=
  measurable_pi_lambda _ fun edge => (measurable_pi_apply edge.val).comp measurable_fst

private theorem ae_backward_readback
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (top : Definition73LinePhaseConfiguration d (Fixed)) :
    ∀ᵐ state ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon top,
      fixedReader data wf schedule last state =
        (allFixedSplit data wf schedule last hlast fixedAreTop top).1 := by
  filter_upwards [backwardRegularStateKernel_ae_contact fixedSchedule fixedPath (fixedP presentations) he top,
    backwardRegularStateKernel_ae_originalTop fixedSchedule fixedPath (fixedP presentations) epsilon top]
    with state contact readback
  rw [allFixedSplit_apply]
  funext edge
  change state.1 edge.val = top ((Fixed).lineOfEdge edge.val)
  exact ((fixedPath).definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    (fixedP presentations) epsilon state contact
      (remainder_fixed_same_segment_top data wf schedule last hlast fixedAreTop edge)).trans
        (congrArg (fun live => live ((Fixed).lineOfEdge edge.val)) readback)

private theorem kernel_apply
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    {s : Set (Definition73AllEdgeRealAssociatedVariables d (Fixed))} (hs : MeasurableSet s) :
    allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon fixed s =
      ∫⁻ other, backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
        ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)) s := by
  rw [allFixedKernel, Kernel.comp_apply' _ _ _ hs]
  exact Kernel.lintegral_id_prod (Kernel.measurable_coe _ hs)
    (Kernel.const (Definition73FixedPhaseConfiguration d (Fixed))
      (volume : Measure (OtherPhase (d := d) data wf schedule last))) fixed

/-- EACH supplied ALL-fixed tuple, including a copied singular tuple,
is read back in its own actual source with all original contact equations. -/
theorem all_fixed_remainder_source_readback
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : Definition73FixedPhaseConfiguration d (Fixed)) :
    ∀ᵐ state ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon fixed,
      (∀ edge : Definition73FixedEdge Fixed, state.1 edge.val = fixed edge) ∧
        ∀ atom : (Fixed).Atom, state ∈ (fixedP presentations atom).definition73RegularContactStateSet epsilon := by
  have hbad : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d (Fixed) |
      ¬ (fixedReader data wf schedule last state = fixed ∧
        ∀ atom : (Fixed).Atom, state ∈ (fixedP presentations atom).definition73RegularContactStateSet epsilon)} := by
    have hc : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d (Fixed) |
        ∀ atom : (Fixed).Atom, state ∈ (fixedP presentations atom).definition73RegularContactStateSet epsilon} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun atom =>
        (fixedP presentations atom).measurableSet_definition73RegularContactStateSet epsilon
    have hr : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d (Fixed) |
        fixedReader data wf schedule last state = fixed} :=
      measurableSet_eq_fun (measurable_fixedReader data wf schedule last)
        (show Measurable (fun _ : Definition73AllEdgeRealAssociatedVariables d (Fixed) => fixed)
          from measurable_const)
    exact (hr.inter hc).compl
  have law : ∀ᵐ state ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon fixed,
      fixedReader data wf schedule last state = fixed ∧
        ∀ atom : (Fixed).Atom, state ∈ (fixedP presentations atom).definition73RegularContactStateSet epsilon := by
    rw [ae_iff, kernel_apply data wf schedule last hlast fixedAreTop presentations epsilon fixed hbad]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply Filter.Eventually.of_forall
    intro other
    apply ae_iff.mp
    filter_upwards [ae_backward_readback data wf schedule last hlast fixedAreTop presentations he
        ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)),
      backwardRegularStateKernel_ae_contact fixedSchedule fixedPath (fixedP presentations) he
        ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other))]
      with state read contact
    exact ⟨by simpa only [MeasurableEquiv.apply_symm_apply] using read, contact⟩
  filter_upwards [law] with state good
  exact ⟨fun edge => congrFun good.1 edge, good.2⟩

/-- EACH supplied copied tuple uses its OWN explicit complementary-volume bind. -/
theorem all_fixed_remainder_source_lintegral
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    {F : Definition73AllEdgeRealAssociatedVariables d (Fixed) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ state, F state ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon fixed) =
      ∫⁻ other, ∫⁻ state, F state
        ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
          ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)) := by
  rw [allFixedKernel, Kernel.lintegral_comp _ _ _ hF]
  exact Kernel.lintegral_id_prod hF.lintegral_kernel
    (Kernel.const (Definition73FixedPhaseConfiguration d (Fixed))
      (volume : Measure (OtherPhase (d := d) data wf schedule last))) fixed

/-- FULL ALL-fixed/state joint reconstruction of the SAME actual regular
remainder source. The arbitrary NN test retains every phase and clock;
the native phase chart has scalar one and no exceptional supplied tuple. -/
theorem all_fixed_remainder_source_joint
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73FixedPhaseConfiguration d (Fixed) ×
      Definition73AllEdgeRealAssociatedVariables d (Fixed) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q ((fun edge : Definition73FixedEdge Fixed => state.1 edge.val), state)
      ∂(fixedSchedule).definition73ScheduledRegularJointMeasure (fixedP presentations) epsilon) =
      ∫⁻ fixed, ∫⁻ state, Q (fixed, state)
        ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon fixed := by
  let split := allFixedSplit (d := d) data wf schedule last hlast fixedAreTop
  let back := backwardRegularStateKernel (d := d) fixedSchedule fixedPath (fixedP presentations) epsilon
  let F : Definition73AllEdgeRealAssociatedVariables d (Fixed) → ℝ≥0∞ :=
    fun state => Q (fixedReader data wf schedule last state, state)
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    fixedSchedule fixedPath (fixedP presentations) epsilon
  have hF : Measurable F := hQ.comp ((measurable_fixedReader data wf schedule last).prodMk measurable_id)
  have hfull : Measurable (fun pair : Definition73LinePhaseConfiguration d (Fixed) ×
      Definition73AllEdgeRealAssociatedVariables d (Fixed) => Q ((split pair.1).1, pair.2)) :=
    hQ.comp (((measurable_fst.comp split.measurable).comp measurable_fst).prodMk measurable_snd)
  have hinner : Measurable (fun top : Definition73LinePhaseConfiguration d (Fixed) =>
      ∫⁻ state, Q ((split top).1, state) ∂back top) :=
    hfull.lintegral_kernel_prod_right' (κ := back)
  change (∫⁻ state, F state
    ∂(fixedSchedule).definition73ScheduledRegularJointMeasure (fixedP presentations) epsilon) = _
  rw [regularJointMeasure_eq_backwardRegularStateKernel_comp fixedSchedule fixedPath
      (fixedP presentations) hd he,
    Measure.lintegral_bind (Kernel.aemeasurable back) hF.aemeasurable]
  calc
    _ = ∫⁻ top : Definition73LinePhaseConfiguration d (Fixed),
        ∫⁻ state, Q ((split top).1, state) ∂back top := by
      apply lintegral_congr
      intro top
      apply lintegral_congr_ae
      filter_upwards [ae_backward_readback data wf schedule last hlast fixedAreTop presentations he top]
        with state read
      exact congrArg (fun fixed => Q (fixed, state)) read
    _ = ∫⁻ pair : Definition73FixedPhaseConfiguration d (Fixed) × OtherPhase (d := d) data wf schedule last,
        ∫⁻ state, Q (pair.1, state) ∂back (split.symm pair)
        ∂((volume : Measure (Definition73FixedPhaseConfiguration d (Fixed))).prod
          (volume : Measure (OtherPhase (d := d) data wf schedule last))) := by
      have transported := ((measurePreserving_allFixedSplit (d := d)
        data wf schedule last hlast fixedAreTop).symm split).lintegral_comp hinner
      simpa only [MeasurableEquiv.apply_symm_apply] using transported.symm
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d (Fixed),
        ∫⁻ other : OtherPhase (d := d) data wf schedule last,
          ∫⁻ state, Q (fixed, state) ∂back (split.symm (fixed, other)) :=
      MeasureTheory.lintegral_prod _
        (by simpa only [Function.comp_def, MeasurableEquiv.apply_symm_apply] using
          (hinner.comp split.symm.measurable).aemeasurable)
    _ = _ := lintegral_congr fun fixed =>
      (all_fixed_remainder_source_lintegral data wf schedule last hlast fixedAreTop presentations epsilon fixed
        (hQ.comp measurable_prodMk_left)).symm

end
end Boltzmann.Molecule.Section14FirstCutAllFixedSource
