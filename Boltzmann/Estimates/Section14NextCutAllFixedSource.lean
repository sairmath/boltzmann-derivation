module

public import Boltzmann.Estimates.Section14NextCutFixedReadbackGeometry
public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Independently constructed ALL-fixed source of the actual next remainder

The next remainder has its own actual native line chart, using the proved
ALL-fixed injection and true-TOP geometry. Its backward regular kernel is
constructed before any copied tuple or test, and integrates only its own
unfixed native line volume. EACH fixed tuple is read in its own contact
source. This is the next native source needed by physical14.28/P6.1/Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutAllFixedSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding
open RegularJointBackwardAssembly BackwardRawTopReadback FixedTopContactSupport
open Section14NextCutFixedLines Section14NextCutFixedReadbackGeometry
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (M : RawIncidence)

private def fixedLine (edge : Definition73FixedEdge M) : M.Line :=
  M.lineOfEdge edge.val

private abbrev SelectedLine :=
  {line : M.Line // line ∈ Set.range (fixedLine M)}

private abbrev OtherLine :=
  {line : M.Line // line ∉ Set.range (fixedLine M)}

private def fixedLineEquiv (injective : Function.Injective (fun edge : Definition73FixedEdge M => M.lineOfEdge edge.val)) : SelectedLine M ≃ Definition73FixedEdge M :=
  (Equiv.ofInjective (fixedLine M)
    injective).symm

private theorem fixedLineEquiv_symm_val (injective : Function.Injective (fun edge : Definition73FixedEdge M => M.lineOfEdge edge.val)) (edge : Definition73FixedEdge M) :
    ((fixedLineEquiv M injective).symm edge).val =
      M.lineOfEdge edge.val := rfl

variable {d : ℕ}

private abbrev OtherPhase := OtherLine M → PhasePoint d

/-- The actual native phase chart used by the physical first-cut source. -/
private def phaseChart (injective : Function.Injective (fun edge : Definition73FixedEdge M => M.lineOfEdge edge.val)) : Definition73LinePhaseConfiguration d M ≃ᵐ
    Definition73FixedPhaseConfiguration d M × OtherPhase (d := d) M :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : M.Line => PhasePoint d)
    (fun line => line ∈ Set.range (fixedLine M))).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Definition73FixedEdge M => PhasePoint d)
          (fixedLineEquiv M injective))
        (MeasurableEquiv.refl (OtherPhase (d := d) M)))

/-- Literal fixed-line and complementary-line reads of the actual chart. -/
private theorem phaseChart_apply (injective : Function.Injective (fun edge : Definition73FixedEdge M => M.lineOfEdge edge.val)) (top : Definition73LinePhaseConfiguration d M) :
    phaseChart M injective top =
      ((fun edge : Definition73FixedEdge M => top (M.lineOfEdge edge.val)),
        fun line : OtherLine M => top line.val) := by
  apply Prod.ext
  · funext edge
    obtain ⟨line, rfl⟩ := (fixedLineEquiv M injective).surjective edge
    change MeasurableEquiv.piCongrLeft (fun _ : Definition73FixedEdge M => PhasePoint d)
      (fixedLineEquiv M injective) (fun line => top line.val)
        (fixedLineEquiv M injective line) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    have val := fixedLineEquiv_symm_val M injective
      (fixedLineEquiv M injective line)
    rw [Equiv.symm_apply_apply] at val
    exact congrArg top val
  · rfl

private instance phase_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance other_sigmaFinite :
    SigmaFinite (volume : Measure (OtherPhase (d := d) M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance fixed_sigmaFinite :
    SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance line_sigmaFinite :
    SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private theorem measurePreserving_phaseChart (injective : Function.Injective (fun edge : Definition73FixedEdge M => M.lineOfEdge edge.val)) :
    MeasurePreserving (phaseChart (d := d) M injective)
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure (Definition73FixedPhaseConfiguration d M)).prod
        (volume : Measure (OtherPhase (d := d) M))) := by
  letI : Fintype (SelectedLine M) :=
    Subtype.fintype (fun line => line ∈ Set.range (fixedLine M))
  letI : SigmaFinite (volume : Measure (SelectedLine M → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : M.Line => PhasePoint d)
    (fun line => line ∈ Set.range (fixedLine M))
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedLineEquiv M injective)
  exact (reindex.prod (MeasurePreserving.id
    (volume : Measure (OtherPhase (d := d) M)))).comp split

private abbrev firstR (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData data wf {schedule.atomAt last} false

private abbrev firstRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData_wellFormed data wf {schedule.atomAt last} false

private abbrev nextR (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} false

private abbrev nextRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} false

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
  (nextLast : Fin (firstR data wf schedule last).incidence.atomCount)
  (nextTerminal : nextLast.val + 1 = (firstR data wf schedule last).incidence.atomCount)
  (selectedC : (firstR data wf schedule last).incidence.atomKind (nextSchedule.atomAt nextLast) = .C)

/-- Actual native lines not carrying ANY literal next fixed input. -/
abbrev NextOtherLine := OtherLine (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast))

/-- The complementary native volume phase carrier for the next source. -/
abbrev NextOtherPhase (d : ℕ) := NextOtherLine data wf schedule last nextSchedule nextLast → PhasePoint d

/-- Native ALL-fixed chart, constructed from the proved actual injection. -/
def nextAllFixedSplit : Definition73LinePhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) ≃ᵐ
    Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) × NextOtherPhase data wf schedule last nextSchedule nextLast d :=
  phaseChart (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) (next_remainder_fixed_lines_injective data wf schedule last hlast fixedAreTop
    nextSchedule nextLast nextTerminal selectedC)

/-- Every fixed coordinate and every complementary coordinate is literal. -/
theorem nextAllFixedSplit_apply (top : Definition73LinePhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast))) :
    nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC top =
      ((fun edge : Definition73FixedEdge (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) => top ((MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)).lineOfEdge edge.val)),
        fun line : NextOtherLine data wf schedule last nextSchedule nextLast => top line.val) :=
  phaseChart_apply (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) (next_remainder_fixed_lines_injective data wf schedule last hlast fixedAreTop
    nextSchedule nextLast nextTerminal selectedC) top

/-- The finite actual chart preserves volume with scalar exactly one. -/
theorem measurePreserving_nextAllFixedSplit :
    MeasurePreserving (nextAllFixedSplit (d := d) data wf schedule last hlast fixedAreTop
      nextSchedule nextLast nextTerminal selectedC)
      (volume : Measure (Definition73LinePhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast))))
      ((volume : Measure (Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)))).prod
        (volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d))) :=
  measurePreserving_phaseChart (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) (next_remainder_fixed_lines_injective data wf schedule last hlast
    fixedAreTop nextSchedule nextLast nextTerminal selectedC)

/-- Genuine next backward source with all supplied fixed inputs retained.
The source and its complementary volume are defined before phi and Q. -/
def nextAllFixedKernel
    (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) : Kernel (Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)))
      (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast))) :=
  ((backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) epsilon).comap
    (nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm
    (nextAllFixedSplit data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC).symm.measurable) ∘ₖ
      (Kernel.id ×ₖ Kernel.const (Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)))
        (volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d)))

private theorem next_kernel_sfinite
    (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) : IsSFiniteKernel (nextAllFixedKernel (d := d) data wf schedule last hlast fixedAreTop
      nextSchedule nextLast nextTerminal selectedC presentations epsilon) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) epsilon
  unfold nextAllFixedKernel
  infer_instance

private theorem next_kernel_apply
    (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)))
    {s : Set (Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)))} (hs : MeasurableSet s) :
    nextAllFixedKernel data wf schedule last hlast fixedAreTop nextSchedule nextLast nextTerminal selectedC
      presentations epsilon fixed s =
      ∫⁻ other, backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) epsilon
        ((nextAllFixedSplit data wf schedule last hlast fixedAreTop
          nextSchedule nextLast nextTerminal selectedC).symm (fixed, other)) s := by
  rw [nextAllFixedKernel, Kernel.comp_apply' _ _ _ hs]
  exact Kernel.lintegral_id_prod (Kernel.measurable_coe _ hs)
    (Kernel.const (Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)))
      (volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d))) fixed

/-- EACH supplied fixed tuple uses its own exact complementary-volume bind. -/
theorem next_all_fixed_source_lintegral
    (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)))
    {Q : Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop
      nextSchedule nextLast nextTerminal selectedC presentations epsilon fixed) =
      ∫⁻ other, ∫⁻ state, Q state
        ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) epsilon
          ((nextAllFixedSplit data wf schedule last hlast fixedAreTop
            nextSchedule nextLast nextTerminal selectedC).symm (fixed, other)) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d)
    (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) epsilon
  rw [nextAllFixedKernel, Kernel.lintegral_comp _ _ _ hQ]
  exact Kernel.lintegral_id_prod hQ.lintegral_kernel
    (Kernel.const (Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)))
      (volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d))) fixed

private def fixedReader (state : Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast))) :
    Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) := fun edge => state.1 edge.val

private theorem measurable_fixedReader : Measurable (fixedReader (d := d) data wf schedule last nextSchedule nextLast) :=
  measurable_pi_lambda _ fun edge => (measurable_pi_apply edge.val).comp measurable_fst

private theorem ae_native_backward_readback
    (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (top : Definition73LinePhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast))) :
    ∀ᵐ state ∂backwardRegularStateKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) epsilon top,
      fixedReader data wf schedule last nextSchedule nextLast state =
        (nextAllFixedSplit data wf schedule last hlast fixedAreTop
          nextSchedule nextLast nextTerminal selectedC top).1 := by
  filter_upwards [backwardRegularStateKernel_ae_contact (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) he top,
    backwardRegularStateKernel_ae_originalTop (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) epsilon top]
    with state contact topRead
  rw [nextAllFixedSplit_apply]
  funext edge
  change state.1 edge.val = top ((MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)).lineOfEdge edge.val)
  exact (((MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast))).definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) epsilon state contact
    (next_remainder_fixed_same_segment_top data wf schedule last hlast fixedAreTop
      nextSchedule nextLast nextTerminal selectedC edge)).trans
        (congrArg (fun live => live ((MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)).lineOfEdge edge.val)) topRead)

/-- EACH supplied next fixed tuple, including a copied singular tuple,
is read in its independently constructed native source with full contact. -/
theorem next_all_fixed_source_readback
    (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : Definition73FixedPhaseConfiguration d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast))) :
    ∀ᵐ state ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop
      nextSchedule nextLast nextTerminal selectedC presentations epsilon fixed,
      (∀ edge : Definition73FixedEdge (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)), state.1 edge.val = fixed edge) ∧
        ∀ atom : (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)).Atom, state ∈ ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) atom).definition73RegularContactStateSet epsilon := by
  have hbad : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) |
      ¬ (fixedReader data wf schedule last nextSchedule nextLast state = fixed ∧
        ∀ atom : (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)).Atom, state ∈ ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) atom).definition73RegularContactStateSet epsilon)} := by
    have hc : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) |
        ∀ atom : (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)).Atom, state ∈ ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) atom).definition73RegularContactStateSet epsilon} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun atom =>
        ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) atom).measurableSet_definition73RegularContactStateSet epsilon
    have hr : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)) |
        fixedReader data wf schedule last nextSchedule nextLast state = fixed} :=
      measurableSet_eq_fun (measurable_fixedReader data wf schedule last nextSchedule nextLast) measurable_const
    exact (hr.inter hc).compl
  have law : ∀ᵐ state ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop
      nextSchedule nextLast nextTerminal selectedC presentations epsilon fixed,
      fixedReader data wf schedule last nextSchedule nextLast state = fixed ∧
        ∀ atom : (MoleculeData.incidence (nextR data wf schedule last nextSchedule nextLast)).Atom, state ∈ ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations) atom).definition73RegularContactStateSet epsilon := by
    rw [ae_iff, next_kernel_apply data wf schedule last hlast fixedAreTop
      nextSchedule nextLast nextTerminal selectedC presentations epsilon fixed hbad]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply Filter.Eventually.of_forall
    intro other
    apply ae_iff.mp
    filter_upwards [ae_native_backward_readback data wf schedule last hlast fixedAreTop
        nextSchedule nextLast nextTerminal selectedC presentations he
        ((nextAllFixedSplit data wf schedule last hlast fixedAreTop
          nextSchedule nextLast nextTerminal selectedC).symm (fixed, other)),
      backwardRegularStateKernel_ae_contact (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast false) (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)) ((terminalFixedPresentations (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast presentations)) he
        ((nextAllFixedSplit data wf schedule last hlast fixedAreTop
          nextSchedule nextLast nextTerminal selectedC).symm (fixed, other))]
      with state read contact
    exact ⟨by simpa only [MeasurableEquiv.apply_symm_apply] using read, contact⟩
  filter_upwards [law] with state good
  exact ⟨fun edge => congrFun good.1 edge, good.2⟩

end
end Boltzmann.Molecule.Section14NextCutAllFixedSource
