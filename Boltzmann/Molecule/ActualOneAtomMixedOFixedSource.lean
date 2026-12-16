module

public import Boltzmann.Molecule.Definition91ActualFullOneAtomSource
public import Boltzmann.Molecule.Definition73FixedPhaseFiber
public import Boltzmann.Molecule.Definition73ScheduledOriginalOSerialReadback

/-!
# The original mixed fixed carrier of a sole O atom

Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed64--65,
Definition8.11(1), printed71, and Proposition9.1(1), printed75.


The fixed ends are literally TOP0 and BOTTOM1 of the same original atom.
Their finite-coordinate chart preserves native ALL-fixed volume with
coefficient one. The actual O joint source copies TOP0 from BOTTOM0; this
source-AE equality, followed by the existing original one-atom source
formula, gives the SAME arbitrary ALL-fixed/state test over native mixed
fixed volume and the actual local O kernel. No fixed designation changes,
and the original complete state update retains the original signed clock.

The explicit two-bottom shape describes the atom-bearing source in scope;
it does not erase isolated empty-edge components of a larger molecule.
No fullness, source law, finite mass, contact, nullity, positivity or
dimension premise is introduced. Zero and infinite lower integrals remain
allowed. This is a genuine joint identity, not a physical Delta assertion,
an every-mixed-fixed conditional uniqueness theorem, or a normalization
or evaluation estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneAtomMixedOFixedSource

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ScheduledOriginalOSerialReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {atom : M.Atom}

attribute [local instance 2000] Fintype.ofFinite

/-- The two displayed original mixed fixed labels are genuinely distinct. -/
theorem top_zero_ne_bottom_one
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1) :
    presentation.topEdgeAtSlot 0 ≠ presentation.bottomEdgeAtSlot 1 := by
  intro same
  have form := (M.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inl rfl))
  have endMember := (M.mem_endEdges _).mpr (Or.inr (Or.inl form))
  have top : M.IsTopEnd (presentation.topEdgeAtSlot 0) := by
    exact (M.isTopEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨presentation.topPortAtSlot 0,
        (M.mem_portsOfEdge _ _).mpr rfl,
        ((M.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem 0)).2⟩⟩
  have nonempty : M.edgeForm (presentation.topEdgeAtSlot 0) ≠ .emptyEnd := by
    rw [form]
    simp
  have incidence := presentation.bottomEdgeAtSlot_incidence (1 : Fin 2)
  rw [← same] at incidence
  exact hpath.not_edgeAtAtomOnSide_bottom_of_topEnd top nonempty atom incidence

private def fixedSlotEquiv
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1) :
    Fin 2 ≃ Definition73FixedEdge M := by
  let first : Definition73FixedEdge M :=
    ⟨presentation.topEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let second : Definition73FixedEdge M :=
    ⟨presentation.bottomEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  have distinct : first ≠ second := by
    intro equal
    exact top_zero_ne_bottom_one hpath presentation fixed_shape (congrArg Subtype.val equal)
  exact Equiv.ofBijective (fun slot : Fin 2 => if slot = 0 then first else second)
    ⟨by
      intro left right equal
      fin_cases left <;> fin_cases right <;> simp_all,
      by
      intro edge
      rcases (fixed_shape edge.val).mp edge.property with left | right
      · exact ⟨0, by simpa only [ite_true] using (Subtype.ext left.symm : first = edge)⟩
      · exact ⟨1, by simpa only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          using (Subtype.ext right.symm : second = edge)⟩⟩

/-- Ordered coordinates on the actual original mixed ALL-fixed carrier. -/
def fixedPairChart (d : ℕ)
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1) :
    Definition73FixedPhaseConfiguration d M ≃ᵐ PhasePoint d × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedSlotEquiv hpath presentation fixed_shape)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))

/-- The chart reads original TOP0 first and original BOTTOM1 second. -/
theorem fixedPairChart_apply (d : ℕ)
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1)
    (fixed : Definition73FixedPhaseConfiguration d M) :
    fixedPairChart d hpath presentation fixed_shape fixed =
      (fixed ⟨presentation.topEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩,
        fixed ⟨presentation.bottomEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩) := rfl

/-- Restriction gives exactly the same two original all-edge readers. -/
theorem fixedPairChart_restrict (d : ℕ)
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1)
    (phases : Definition73AllEdgePhaseConfiguration d M) :
    fixedPairChart d hpath presentation fixed_shape (definition73RestrictFixedPhase d M phases) =
      (phases (presentation.topEdgeAtSlot 0), phases (presentation.bottomEdgeAtSlot 1)) := rfl

/-- Native mixed fixed volume becomes native ordered phase volume with
scalar one, including dimension zero. -/
theorem measurePreserving_fixedPairChart (d : ℕ)
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1) :
    MeasurePreserving (fixedPairChart d hpath presentation fixed_shape)
      (volume : Measure (Definition73FixedPhaseConfiguration d M))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedSlotEquiv hpath presentation fixed_shape)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Definition73FixedEdge M => PhasePoint d)
        (fixedSlotEquiv hpath presentation fixed_shape))
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp reindex

/-- The actual one-O-atom joint source disintegrates over ORIGINAL mixed
ALL-fixed volume, followed by its existing local O law and complete update.
The same arbitrary measurable joint test retains every original coordinate. -/
theorem lintegral_joint_allFixed_test_eq_native_fixed_one_overlap
    {d : ℕ} (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (epsilon : ℝ)
    {T : Definition73FixedPhaseConfiguration d M ×
      Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hT : Measurable T) :
    let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let chart := fixedPairChart d hpath presentation fixed_shape
    let seed := fun fixed : Definition73FixedPhaseConfiguration d M =>
      definition73BottomSeed
        ((bottomPairChart d hpath presentation bottom_shape).symm (chart fixed))
    (∫⁻ state, T (definition73RestrictFixedPhase d M state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d M,
        ∫⁻ output : Definition73LocalPhaseTimeOutput d,
          T (fixed, presentation.updateAllEdgePhaseTimeState (seed fixed) output)
          ∂definition73PhaseTimeRegularContactKernel d .O (epsilon, chart fixed)
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
  let actualAtom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations actualAtom
  let chart := fixedPairChart d hpath presentation fixed_shape
  let seedPair := fun phases : PhasePoint d × PhasePoint d =>
    definition73BottomSeed ((bottomPairChart d hpath presentation bottom_shape).symm phases)
  let test : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ := fun state =>
    T (chart.symm (presentation.incomingPhasePair state.1), state)
  have htest : Measurable test :=
    hT.comp ((chart.symm.measurable.comp
      (((measurable_pi_apply (presentation.bottomEdgeAtSlot 0)).comp measurable_fst).prodMk
        ((measurable_pi_apply (presentation.bottomEdgeAtSlot 1)).comp measurable_fst))).prodMk
      measurable_id)
  have fixedReader (state : Definition73AllEdgeRealAssociatedVariables d M) :
      definition73RestrictFixedPhase d M state.1 =
        chart.symm (state.1 (presentation.topEdgeAtSlot 0),
          state.1 (presentation.bottomEdgeAtSlot 1)) := by
    apply chart.injective
    rw [chart.apply_symm_apply]
    exact fixedPairChart_restrict d hpath presentation fixed_shape state.1
  have incomingAfter (phases : PhasePoint d × PhasePoint d)
      (output : Definition73LocalPhaseTimeOutput d) :
      presentation.incomingPhasePair
        (presentation.updateAllEdgePhaseTimeState (seedPair phases) output).1 = phases := by
    change (presentation.updateOutgoingAllEdgePhase (seedPair phases).1 output.1
        (presentation.bottomEdgeAtSlot 0),
      presentation.updateOutgoingAllEdgePhase (seedPair phases).1 output.1
        (presentation.bottomEdgeAtSlot 1)) = phases
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ _
        ((bottom_shape _).mpr (Or.inl rfl)),
      presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ _
        ((bottom_shape _).mpr (Or.inr rfl))]
    exact bottomPairChart_symm_incoming d hpath presentation bottom_shape phases
  let profile : PhasePoint d × PhasePoint d → ℝ≥0∞ := fun phases =>
    ∫⁻ output : Definition73LocalPhaseTimeOutput d,
      T (chart.symm phases, presentation.updateAllEdgePhaseTimeState (seedPair phases) output)
      ∂definition73PhaseTimeRegularContactKernel d .O (epsilon, phases)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have hprofile : Measurable profile := by
    let kernel := (definition73PhaseTimeRegularContactKernel d .O).comap
      (fun phases : PhasePoint d × PhasePoint d => (epsilon, phases))
      (measurable_const.prodMk measurable_id)
    letI := isSFiniteKernel_definition73PhaseTimeRegularContactKernel d .O
    letI : IsSFiniteKernel kernel := by dsimp [kernel]; infer_instance
    have hseed : Measurable seedPair :=
      measurable_definition73BottomSeed.comp
        (bottomPairChart d hpath presentation bottom_shape).symm.measurable
    have hupdate : Measurable (fun pair : (PhasePoint d × PhasePoint d) ×
        Definition73LocalPhaseTimeOutput d =>
        presentation.updateAllEdgePhaseTimeState (seedPair pair.1) pair.2) :=
      presentation.measurable_updateAllEdgePhaseTimeState.comp
        ((hseed.comp measurable_fst).prodMk measurable_snd)
    exact
      (hT.comp ((chart.symm.measurable.comp measurable_fst).prodMk hupdate)).lintegral_kernel_prod_right'
        (κ := kernel)
  change (∫⁻ state, T (definition73RestrictFixedPhase d M state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ fixed : Definition73FixedPhaseConfiguration d M,
      ∫⁻ output : Definition73LocalPhaseTimeOutput d,
        T (fixed, presentation.updateAllEdgePhaseTimeState (seedPair (chart fixed)) output)
        ∂definition73PhaseTimeRegularContactKernel d .O (epsilon, chart fixed)
      ∂(volume : Measure (Definition73FixedPhaseConfiguration d M))
  calc
    _ = ∫⁻ state, test state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      apply lintegral_congr_ae
      filter_upwards [ae_top_phase_eq_bottom_of_O schedule hpath presentations epsilon
        actualAtom hO] with state serial
      change T (definition73RestrictFixedPhase d M state.1, state) =
        T (chart.symm (state.1 (presentation.bottomEdgeAtSlot 0),
          state.1 (presentation.bottomEdgeAtSlot 1)), state)
      rw [fixedReader state, serial 0]
    _ = ∫⁻ first : PhasePoint d, ∫⁻ second : PhasePoint d,
        ∫⁻ output : Definition73LocalPhaseTimeOutput d,
          test (presentation.updateAllEdgePhaseTimeState (seedPair (first, second)) output)
          ∂definition73PhaseTimeRegularContactKernel d .O (epsilon, (first, second))
        ∂volume ∂volume := by
      simpa only [hO] using lintegral_scheduledRegularJointMeasure_eq_local
        schedule hpath presentations one bottom_shape epsilon htest
    _ = ∫⁻ first : PhasePoint d, ∫⁻ second : PhasePoint d, profile (first, second)
        ∂volume ∂volume := by
      apply lintegral_congr
      intro first
      apply lintegral_congr
      intro second
      apply lintegral_congr
      intro output
      change T (chart.symm (presentation.incomingPhasePair
          (presentation.updateAllEdgePhaseTimeState (seedPair (first, second)) output).1),
        presentation.updateAllEdgePhaseTimeState (seedPair (first, second)) output) = _
      rw [incomingAfter]
    _ = ∫⁻ phases : PhasePoint d × PhasePoint d, profile phases
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
      (lintegral_prod _ hprofile.aemeasurable).symm
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d M, profile (chart fixed) ∂volume :=
      MeasurePreserving.lintegral_map_equiv profile chart
        (measurePreserving_fixedPairChart d hpath presentation fixed_shape)
    _ = _ := by
      apply lintegral_congr
      intro fixed
      dsimp only [profile]
      rw [chart.symm_apply_apply]

end

end Boltzmann.Molecule.ActualOneAtomMixedOFixedSource
