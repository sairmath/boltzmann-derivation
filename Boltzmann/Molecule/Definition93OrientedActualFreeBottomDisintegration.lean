module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomFixedEnds
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Native fixed-bottom disintegration of the actual free output

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The existing actual free-output fixed-end classification proves that its
fixed-bottom carrier has exactly one element, the literal transported
F.bottom0. Its bottom incidence is proved from that actual nonempty fixed
end and its actual bottom port. No no-empty, exhaustive-two-atom, bond,
cardinality or bottom-shape hypothesis is added. Empty spectators remain
in the complementary source variables.

The already constructed retainedFixedBottomKernel then disintegrates the
actual free scheduled joint source against ONE native PhasePoint volume,
with coefficient one. The supplied tuple is the constant tuple on the
proved singleton, not a substituted source. The arbitrary measurable Q,
all raw coordinates, signed clocks, real epsilon and actual schedule remain.
This is not a disintegration of the original mixed-fixed source, nor an
unrestricted Delta or general cutting identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFreeBottomDisintegration

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OrientedTwoAtomFixedEnds
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The actual free fixed-bottom carrier is a singleton at the literal
transported first bottom slot. Additional empty edges are not removed;
their edge form excludes them from this fixed carrier. -/
theorem free_fixedBottom_singleton
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations freeAtom
    ∃ first : FixedBottomEdge (generalCutOutputData data wellFormed {F} true).incidence,
      first.val.val = presentation.bottomEdgeAtSlot 0 ∧
        ∀ edge : FixedBottomEdge (generalCutOutputData data wellFormed {F} true).incidence,
          edge = first := by
  let N := (generalCutOutputData data wellFormed {F} true).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
  let presentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations freeAtom
  have shape (edge : N.Edge) : edge ∈ N.fixedEndEdges ↔
      edge = presentation.bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different presentations other
      fixed_shape freeAtom edge
  have fixed : presentation.bottomEdgeAtSlot 0 ∈ N.fixedEndEdges := (shape _).mpr rfl
  have form : N.edgeForm (presentation.bottomEdgeAtSlot 0) = .nonemptyEnd .fixed :=
    (N.mem_fixedEndEdges _).mp fixed
  have bottom : N.IsBottomEnd (presentation.bottomEdgeAtSlot 0) := by
    apply (N.isBottomEnd_iff _).mpr
    refine ⟨(N.mem_endEdges _).mpr (Or.inr (Or.inl form)), Or.inr ?_⟩
    refine ⟨presentation.bottomPortAtSlot 0, ?_, ?_⟩
    · exact (N.mem_portsOfEdge _ _).mpr rfl
    · exact ((N.mem_bottomPortsAt freeAtom _).mp (presentation.bottomPortAtSlot_mem 0)).2
  let first : FixedBottomEdge N := ⟨⟨presentation.bottomEdgeAtSlot 0, bottom⟩, fixed⟩
  refine ⟨first, rfl, ?_⟩
  intro edge
  apply Subtype.ext
  apply Subtype.ext
  exact (shape edge.val.val).mp edge.property

/-- The ACTUAL free scheduled source is native first-phase volume followed
by its existing retained fixed-bottom kernel, with the unique fixed-bottom
tuple supplied literally. Every other original source coordinate remains
inside that kernel; no normalized or independent replacement is used. -/
theorem lintegral_actualFreeJoint_eq_phase_retainedFixedBottom
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (freeSchedule : (generalCutOutputData data wellFormed {F} true).incidence.Definition73AtomLinearization)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    (∫⁻ state, Q state
      ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ state, Q state
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => phase)
        ∂volume := by
  let N := (generalCutOutputData data wellFormed {F} true).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  obtain ⟨first, _read, only⟩ := free_fixedBottom_singleton data wellFormed F G different
    presentations other fixed_shape
  letI : Unique (FixedBottomEdge N) := { default := first, uniq := only }
  let chart := MeasurableEquiv.piUnique (fun _ : FixedBottomEdge N => PhasePoint d)
  have chartVolume : MeasurePreserving chart
      (volume : Measure (FixedBottomPhase d N)) (volume : Measure (PhasePoint d)) :=
    volume_preserving_piUnique (fun _ : FixedBottomEdge N => PhasePoint d)
  have inverse (phase : PhasePoint d) : chart.symm phase = (fun _ => phase) := by
    funext edge
    cases Unique.eq_default edge
    rfl
  change (∫⁻ state, Q state
      ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon) =
    ∫⁻ phase : PhasePoint d, ∫⁻ state, Q state
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => phase) ∂volume
  calc
    _ = ∫⁻ fixed : FixedBottomPhase d N, ∫⁻ state, Q state
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon fixed ∂volume :=
      lintegral_joint_eq_retainedFixedBottom freeSchedule freePresentations epsilon hQ
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ state, Q state
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (chart.symm phase)
        ∂volume :=
      MeasurePreserving.lintegral_map_equiv
        (fun fixed : FixedBottomPhase d N => ∫⁻ state, Q state
          ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon fixed)
        chart.symm (chartVolume.symm chart)
    _ = _ := lintegral_congr fun phase => by rw [inverse]

end

end Boltzmann.Molecule.OrientedActualFreeBottomDisintegration
