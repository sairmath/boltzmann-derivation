module

public import Boltzmann.Molecule.ActualEmptyFixedOutputEquiv
public import Boltzmann.Molecule.FixedTopIsoVolume
public import Boltzmann.Molecule.Definition814TerminalCutTopCoordinates

/-!
# Actual empty-cut state and current fixed-top readback

The actual empty-cut fixed raw state is the exact incidence reindexing of
the supplied original raw state.  No contact, regularity, source-measure or
kernel premise is used.  Every edge is covered by a true incident port,
using the actual no-empty hypothesis and derived nonempty-edge arity.

The empty selection affects no original segment.  Consequently its actual
fixed-top parameter reader is independent of every supplied free raw state.
The current copied boundary is exactly the fixed-top coordinate equivalence
of the SAME incidence isomorphism, for every supplied original fixed tuple.
No mass normalization or retained-source identity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyFixedReadback

open Classical
open RawIncidence.OvSegment
open AffectedSegmentPorts GeneralCutPhaseReader GeneralCutOriginalFactors GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree
open ActualEmptyFixedOutputEquiv FixedTopIsoVolume RetainedFixedTopDisintegration
open TerminalCutTopCoordinates

noncomputable section

private theorem no_affected_empty {M : RawIncidence}
    (path : M.LinePathWellFormed) (edgeClass : AffectedOriginalClass path ∅) : False := by
  obtain ⟨atom, _, selected⟩ := edgeClass.property.1
  exact Finset.notMem_empty atom selected

private theorem empty_diagonal {M : RawIncidence}
    (path : M.LinePathWellFormed) {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d M) :
    OriginalAffectedBondDiagonal path ∅ d phases := by
  intro edgeClass
  exact False.elim (no_affected_empty path edgeClass)

private theorem inverse_phase {M N : RawIncidence} (iso : RawIncidenceIso M N)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d N) (edge : M.Edge) :
    (iso.symm.definition73RealStateMeasurableEquiv d state).1 edge =
      state.1 (iso.edgeEquiv edge) := by
  have transported := iso.symm.definition73RealStateMeasurableEquiv_phase state (iso.edgeEquiv edge)
  change (iso.symm.definition73RealStateMeasurableEquiv d state).1
    (iso.edgeEquiv.symm (iso.edgeEquiv edge)) = _ at transported
  rwa [Equiv.symm_apply_apply] at transported

private theorem inverse_time {M N : RawIncidence} (iso : RawIncidenceIso M N)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d N) (atom : M.Atom) :
    (iso.symm.definition73RealStateMeasurableEquiv d state).2 atom =
      state.2 (iso.atomEquiv atom) := by
  have transported := iso.symm.definition73RealStateMeasurableEquiv_time state (iso.atomEquiv atom)
  change (iso.symm.definition73RealStateMeasurableEquiv d state).2
    (iso.atomEquiv.symm (iso.atomEquiv atom)) = _ at transported
  rwa [Equiv.symm_apply_apply] at transported

private theorem empty_fixed_phase_port
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (port : (generalCutOutputData data wf ∅ false).incidence.Port) :
    (generalCutOutputState data wf ∅ false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)).1
        ((generalCutOutputData data wf ∅ false).incidence.portEdge port) =
      state.1 ((emptyFixedIso data wf noEmpty).edgeEquiv
        ((generalCutOutputData data wf ∅ false).incidence.portEdge port)) := by
  let restriction := generalCutOutputRealization data wf ∅ false
  have retainedEdge : restriction.edgeEquiv.symm
      ((generalCutOutputData data wf ∅ false).incidence.portEdge port) =
        (restriction.portEquiv.symm port).edge := by
    apply restriction.edgeEquiv.injective
    rw [Equiv.apply_symm_apply, ← restriction.portEdge_map, Equiv.apply_symm_apply]
  have decoded : (generalCutOutputEdgeEquiv data wf ∅ false
      ((generalCutOutputData data wf ∅ false).incidence.portEdge port)).val =
        (generalCutData data wf ∅).incidence.portEdge
          (restriction.portEquiv.symm port).val := congrArg Subtype.val retainedEdge
  rw [generalCutOutputState_phase, decoded]
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic ∅ d state.1
    ((generalCutData data wf ∅).incidence.portEdge (restriction.portEquiv.symm port).val) = _
  exact (generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic ∅ d state.1
    (empty_diagonal wf.linePathWellFormed state.1) (restriction.portEquiv.symm port).val).trans
      (congrArg state.1 ((emptyFixedIso data wf noEmpty).portEdge_map port))

/-- The SAME literal actual cut-state reader is precisely inverse incidence
renaming, for every original raw assignment and every dimension. -/
theorem emptyFixed_actualState
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    generalCutOutputState data wf ∅ false
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state) =
      (emptyFixedIso data wf noEmpty).symm.definition73RealStateMeasurableEquiv d state := by
  apply Prod.ext
  · funext edge
    have ports : ((generalCutOutputData data wf ∅ false).incidence.portsOfEdge edge).Nonempty := by
      apply Finset.card_pos.mp
      cases form : (generalCutOutputData data wf ∅ false).incidence.edgeForm edge with
      | bond =>
          rw [(generalCutOutputData_wellFormed data wf ∅ false).bondsHaveTwoPorts edge form]
          exact Nat.zero_lt_succ 1
      | nonemptyEnd status =>
          rw [(generalCutOutputData_wellFormed data wf ∅ false).nonemptyEndsHaveOnePort edge status form]
          exact Nat.zero_lt_one
      | emptyEnd =>
          exact False.elim (noEmpty ((emptyFixedIso data wf noEmpty).edgeEquiv edge)
            ((emptyFixedIso data wf noEmpty).edgeForm_map edge |>.trans form))
    obtain ⟨port, member⟩ := ports
    have incident := ((generalCutOutputData data wf ∅ false).incidence.mem_portsOfEdge
      edge port).mp member
    rw [← incident, inverse_phase]
    exact empty_fixed_phase_port data wf noEmpty state port
  · funext atom
    rw [generalCutOutputState_time, inverse_time, emptyFixedIso_atom]
    rfl

private theorem empty_boundary_independent
    (data : MoleculeData) (wf : data.WellFormed)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    {d : ℕ} (fixed : FixedTopPhase d data.incidence)
    (first second : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence) :
    outputFixedTopFromFreeState data wf ∅ false fixedAreTop fixed first =
      outputFixedTopFromFreeState data wf ∅ false fixedAreTop fixed second := by
  funext edge
  unfold outputFixedTopFromFreeState outputFixedTopFromFree generalCutFixedPhaseFromFree
  cases decoded : generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic ∅
      (outputFixedTopWholeEdge data wf ∅ false edge) with
  | inl original => rfl
  | inr block => exact False.elim (no_affected_empty wf.linePathWellFormed block.1)

private theorem fixedTopReader_transport {M N : RawIncidence}
    (iso : RawIncidenceIso M N) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedTopReader (iso.definition73RealStateMeasurableEquiv d state) =
      fixedPhaseEquiv iso d (fixedTopReader state) := by
  funext edge
  obtain ⟨original, rfl⟩ := (fixedEdgeEquiv iso).surjective edge
  change (iso.definition73RealStateMeasurableEquiv d state).1 (iso.edgeEquiv original.1.1) =
    (MeasurableEquiv.piCongrLeft (fun _ : FixedTopEdge N => PhasePoint d)
      (fixedEdgeEquiv iso) (fixedTopReader state)) (fixedEdgeEquiv iso original)
  rw [iso.definition73RealStateMeasurableEquiv_phase,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private def fixedTopSeed {M : RawIncidence} {d : ℕ}
    (fixed : FixedTopPhase d M) : Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge => if h : M.IsTopEnd edge ∧ edge ∈ M.fixedEndEdges then
    fixed ⟨⟨edge, h.1⟩, h.2⟩ else 0, fun _ => 0)

private theorem fixedTopSeed_reader {M : RawIncidence} {d : ℕ}
    (fixed : FixedTopPhase d M) : fixedTopReader (fixedTopSeed fixed) = fixed := by
  funext edge
  change (if h : M.IsTopEnd edge.1.1 ∧ edge.1.1 ∈ M.fixedEndEdges then
    fixed ⟨⟨edge.1.1, h.1⟩, h.2⟩ else 0) = fixed edge
  rw [dite_eq_left ⟨edge.1.property, edge.property⟩]

/-- At every supplied original fixed tuple and every supplied actual free
raw state, the literal current copied boundary is exactly the fixed-top
reindexing induced by the SAME actual empty-cut incidence isomorphism. -/
theorem emptyFixed_currentBoundary
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    {d : ℕ} (fixed : FixedTopPhase d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf ∅ true).incidence) :
    outputFixedTopFromFreeState data wf ∅ false fixedAreTop fixed free =
      fixedPhaseEquiv (emptyFixedIso data wf noEmpty).symm d fixed := by
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence := fixedTopSeed fixed
  let actualFree := generalCutOutputState data wf ∅ true
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)
  have supplied : fixedTopReader state = fixed := fixedTopSeed_reader fixed
  calc
    outputFixedTopFromFreeState data wf ∅ false fixedAreTop fixed free =
        outputFixedTopFromFreeState data wf ∅ false fixedAreTop fixed actualFree :=
      empty_boundary_independent data wf fixedAreTop fixed free actualFree
    _ = fixedTopReader (generalCutOutputState data wf ∅ false
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic ∅ state)) := by
      rw [← supplied]
      exact outputFixedTopFromFreeState_source data wf ∅ false fixedAreTop state
    _ = fixedTopReader
        ((emptyFixedIso data wf noEmpty).symm.definition73RealStateMeasurableEquiv d state) := by
      rw [emptyFixed_actualState data wf noEmpty state]
    _ = fixedPhaseEquiv (emptyFixedIso data wf noEmpty).symm d fixed := by
      rw [fixedTopReader_transport, supplied]

end

end Boltzmann.Molecule.ActualEmptyFixedReadback
