module

public import Boltzmann.Molecule.Definition73LocalVectorDelta
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate
public import Boltzmann.Molecule.Definition73AtomLinearization

/-!
# Fixed-clock vector-Dirac updates on the original shared-edge state


At each original signed atom time, the local four-vector-Dirac kernel is
pushed through the existing literal shared-edge update. Its fiber is exactly
the Dirac measure at that update, hence has mass one for every real epsilon
and every dimension. The C normal is the existing phase-dependent expression;
no externally fixed normal, radial constraint or unit-normal premise is used.

An O step writes its incoming ordered phase pair. Excluding self-parenthood
ensures that this same update leaves that incoming pair unchanged. Subsequent
scheduled writes preserve both readers, so an established O-copy equality is
preserved pointwise and almost everywhere. No regular-contact support theorem
or ambient-to-singular almost-everywhere transfer enters these proofs.

All original edges and fixed flags remain in the raw state carrier. This
construction does not assert preservation of arbitrary fixed-top values,
identify the paper's full scalar/radial distribution, or supply a source
identity for arbitrary associated-variable tests.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedClockVectorAtomKernel

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The original local serial output is written at the prescribed signed
clock, using the current shared incoming phases. -/
def fixedClockVectorUpdate
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (presentations atom).updateAllEdgePhaseTimeState state
    (definition73SerialOutput (M.atomKind atom) epsilon
      (times atom, (presentations atom).incomingPhasePair state.1), times atom)

/-- The clock tuple and old state vary jointly; epsilon is any fixed real. -/
theorem measurable_fixedClockVectorUpdate_clock_state
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (atom : M.Atom) :
    Measurable (fun input : (M.Atom → ℝ) ×
        Definition73AllEdgeRealAssociatedVariables d M =>
      fixedClockVectorUpdate presentations epsilon input.1 atom input.2) := by
  have clock : Measurable (fun input : (M.Atom → ℝ) ×
      Definition73AllEdgeRealAssociatedVariables d M => input.1 atom) :=
    (measurable_pi_apply atom).comp measurable_fst
  have incoming : Measurable (fun input : (M.Atom → ℝ) ×
      Definition73AllEdgeRealAssociatedVariables d M =>
      (presentations atom).incomingPhasePair input.2.1) :=
    (presentations atom).measurable_incomingPhasePair.comp
      (measurable_fst.comp measurable_snd)
  exact (presentations atom).measurable_updateAllEdgePhaseTimeState.comp
    (measurable_snd.prodMk
      (((continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
        (clock.prodMk incoming)).prodMk clock))

theorem measurable_fixedClockVectorUpdate
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom) :
    Measurable (fixedClockVectorUpdate (d := d) presentations epsilon times atom) :=
  (measurable_fixedClockVectorUpdate_clock_state presentations epsilon atom).comp
    (measurable_const.prodMk measurable_id)

/-- The fixed-clock vector-only step; its exact local-fiber formula below
identifies it with the existing four-vector-Dirac kernel after the update. -/
def fixedClockVectorAtomKernel
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d M)
      (Definition73AllEdgeRealAssociatedVariables d M) :=
  Kernel.deterministic (fixedClockVectorUpdate presentations epsilon times atom)
    (measurable_fixedClockVectorUpdate presentations epsilon times atom)

theorem fixedClockVectorAtomKernel_eq_deterministic
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom) :
    fixedClockVectorAtomKernel (d := d) presentations epsilon times atom =
      Kernel.deterministic (fixedClockVectorUpdate presentations epsilon times atom)
        (measurable_fixedClockVectorUpdate presentations epsilon times atom) := rfl

theorem fixedClockVectorAtomKernel_apply
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedClockVectorAtomKernel presentations epsilon times atom state =
      Measure.dirac (fixedClockVectorUpdate presentations epsilon times atom state) := rfl

/-- Exact local vector-Dirac pushforward, not a replacement of a regular
contact fiber or a product of independent atom measures. -/
theorem fixedClockVectorAtomKernel_eq_map_local
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedClockVectorAtomKernel presentations epsilon times atom state =
      (definition73VectorDiracKernel (M.atomKind atom) epsilon
        (times atom, (presentations atom).incomingPhasePair state.1)).map
          (fun output => (presentations atom).updateAllEdgePhaseTimeState
            state (output, times atom)) := by
  have measurableUpdate : Measurable (fun output : PhasePoint d × PhasePoint d =>
      (presentations atom).updateAllEdgePhaseTimeState state (output, times atom)) :=
    (presentations atom).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact (Measure.map_dirac' measurableUpdate _).symm

/-- Markov normalization also supplies the usual finite and s-finite kernel
instances; it is independent of epsilon, clocks and the old state. -/
instance isMarkovKernel_fixedClockVectorAtomKernel
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom) :
    IsMarkovKernel (fixedClockVectorAtomKernel (d := d) presentations epsilon times atom) := by
  unfold fixedClockVectorAtomKernel
  infer_instance

theorem fixedClockVectorAtomKernel_univ
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    fixedClockVectorAtomKernel presentations epsilon times atom state Set.univ = 1 := by
  rw [fixedClockVectorAtomKernel_apply]
  exact Measure.dirac_apply_of_mem (Set.mem_univ _)

/-- The same updated state has equal ordered O pairs; the incoming pair is
protected by the exact no-self-parent condition. -/
theorem fixedClockVectorUpdate_self_overlapCopies
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom)
    (hO : M.atomKind atom = .O) (noSelf : ¬ M.Parent atom atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (presentations atom).outgoingPhasePair
        (fixedClockVectorUpdate presentations epsilon times atom state).1 =
      (presentations atom).incomingPhasePair
        (fixedClockVectorUpdate presentations epsilon times atom state).1 := by
  unfold fixedClockVectorUpdate
  rw [(presentations atom).updateAllEdgePhaseTimeState_outgoingPhasePair hpath,
    RawIncidence.definition73IncomingPhasePair_updateState_of_not_parent
      hpath presentations noSelf]
  simp only [hO, definition73SerialOutput]

/-- A later scheduled update preserves an earlier pair-copy equality for
every possible local output, including C writers. -/
theorem fixedClockVectorUpdate_overlapCopies_of_index_lt
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {reader writer : M.Atom}
    (horder : schedule.indexOf reader < schedule.indexOf writer)
    (epsilon : ℝ) (times : M.Atom → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (copies : (presentations reader).outgoingPhasePair state.1 =
      (presentations reader).incomingPhasePair state.1) :
    (presentations reader).outgoingPhasePair
        (fixedClockVectorUpdate presentations epsilon times writer state).1 =
      (presentations reader).incomingPhasePair
        (fixedClockVectorUpdate presentations epsilon times writer state).1 := by
  have distinct : writer ≠ reader := by
    intro same
    subst writer
    exact (lt_irrefl _) horder
  have noParent : ¬ M.Parent reader writer := by
    intro parent
    exact (lt_asymm horder) (schedule.indexOf_lt_of_parent parent)
  let output := (definition73SerialOutput (M.atomKind writer) epsilon
    (times writer, (presentations writer).incomingPhasePair state.1), times writer)
  have incoming := RawIncidence.definition73IncomingPhasePair_updateState_of_not_parent
    hpath presentations noParent state output
  have outgoing := congrArg Prod.fst
    (RawIncidence.definition73KernelOutputCoordinates_updateState_of_ne
      hpath presentations distinct state output)
  exact outgoing.trans (copies.trans incoming.symm)

theorem ae_fixedClockVectorAtomKernel_self_overlapCopies
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (times : M.Atom → ℝ) (atom : M.Atom)
    (hO : M.atomKind atom = .O)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    ∀ᵐ final ∂fixedClockVectorAtomKernel presentations epsilon times atom state,
      (presentations atom).outgoingPhasePair final.1 =
        (presentations atom).incomingPhasePair final.1 := by
  rw [fixedClockVectorAtomKernel_apply, ae_dirac_eq]
  exact fixedClockVectorUpdate_self_overlapCopies hpath presentations epsilon times atom hO
    (fun parent => (lt_irrefl _) (schedule.indexOf_lt_of_parent parent)) state

theorem ae_fixedClockVectorAtomKernel_overlapCopies_of_index_lt
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {reader writer : M.Atom}
    (horder : schedule.indexOf reader < schedule.indexOf writer)
    (epsilon : ℝ) (times : M.Atom → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (copies : (presentations reader).outgoingPhasePair state.1 =
      (presentations reader).incomingPhasePair state.1) :
    ∀ᵐ final ∂fixedClockVectorAtomKernel presentations epsilon times writer state,
      (presentations reader).outgoingPhasePair final.1 =
        (presentations reader).incomingPhasePair final.1 := by
  rw [fixedClockVectorAtomKernel_apply, ae_dirac_eq]
  exact fixedClockVectorUpdate_overlapCopies_of_index_lt
    schedule hpath presentations horder epsilon times state copies

end

end Boltzmann.Molecule.FixedClockVectorAtomKernel
