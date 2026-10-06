module

public import Boltzmann.Molecule.Definition73AllODeletionStateTransport

/-!
# Complete all-O deletion preserves the actual assembled trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.11 and 3.17,
equations (7.3)--(7.4) and Remark 7.4(1), printed pages 27--31 and
64--65. Iterate the genuine one-step surgery bridge along the actual
finite AllODeletion, including its zero-step C-molecule constructor.

Intermediate regularity is proved for a presentation family constructed
from the actual intermediate well-formed molecule. Strict parent order
is also derived. No target family existence, target regularity, phase
alignment or choice of matching trajectories is supplied. The target
uses the EXISTING AllODeletion normalized-label transport. Its exact
composition with the one-step transport and the finite-count casts is
proved before composing the two actual trajectory equalities.

Every original line remains, including empty terminal lines. Arbitrary
real atom times, all dimensions and real diameters are retained. Time
injectivity, nonnegative clocks, fullness and positive diameter are not
needed for this theorem on an actual certified deletion. It does not
construct such a deletion for sources with unsupported fixed-end sites,
or identify prescribed dynamics, exceptional sets, singular measures,
shortened Footnote 6 layers, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical
open scoped NNReal

noncomputable section

variable {source middle target : MoleculeData} {d : ℕ}

/-- Existing all-O normalized labels compose exactly with the actual
one-step label transport, not merely up to a supplied matching predicate. -/
theorem transportNormalizedLineLabeling_step
    (first : ODeletion source middle) (rest : AllODeletion middle target)
    (labels : NormalizedLineLabeling source.incidence) :
    (AllODeletion.step first rest).transportNormalizedLineLabeling labels =
      rest.transportNormalizedLineLabeling
        (first.definition73TransportNormalizedLineLabeling labels) := by
  apply Equiv.ext
  intro line
  apply Fin.ext
  rfl

/-- The two literal finite particle-count casts compose to the count cast
of the actual complete deletion; the original numerical index is unchanged. -/
theorem finCongr_lineCount_eq_step
    (first : ODeletion source middle) (rest : AllODeletion middle target)
    (particle : Fin source.incidence.lineCount) :
    finCongr rest.lineCount_eq (finCongr first.lineCount_eq particle) =
      finCongr (AllODeletion.step first rest).lineCount_eq particle := by
  apply Fin.ext
  rfl

/-- Every genuine complete O-deletion preserves the entire actual assembled
trajectory on original physical particle indices. Intermediate regularity
and order are derived from the original state, not assumed along the chain. -/
theorem definition73AssembledTrajectory_eq
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent) :
    (fun query particle ↦
      deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
        (deletion.transportNormalizedLineLabeling labels)
        (deletion.definition73RealAssociatedStateTransport state).1
        (deletion.definition73RealAssociatedStateTransport state).2
        query (finCongr deletion.lineCount_eq particle)) =
      deletion.source_wellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels state.1 state.2 := by
  induction deletion with
  | done data wellFormed isC =>
      rfl
  | step first rest ih =>
      let intermediatePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have intermediateRegular : ∀ atom,
          first.definition73RealAssociatedStateTransport state ∈
            (intermediatePresentations atom).definition73RegularContactStateSet epsilon :=
        first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
          presentations intermediatePresentations epsilon state hregular
      have tailEquality := ih (first.definition73TransportNormalizedLineLabeling labels)
        intermediatePresentations (first.definition73RealAssociatedStateTransport state)
        intermediateRegular (first.strictParentOrder_atomEquiv_symm state.2 horder)
      have headEquality := first.definition73AssembledTrajectory_eq
        labels presentations epsilon state hregular horder
      funext query particle
      have tailReader := congrFun (congrFun tailEquality query)
        (finCongr first.lineCount_eq particle)
      have headReader := congrFun (congrFun headEquality query) particle
      rw [← transportNormalizedLineLabeling_step first rest labels,
        finCongr_lineCount_eq_step first rest particle] at tailReader
      exact tailReader.trans headReader

end

end Boltzmann.Molecule.AllODeletion
