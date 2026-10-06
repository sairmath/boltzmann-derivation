module

public import Boltzmann.Molecule.Definition73PrintedHistoryResidual
public import Boltzmann.Molecule.Definition73CausalHistoryIncoming

/-!
# Exact coordinate slices of the actual printed-history map

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and Proposition 7.5's descendant-first local construction, printed pages
64--67. The actual inverse-chart incoming pair of an atom reads only bottom
phases and strictly earlier outgoing phase slots. Consequently replacing
the complete phase-pair/time output of that atom, or any later atom, leaves
its genuine incoming reader unchanged.

With the bottom datum fixed, the current atom's complete coordinate slice
of the global printed map is exactly the existing fixed-incoming local
phase-and-radius map. Every strictly later coordinate slice of that row is
constant. These are equalities for all replacement phase pairs and real
times, not only replacements lying in the strict incoming stratum.

The causal premise is discharged by the actual C780 prefix reader bridge;
no unchanged-reader, derivative-block, strictness, positive-diameter or
positive-dimension hypothesis is added. The bottom datum includes every
actual bottom end, and the original atom kind and serial ordering remain
unchanged. Derivative values, triangular determinants, measure transport,
and the global associated Delta product are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Replacing any later-or-current complete atom output preserves the
actual current incoming reader. Equality of its literal earlier prefix
is derived from the actual schedule rather than assumed. -/
theorem incomingPhasePair_history_update_eq_of_indexOf_le
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) (current later : M.Atom)
    (hle : schedule.indexOf current ≤ schedule.indexOf later)
    (replacement : Definition73LocalPhaseTimeOutput d) :
    (presentations current).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, Function.update outputs later replacement)).1 =
      (presentations current).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)).1 := by
  let index := schedule.indexOf current
  have hleValues : (schedule.indexOf current).val ≤ (schedule.indexOf later).val := hle
  have hprefix :
      schedule.definition73CausalHistoryPrefixProjection index
          (bottom, Function.update outputs later replacement) =
        schedule.definition73CausalHistoryPrefixProjection index (bottom, outputs) := by
    apply Prod.ext
    · rfl
    · funext earlier
      have hne : schedule.atomAt
          ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩ ≠ later := by
        intro heq
        have hbefore :
            (schedule.indexOf (schedule.atomAt
              ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩)).val < index.val := by
          simpa only [schedule.indexOf_atomAt] using earlier.isLt
        rw [heq] at hbefore
        exact (not_lt_of_ge hleValues) hbefore
      change (Function.update outputs later replacement
          (schedule.atomAt ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩)).1 = _
      rw [Function.update_of_ne hne]
      rfl
  have hreader (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
      (presentations current).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1 =
        schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
          (schedule.definition73CausalHistoryPrefixProjection index history) := by
    have h := schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
      hpath presentations index history
    have hatom : schedule.atomAt index = current := schedule.atomAt_indexOf current
    rw [hatom] at h
    exact h
  rw [hreader, hreader, hprefix]

/-- The full current-coordinate slice of the global residual is the exact
local printed phase-and-radius map at the actual unchanged incoming pair.
The replacement output is unrestricted, including its real time. -/
theorem definition73PrintedHistoryResidual_update_self
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) (atom : M.Atom) :
    (fun replacement : Definition73LocalPhaseTimeOutput d ↦
      (definition73PrintedHistoryResidual hpath presentations epsilon
        (bottom, Function.update outputs atom replacement)).2 atom) =
      definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
        ((presentations atom).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs)).1) := by
  funext replacement
  simp only [definition73PrintedHistoryResidual]
  rw [schedule.incomingPhasePair_history_update_eq_of_indexOf_le
    hpath presentations bottom outputs atom atom le_rfl replacement,
    Function.update_self]

/-- A strictly later complete output coordinate has no effect on the
current row of the actual global printed residual. The equality is between
whole replacement functions, not merely their values at one history. -/
theorem definition73PrintedHistoryResidual_update_of_indexOf_lt
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) (current later : M.Atom)
    (hlt : schedule.indexOf current < schedule.indexOf later) :
    (fun replacement : Definition73LocalPhaseTimeOutput d ↦
      (definition73PrintedHistoryResidual hpath presentations epsilon
        (bottom, Function.update outputs later replacement)).2 current) =
      (fun _ : Definition73LocalPhaseTimeOutput d ↦
        (definition73PrintedHistoryResidual hpath presentations epsilon
          (bottom, outputs)).2 current) := by
  funext replacement
  have hne : current ≠ later := fun heq ↦
    (ne_of_lt hlt) (congrArg schedule.indexOf heq)
  simp only [definition73PrintedHistoryResidual]
  rw [schedule.incomingPhasePair_history_update_eq_of_indexOf_le
    hpath presentations bottom outputs current later hlt.le replacement,
    Function.update_of_ne hne]

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
