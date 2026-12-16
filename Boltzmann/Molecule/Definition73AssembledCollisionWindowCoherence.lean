module

public import Boltzmann.Molecule.Definition73AssembledClosedCollisionOccurrences
public import Boltzmann.Molecule.Definition73AssembledChronologicalCollisionAtoms

/-!
# Exact coherence of closed, strict and chronological original C-atom readers

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, Footnote 6, Definition 7.3 and Remark 7.4(1),
printed pages 27--30 and 64--67.

The closed and strict occurrence equivalences must select the SAME
original C-atom when both apply. This is derived from their literal
time readers and the original complete atom-time injectivity, not
supplied as an alignment. The actual sorted index consequently selects
that same atom through either route. The inverse square also commutes
after the strict inequality is weakened to the closed inequality.

Only the extra strict-window proof is forgotten. Query-time collisions
are not removed from the closed carrier, and the two full carriers are
not identified. No new event enumeration, arbitrary equal-cardinality
map, governing certificate, layer convention, measurability or terminal
outgoing-germ equality is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
variable (presentations : M.Definition73AtomBranchPresentationFamily)
variable {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d M)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
variable (hinjective : Function.Injective state.2) (query : ℝ≥0)

/-- Reading an actual strict event through the closed or strict bridge
returns the identical original C-atom, not just the same physical pair. -/
theorem definition73AssembledClosedCollisionOccurrenceEquiv_eq_strict
    (event : {event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
        event.time < query}) :
    ((hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query) event.1).1 =
      ((hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
        hepsilon state hregular horder hinjective query) event).1 := by
  apply Subtype.ext
  apply hinjective
  exact (hpath.definition73AssembledClosedCollisionOccurrenceEquiv_time
    labels presentations hepsilon state hregular horder hinjective query event.1).trans
      (hpath.definition73AssembledStrictCollisionOccurrenceEquiv_time
        labels presentations hepsilon state hregular horder hinjective query event).symm

/-- The inverse routes produce the identical actual closed occurrence,
after forgetting only the strict-window proof on its original C-atom. -/
theorem definition73AssembledClosedCollisionOccurrenceEquiv_symm_eq_strict
    (atom : {atom : M.CollisionAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)}) :
    (hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query).symm
        ⟨atom.1, atom.2.1, atom.2.2.le⟩ =
      ((hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
        hepsilon state hregular horder hinjective query).symm atom).1 := by
  apply Subtype.ext
  rfl

/-- At the SAME actual increasing event index, the closed occurrence
reader recovers the original C-atom already selected by the chronological
equivalence. No reindexing or particle-pair-only identification is used. -/
theorem definition73AssembledClosedCollisionOccurrenceEquiv_eq_chronological
    (index : Fin (hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionCount) :
    ((hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query)
        ((hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
          labels presentations hepsilon state hregular horder hinjective query
          ).strictPastCollisionOccurrenceEquiv index).1).1 =
      ((hpath.definition73AssembledChronologicalCollisionAtomEquiv labels presentations
        hepsilon state hregular horder hinjective query) index).1 := by
  exact hpath.definition73AssembledClosedCollisionOccurrenceEquiv_eq_strict
    labels presentations hepsilon state hregular horder hinjective query
    ((hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query
      ).strictPastCollisionOccurrenceEquiv index)

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
