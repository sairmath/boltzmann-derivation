module

public import Boltzmann.Molecule.Definition73AssembledStrictCollisionOccurrences
public import Boltzmann.HardSphere.CanonicalPhysicalCollisionWord

/-!
# The original C-atoms at the actual chronological word indices

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
including Footnote 6, Definition 7.3 and Remark 7.4(1), printed pages
27--30 and 64--67. This module keeps the original complete C/O state,
its normalized physical labels, and its literal actual strict event carrier.

Regularity is DERIVED from that state's existing contact equations,
strict parent order and injective real atom times. Compose the existing
sorted actual occurrence equivalence with the exact assembled C-atom
equivalence. Thus the same chronological index determines a unique
original C-atom, its literal real time, and its unordered physical pair.
The list readers use the existing canonical words at their original list
positions, not a new word or a cardinality-only matching.

Negative times and query-time events are excluded; zero-time events are
retained exactly when the query is positive. O-atoms are never collisions.
Repeated physical pairs retain distinct event and atom identities. No
orientation agreement with a branch presentation is asserted: the pair
readers deliberately take values in `Sym2`. No governing certificate,
supplied candidate regularity, oracle alignment, word-realization converse,
measurable event selection, or closed/strict endpoint identification occurs.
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

/-- The actual increasing event index is equivalent to the original
C-atoms with their exact real times in `[0,query)`. -/
def definition73AssembledChronologicalCollisionAtomEquiv :
    Fin (hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionCount ≃
      {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} :=
  (hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionOccurrenceEquiv.trans
    (hpath.definition73AssembledStrictCollisionOccurrenceEquiv
      labels presentations hepsilon state hregular horder hinjective query)

/-- At the SAME actual event index, the original C-atom time is exactly
the already sorted collision time, viewed as a real number. -/
theorem definition73AssembledChronologicalCollisionAtomEquiv_time
    (index : Fin (hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionCount) :
    state.2 ((hpath.definition73AssembledChronologicalCollisionAtomEquiv
      labels presentations hepsilon state hregular horder hinjective query) index).1.1 =
      ((hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
        labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionTime index : ℝ) := by
  exact hpath.definition73AssembledStrictCollisionOccurrenceEquiv_time
    labels presentations hepsilon state hregular horder hinjective query
    ((hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionOccurrenceEquiv index)

/-- The inverse index recovers the literal time of the supplied original
C-atom, without truncating or replacing its real time. -/
theorem definition73AssembledChronologicalCollisionAtomEquiv_symm_time
    (atom : {atom : M.CollisionAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)}) :
    ((hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionTime
          ((hpath.definition73AssembledChronologicalCollisionAtomEquiv
            labels presentations hepsilon state hregular horder hinjective query).symm atom) : ℝ) =
      state.2 atom.1.1 := by
  have timeEq := hpath.definition73AssembledChronologicalCollisionAtomEquiv_time
    labels presentations hepsilon state hregular horder hinjective query
    ((hpath.definition73AssembledChronologicalCollisionAtomEquiv
      labels presentations hepsilon state hregular horder hinjective query).symm atom)
  rw [Equiv.apply_symm_apply] at timeEq
  exact timeEq.symm

/-- The original real C-times are strictly increasing at these exact
actual chronological indices; injectivity is not merely a count bound. -/
theorem strictMono_definition73AssembledChronologicalCollisionAtomTime :
    StrictMono (fun index :
      Fin (hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
        labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionCount ↦
      state.2 ((hpath.definition73AssembledChronologicalCollisionAtomEquiv
        labels presentations hepsilon state hregular horder hinjective query) index).1.1) := by
  intro first second less
  dsimp only
  rw [hpath.definition73AssembledChronologicalCollisionAtomEquiv_time
      labels presentations hepsilon state hregular horder hinjective query first,
    hpath.definition73AssembledChronologicalCollisionAtomEquiv_time
      labels presentations hepsilon state hregular horder hinjective query second]
  exact (hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    labels presentations hepsilon state hregular horder hinjective query).strictMono_strictPastCollisionTime less

/-- The specified actual ordered collision pair and this original atom
have the SAME unordered physical endpoints. No orientation is imposed. -/
theorem definition73AssembledChronologicalCollisionAtomEquiv_orderedPair
    (index : Fin (hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionCount) :
    let regular := hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query
    let atom := (hpath.definition73AssembledChronologicalCollisionAtomEquiv
      labels presentations hepsilon state hregular horder hinjective query) index
    Sym2.mk (regular.strictPastCollisionOrderedPair index).1.1
      (regular.strictPastCollisionOrderedPair index).1.2 =
        Sym2.mk
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := by
  let regular := hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    labels presentations hepsilon state hregular horder hinjective query
  exact (regular.strictPastCollisionOrderedPair_particlePair index).symm.trans
    (hpath.definition73AssembledStrictCollisionOccurrenceEquiv_particlePair
      labels presentations hepsilon state hregular horder hinjective query
      (regular.strictPastCollisionOccurrenceEquiv index))

/-- A literal position in the existing physical ordered-pair list reads
the C-atom at that SAME position, transported only by the proved length. -/
theorem definition73AssembledChronologicalCollisionAtomEquiv_orderedPairs_get
    (index : Fin (hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query).strictPastCollisionOrderedPairs.length) :
    let regular := hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query
    let atom := (hpath.definition73AssembledChronologicalCollisionAtomEquiv
      labels presentations hepsilon state hregular horder hinjective query)
        (Fin.cast regular.strictPastCollisionOrderedPairs_length index)
    Sym2.mk (regular.strictPastCollisionOrderedPairs.get index).1.1
      (regular.strictPastCollisionOrderedPairs.get index).1.2 =
        Sym2.mk
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := by
  let regular := hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    labels presentations hepsilon state hregular horder hinjective query
  dsimp only
  rw [regular.strictPastCollisionOrderedPairs_get]
  exact hpath.definition73AssembledChronologicalCollisionAtomEquiv_orderedPair
    labels presentations hepsilon state hregular horder hinjective query
    (Fin.cast regular.strictPastCollisionOrderedPairs_length index)

/-- The SAME canonical line-word letter, mapped by the original labels,
has this atom's physical pair. Only an unordered equality is claimed. -/
theorem definition73AssembledChronologicalCollisionAtomEquiv_canonicalLineWord_get
    (index : Fin ((hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query).strictPastCanonicalCollisionLineWord labels).length) :
    let regular := hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon state hregular horder hinjective query
    let atom := (hpath.definition73AssembledChronologicalCollisionAtomEquiv
      labels presentations hepsilon state hregular horder hinjective query)
        (Fin.cast (regular.strictPastCanonicalCollisionLineWord_length labels) index)
    let letter := (regular.strictPastCanonicalCollisionLineWord labels).get index
    Sym2.map labels (Sym2.mk letter.1.1 letter.1.2) =
      Sym2.mk
        (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
        (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := by
  let regular := hpath.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    labels presentations hepsilon state hregular horder hinjective query
  dsimp only
  rw [regular.strictPastCanonicalCollisionLineWord_get labels,
    regular.strictPastCollisionLinePair_particlePair labels]
  exact hpath.definition73AssembledStrictCollisionOccurrenceEquiv_particlePair
    labels presentations hepsilon state hregular horder hinjective query
    (regular.strictPastCollisionOccurrenceEquiv
      (Fin.cast (regular.strictPastCanonicalCollisionLineWord_length labels) index))

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
