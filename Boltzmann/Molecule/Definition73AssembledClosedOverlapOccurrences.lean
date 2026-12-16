module

public import Boltzmann.Molecule.Definition73AssembledOverlap
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Original O-atoms embedded in actual closed overlap occurrences

Locked source: arXiv:2408.07818v3, Definitions 3.7(3), 3.8--3.9,
Definition 7.3 and Remark 7.4(1), printed pages 27--28 and 64--67.
The target is the EXISTING actual overlap-occurrence carrier, retaining
both its nonnegative time and its specified unordered physical pair.

An original O-atom whose real time belongs to `[0,query]` supplies its
genuine overlap in the complete assembled trajectory. Original regular
contact equations yield the pre-collisional geometry and unchanged serial
phases; actual assembled velocity continuity yields the overlap. The
embedding is injective by the original complete atom-time injectivity.
The exact time and normalized bottom-owner pair have literal readers.

Both atom kinds and all original lines remain in the state. Negative O
times are filtered, not clamped; zero and query-time overlaps are retained,
including at query zero. The query is arbitrary and no layer domain,
governing certificate, oracle, trajectory regularity packet or extra
phase/pair alignment is assumed.

An incidental overlap of another pair, or one not recorded by an original
O-atom, need not lie in this image. No surjectivity onto all overlaps,
closed-layer reduction or prescribed-dynamics identification is claimed.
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

/-- Each original O-atom in the closed real window gives its actual
overlap, with no assertion that all incidental overlaps are represented. -/
def definition73AssembledClosedOverlapOccurrenceEmbedding :
    {atom : M.OverlapAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)} ↪
      OverlapOccurrenceOn epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) query := by
  let overlapFor :
      {atom : M.OverlapAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)} →
        OverlapOccurrenceOn epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) query := by
    intro atom
    let first := labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst))
    let second := labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))
    refine ⟨((⟨state.2 atom.1.1, atom.2.1⟩ : ℝ≥0), Sym2.mk first second),
      ⟨zero_le, atom.2.2⟩, ?_⟩
    exact ⟨first, second, definition73ContactNormal epsilon
      (state.2 atom.1.1, (presentations atom.1.1).incomingPhasePair state.1), rfl,
      hpath.overlapAtPair_definition73AssembledTrajectory_of_injectiveTimes
        labels hepsilon state hinjective horder (presentations atom.1.1) atom.1.2
        (hregular atom.1.1) atom.2.1⟩
  refine ⟨overlapFor, ?_⟩
  intro first second equal
  apply Subtype.ext
  apply Subtype.ext
  apply hinjective
  exact congrArg (fun event : OverlapOccurrenceOn epsilon
    (hpath.definition73AssembledTrajectory labels state.1 state.2) query ↦
      (event.time : ℝ)) equal

/-- The actual overlap retains the original nonnegative O-time exactly,
including both endpoints of the closed query window. -/
theorem definition73AssembledClosedOverlapOccurrenceEmbedding_time
    (atom : {atom : M.OverlapAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)}) :
    (hpath.definition73AssembledClosedOverlapOccurrenceEmbedding labels presentations
      hepsilon state hregular horder hinjective query atom).time =
        (⟨state.2 atom.1.1, atom.2.1⟩ : ℝ≥0) := rfl

/-- The real time reader is the literal original coordinate, not a
clamped or translated replacement. -/
theorem definition73AssembledClosedOverlapOccurrenceEmbedding_time_coe
    (atom : {atom : M.OverlapAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)}) :
    ((hpath.definition73AssembledClosedOverlapOccurrenceEmbedding labels presentations
      hepsilon state hregular horder hinjective query atom).time : ℝ) =
        state.2 atom.1.1 := rfl

/-- This is the specified unordered pair of the original O-presentation,
not an arbitrary overlap pair sharing its time. -/
theorem definition73AssembledClosedOverlapOccurrenceEmbedding_pair
    (atom : {atom : M.OverlapAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)}) :
    (hpath.definition73AssembledClosedOverlapOccurrenceEmbedding labels presentations
      hepsilon state hregular horder hinjective query atom).pair =
        Sym2.mk
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := rfl

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
