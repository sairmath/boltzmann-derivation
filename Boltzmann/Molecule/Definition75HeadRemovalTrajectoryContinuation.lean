module

public import Boltzmann.Molecule.Definition75SmallestAtomRetainedKernelBridge
public import Boltzmann.Molecule.Definition73ODeletionAssembledTrajectory

/-!
# Actual assembled trajectory after canonical smallest-atom removal

Locked source: arXiv:2408.07818v3, COMPLETE Definition 3.17 including
Footnote 6, Definition 7.3, Remark 7.4 and Proposition 7.5 proof part 3,
printed pages 30 and 64--67, especially the outgoing boundary in (7.16).
The canonical target uses the EXISTING upper-representative phase map and
literal retained atom clocks. Its labels are the actual deletion's line
transport, with only the explicit equality of physical particle counts.

At a query strictly after the removed head, the original edge selected by
its actual incidence time cell cannot be either lower head edge. It is
therefore a genuine upper representative, whose target phase is literally
the original phase. Actual cell inclusion and the two assembled edge-cell
readers prove equality of complete position/velocity pairs. This avoids
using regular O-phase descent at an original C-head: the structural
certificate is still an O-deletion ONLY of the kind-retagged source.

The result holds for arbitrary real phase/time states satisfying strict
parent-time order; it consequently applies to regular states without any
target regularity, target alignment, diameter or dimension hypothesis.
The existing removal input retains original well-formedness, fullness and
zero schedule index. Empty lines, empty replacement ends and an atom-free
target remain included. No phase, time or particle carrier is replaced.

The query uses the SAME clock as the displayed state. For the actual
Definition-7.3 inverse-clock assembly, apply this result to the state with
the original origin ((ellLo : Real) - 1) * tau subtracted from atom times
and freely transported into its phase coordinates. The deletion preserves
the layer bounds; this is not a new clock starting at the head event.
Strictness is essential: at the head itself the source assembly reads its
incoming value, whereas the target bottom datum already uses upper phases.
No governing oracle, prescribed-flow continuation, mixed raw/all-O gate
identification, or physical-indicator recursion is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition75SmallestAtomRemovalInput

open Classical
open scoped NNReal

noncomputable section

variable {source : MoleculeData} {d : ℕ}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The actual canonical target assembly is the original assembly strictly
after the head, on the same physical particles through the literal count cast.
Only parent-time order is required of the otherwise arbitrary original state. -/
theorem definition73AssembledTrajectory_retained_eq_after_head
    (labels : NormalizedLineLabeling source.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent)
    (query : ℝ≥0) (hafter : state.2 input.currentAtom < (query : ℝ))
    (particle : Fin source.incidence.lineCount) :
    input.deletionTarget_wellFormed.linePathWellFormed.definition73AssembledTrajectory
        (input.deletion.definition73TransportNormalizedLineLabeling labels)
        (input.retainedAssociatedVariablesTransport state).1
        (input.retainedAssociatedVariablesTransport state).2
        query (finCongr input.deletion.lineCount_eq particle) =
      input.wellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels state.1 state.2 query particle := by
  obtain ⟨line, rfl⟩ := labels.surjective particle
  obtain ⟨edge, ⟨owner, cell⟩, _⟩ :=
    input.wellFormed.linePathWellFormed.existsUnique_edge_mem_definition73EdgeTimeCell
      state.2 horder line query
  have firstBottom : source.incidence.EdgeAtAtomOnSide input.currentAtom .bottom
      input.deletion.site.first.lower := by
    exact (congrArg (fun atom : source.incidence.Atom =>
      source.incidence.EdgeAtAtomOnSide atom .bottom input.deletion.site.first.lower)
        input.deletion_site_atom).mp input.deletion.site.first.serial.1
  have secondBottom : source.incidence.EdgeAtAtomOnSide input.currentAtom .bottom
      input.deletion.site.second.lower := by
    exact (congrArg (fun atom : source.incidence.Atom =>
      source.incidence.EdgeAtAtomOnSide atom .bottom input.deletion.site.second.lower)
        input.deletion_site_atom).mp input.deletion.site.second.serial.1
  have firstNe : edge ≠ input.deletion.site.first.lower := by
    intro equal
    have incoming : (query : ℝ) ≤ state.2 input.currentAtom :=
      cell.2 input.currentAtom (by simpa only [equal] using firstBottom)
    exact (not_le_of_gt hafter) incoming
  have secondNe : edge ≠ input.deletion.site.second.lower := by
    intro equal
    have incoming : (query : ℝ) ≤ state.2 input.currentAtom :=
      cell.2 input.currentAtom (by simpa only [equal] using secondBottom)
    exact (not_le_of_gt hafter) incoming
  let representative : input.deletion.UpperRepresentativeEdge := ⟨edge, firstNe, secondNe⟩
  have phaseReader :
      (input.retainedAssociatedVariablesTransport state).1 (input.deletion.edgeMap edge) =
        state.1 edge :=
    input.deletion.upperRepresentativePhaseTransport_apply_edgeMap state.1 representative
  have retagOrder : ∀ parent child, input.retaggedSource.incidence.Parent parent child →
      state.2 child < state.2 parent := by
    intro parent child parentRelation
    exact horder parent child parentRelation
  have retagCell : query ∈
      @definition73EdgeTimeCell input.retaggedSource.incidence state.2 edge := cell
  have targetTimes : (input.retainedAssociatedVariablesTransport state).2 =
      input.deletion.definition73RealAtomTimesTransport state.2 := by
    funext atom
    change (input.retainedAssociatedVariablesTransport state).2 atom =
      state.2 (input.deletion.atomEquiv.symm atom).1
    rw [input.retainedAssociatedVariablesTransport_time,
      input.retainedAtomEquiv_symm_apply_val]
  have targetCell : query ∈ definition73EdgeTimeCell
      (input.retainedAssociatedVariablesTransport state).2 (input.deletion.edgeMap edge) := by
    rw [targetTimes]
    exact input.deletion.definition73EdgeTimeCell_subset_edgeMap
      state.2 retagOrder edge retagCell
  have targetOrder : ∀ parent child, input.deletionTarget.incidence.Parent parent child →
      (input.retainedAssociatedVariablesTransport state).2 child <
        (input.retainedAssociatedVariablesTransport state).2 parent := by
    intro parent child parentRelation
    rw [input.retainedAssociatedVariablesTransport_time,
      input.retainedAssociatedVariablesTransport_time]
    exact horder _ _ (input.deletionTarget_parent_reflects parentRelation)
  have targetOwner :
      input.deletionTarget.incidence.lineOfEdge (input.deletion.edgeMap edge) =
        input.deletion.lineEquiv line :=
    (input.deletion.lineOfEdge_map edge).trans
      (congrArg input.deletion.lineEquiv owner)
  have targetReader :=
    input.deletionTarget_wellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
      (input.deletion.definition73TransportNormalizedLineLabeling labels)
      (input.retainedAssociatedVariablesTransport state).1
      (input.retainedAssociatedVariablesTransport state).2 targetOrder
      (input.deletion.edgeMap edge) query targetCell
  have sourceReader :=
    input.wellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
      labels state.1 state.2 horder edge query cell
  rw [targetOwner, input.deletion.definition73TransportNormalizedLineLabeling_apply,
    phaseReader] at targetReader
  rw [owner] at sourceReader
  exact targetReader.trans sourceReader.symm

end

end Boltzmann.Molecule.Definition75SmallestAtomRemovalInput
