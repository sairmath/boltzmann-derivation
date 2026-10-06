module

public import Boltzmann.Molecule.Definition73ODeletionPhaseDescent
public import Boltzmann.Molecule.Definition73ODeletionTimeCells
public import Boltzmann.Molecule.Definition73ODeletionParentOrder
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader

/-!
# An actual O-deletion preserves the assembled physical trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.11 and 3.17,
equation (7.4) and Remark 7.4(1), printed pages 27--31 and 64--65.
The target state is the existing upper-representative phase transport
together with literal retained-atom times. The normalized particle labels
are transported through the actual line equivalence and the DERIVED
equality of line counts, so the original physical identities are retained.

Every query belongs to an actual original edge cell. Its deletion image
contains that query in the target, whose strict parent order is derived
from original parent paths. The two actual edge-cell readers and the
regular O-phase descent therefore prove equality of the ENTIRE assembled
trajectory. This also covers deletion of the last O on a line, when the
target line is empty. No target regularity, time injectivity, nonnegative
atom times, positive diameter, dimension bound or fullness is assumed.

This is the genuine one-step surgery/trajectory bridge, not a phase-
alignment premise or an arbitrary matching of global linear pieces.
Iteration, prescribed dynamics, shortened Footnote 6 layers, singular
measure identities and Proposition 7.5 are not asserted in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical
open scoped NNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The actual deletion line equivalence preserves the original count. -/
theorem lineCount_eq (deletion : ODeletion source target) :
    source.incidence.lineCount = target.incidence.lineCount := by
  simpa only [Identity.card] using Fintype.card_congr deletion.lineEquiv

/-- Preserve physical particle names through the actual deletion line map
and the explicit equality of the two finite particle counts. -/
def definition73TransportNormalizedLineLabeling (deletion : ODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) :
    NormalizedLineLabeling target.incidence :=
  deletion.lineEquiv.symm |>.trans labels |>.trans (finCongr deletion.lineCount_eq)

/-- Every mapped line has precisely the same physical particle index,
with only its explicit proof-carrying finite-count cast. -/
theorem definition73TransportNormalizedLineLabeling_apply
    (deletion : ODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (line : source.incidence.Line) :
    deletion.definition73TransportNormalizedLineLabeling labels
        (deletion.lineEquiv line) =
      finCongr deletion.lineCount_eq (labels line) := by
  simp only [definition73TransportNormalizedLineLabeling, Equiv.trans_apply,
    Equiv.symm_apply_apply]

/-- The actual target all-edge phase state and original retained real clocks.
There is no choice of trajectory, target regularity or phase agreement. -/
def definition73RealAssociatedStateTransport (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    Definition73AllEdgeRealAssociatedVariables d target.incidence :=
  ⟨deletion.upperRepresentativePhaseTransport state.1,
    deletion.definition73RealAtomTimesTransport state.2⟩

/-- The actual target assembly, pulled back only along the explicit particle-
count equality, is exactly the original assembly on every nonnegative query. -/
theorem definition73AssembledTrajectory_eq
    (deletion : ODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent) :
    (fun query particle ↦
      deletion.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory
        (deletion.definition73TransportNormalizedLineLabeling labels)
        (deletion.definition73RealAssociatedStateTransport state).1
        (deletion.definition73RealAssociatedStateTransport state).2
        query (finCongr deletion.lineCount_eq particle)) =
      deletion.sourceWellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels state.1 state.2 := by
  funext query particle
  obtain ⟨line, rfl⟩ := labels.surjective particle
  obtain ⟨edge, ⟨owner, cell⟩, _⟩ :=
    deletion.sourceWellFormed.linePathWellFormed.existsUnique_edge_mem_definition73EdgeTimeCell
      state.2 horder line query
  have targetReader :=
    deletion.targetWellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
      (deletion.definition73TransportNormalizedLineLabeling labels)
      (deletion.upperRepresentativePhaseTransport state.1)
      (deletion.definition73RealAtomTimesTransport state.2)
      (deletion.strictParentOrder_atomEquiv_symm state.2 horder)
      (deletion.edgeMap edge) query
      (deletion.definition73EdgeTimeCell_subset_edgeMap state.2 horder edge cell)
  have sourceReader :=
    deletion.sourceWellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
      labels state.1 state.2 horder edge query cell
  rw [deletion.lineOfEdge_map, owner,
    deletion.definition73TransportNormalizedLineLabeling_apply,
    deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular
      presentations epsilon state hregular] at targetReader
  rw [owner] at sourceReader
  exact targetReader.trans sourceReader.symm

end

end Boltzmann.Molecule.ODeletion
