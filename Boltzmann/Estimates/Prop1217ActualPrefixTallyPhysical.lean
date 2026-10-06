module

public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory
public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData

/-!
# Original pre-deletion physical data with the actual target tally history

Compose the already proved literal physical transport along the actual
O-deletion prefix with the same target tally's generated cut history.
Original epsilon, retained clocks/layers, every edge phase and original
bottom-end links are read exactly. The target history is constructed
from its actual tree and recorded cut-time port forms. This exposes the
source correspondence rather than choosing new physical variables.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Follow the genuine deletion transport, then record the actual target
tally's cut history while retaining those original physical variables. -/
noncomputable def q1217_actual_prefix_tally_splittingData
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) (T : target.incidence.proposition1217Tally) :
    target.incidence.SplittingData d :=
  q1217_actual_tally_splittingData (q1218_actual_prefix_splittingData trace D) T

/-- Original clocks and layers are read at the literal retained atoms,
and initial links at the actual original bottom ends, with no changes. -/
theorem q1217_actual_prefix_tally_readers
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) (T : target.incidence.proposition1217Tally) :
    let actual := q1217_actual_prefix_tally_splittingData trace D T
    actual.eps = D.eps ∧
      (∀ n, actual.t n = D.t (trace.retainedAtomEmbedding n)) ∧
      (∀ n, actual.layer n = D.layer (trace.retainedAtomEmbedding n)) ∧
      (∀ e f : target.incidence.BottomEnd, actual.initialLink e.val f.val ↔
        D.initialLink ((q1218_actual_prefix_bottomEndEquiv trace).symm e).val
          ((q1218_actual_prefix_bottomEndEquiv trace).symm f).val) ∧
      (∀ A B, actual.precedesCut A B ↔ target.incidence.CutPrecedes
        (q1217StepsCutTree target.incidence T.steps) A B) ∧
      (∀ sa ∈ T.steps, ∀ p, actual.freeEndOrBondIn sa.2 p ↔
        target.incidence.portAtom p ∈ sa.2 ∧
          (target.incidence.piecePortForm sa.1 sa.2 p = .bond ∨
            target.incidence.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free)) := by
  obtain ⟨eps, clocks, layers, _, _⟩ := q1218_actual_prefix_splittingData_readers trace D
  exact ⟨eps, clocks, layers, q1218_actual_prefix_splittingData_initialLink trace D,
    q1217_actual_tally_order_reader (q1218_actual_prefix_splittingData trace D) T,
    q1217_actual_tally_port_history (q1218_actual_prefix_splittingData trace D) T⟩

/-- Every original edge's physical phase and every target port's literal
original phase agree, under the original regular contact state alone. -/
theorem q1217_actual_prefix_tally_phase
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) (T : target.incidence.proposition1217Tally)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom,
      ((fun e => (D.x e, D.v e)), D.t) ∈
        (presentations atom).definition73RegularContactStateSet D.eps) :
    let actual := q1217_actual_prefix_tally_splittingData trace D T
    (∀ edge, (actual.x (trace.edgeMap edge), actual.v (trace.edgeMap edge)) = (D.x edge, D.v edge)) ∧
      (∀ port, (actual.x (target.incidence.portEdge port), actual.v (target.incidence.portEdge port)) =
        (D.x (source.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)),
          D.v (source.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)))) :=
  ⟨q1218_actual_prefix_splittingData_phase trace D presentations regular,
    q1218_actual_prefix_splittingData_portPhase trace D presentations regular⟩

/-- The generated actual history does not change any weak atom, pair or
total count of the original physically transported data. -/
theorem q1217_actual_prefix_tally_weak_readers
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d) (T : target.incidence.proposition1217Tally)
    (V : Finset target.incidence.Atom) :
    let current := q1218_actual_prefix_splittingData trace D
    let actual := q1217_actual_prefix_tally_splittingData trace D T
    target.incidence.definition1216WeaklyDegenerateAtoms actual V =
        target.incidence.definition1216WeaklyDegenerateAtoms current V ∧
      target.incidence.definition1216WeaklyDegeneratePairs actual V =
        target.incidence.definition1216WeaklyDegeneratePairs current V ∧
      target.incidence.definition1216WeakDegeneracyCount actual V =
        target.incidence.definition1216WeakDegeneracyCount current V := ⟨rfl, rfl, rfl⟩

end Boltzmann.HardSphere
