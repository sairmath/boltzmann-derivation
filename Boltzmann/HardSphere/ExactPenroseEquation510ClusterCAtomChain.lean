module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterLineBridge
public import Boltzmann.HardSphere.ODeletionExactClusterRecollision
public import Boltzmann.Molecule.AllODeletionNormalForm

/-!
# Chain transport of exact-cluster C-atom membership

The one-step transport of exact-cluster C-atom membership composes along a
complete all-O-deletion sequence.  The membership sets read only the
underlying molecule data, so the chain intermediates are wrapped with a
constant labeling; the endpoints accept arbitrary labelings, which lets the
lemma apply directly to the genuine labeled molecules of the
reconstruction interface.

Everything here is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- An arbitrary injective line labeling on any incidence, used to wrap the
chain intermediates whose labels the membership sets ignore. -/
def definition57CanonicalJunkLineLabeling (M : RawIncidence) :
    LineLabeling M ℕ :=
  ⟨⟨fun line => (Identity.equivFin line : Fin M.lineCount).1,
    fun _ _ h => Identity.equivFin.injective (Fin.ext h)⟩⟩

/-- Exact-cluster C-atom membership commutes with the complete deletion
chain, for arbitrary endpoint labelings. -/
theorem definition57AllODeletion_mem_exactClusterCAtoms_map_iff
    {s t : MoleculeData} (deletion : AllODeletion s t) :
    ∀ (ls : LineLabeling s.incidence ℕ) (lt : LineLabeling t.incidence ℕ)
      (cluster : s.incidence.DeletedCluster) (atom : s.incidence.CAtom),
      AllODeletion.cAtomEquiv deletion atom ∈
          definition57ExactClusterCAtoms
            ⟨t, deletion.target_wellFormed, lt⟩
            (definition57AllODeletionClusterEquiv deletion cluster) ↔
        atom ∈ definition57ExactClusterCAtoms
          ⟨s, deletion.source_wellFormed, ls⟩ cluster := by
  induction deletion with
  | done data wf hC =>
      intro ls lt cluster atom
      exact Iff.rfl
  | @step src mid tgt first rest ih =>
      intro ls lt cluster atom
      have hstep := ODeletion.mem_exactClusterCAtoms_map_iff
        (source := ⟨src, first.sourceWellFormed, ls⟩)
        (target := ⟨mid, first.targetWellFormed,
          definition57CanonicalJunkLineLabeling mid.incidence⟩)
        first cluster atom
      have hrest := ih
        (definition57CanonicalJunkLineLabeling mid.incidence) lt
        (first.deletedClusterEquiv cluster) (first.cAtomEquiv atom)
      exact hrest.trans hstep

end

end Boltzmann.HardSphere
