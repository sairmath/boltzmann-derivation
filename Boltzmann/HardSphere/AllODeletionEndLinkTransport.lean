module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterEdgeOnLine

/-!
# Actual end and initial-link transport along complete O-deletion

The end and initial-link equivalences below are the literal composites of
the corresponding fields of each certified one-step `ODeletion`. Their raw
edge readers coincide with the existing complete-deletion edge map, and
their end-line readers coincide with the existing actual line equivalence.
The complete initial-link law preserves the whole unordered endpoint pair.

No carrier is reconstructed from its cardinality and no alternative
deletion sequence is selected. These chain laws do not assert a component
restriction/surgery commuting square.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace AllODeletion

/-- The actual bottom-end equivalence, composed along the supplied chain. -/
def bottomEndEquiv {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.BottomEnd ≃ target.incidence.BottomEnd := by
  induction deletion with
  | done data _ _ => exact Equiv.refl data.incidence.BottomEnd
  | step first _ ih => exact first.bottomEndEquiv.trans ih

/-- The actual top-end equivalence, composed along the supplied chain. -/
def topEndEquiv {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.TopEnd ≃ target.incidence.TopEnd := by
  induction deletion with
  | done data _ _ => exact Equiv.refl data.incidence.TopEnd
  | step first _ ih => exact first.topEndEquiv.trans ih

/-- The actual initial-link equivalence, composed along the supplied chain. -/
def linkEquiv {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.Link ≃ target.incidence.Link := by
  induction deletion with
  | done data _ _ => exact Equiv.refl data.incidence.Link
  | step first _ ih => exact first.linkEquiv.trans ih

/-- The composed bottom-end reader is exactly the existing chain edge map. -/
theorem bottomEndEquiv_edge {source target : MoleculeData}
    (deletion : AllODeletion source target) (endEdge : source.incidence.BottomEnd) :
    (deletion.bottomEndEquiv endEdge).1 =
      definition57AllODeletionEdgeMap deletion endEdge.1 := by
  induction deletion with
  | done _ _ _ => rfl
  | step first rest ih =>
      exact (ih (first.bottomEndEquiv endEdge)).trans
        (congrArg (definition57AllODeletionEdgeMap rest)
          (first.bottomEndEquiv_edge endEdge))

/-- The composed top-end reader is exactly the existing chain edge map. -/
theorem topEndEquiv_edge {source target : MoleculeData}
    (deletion : AllODeletion source target) (endEdge : source.incidence.TopEnd) :
    (deletion.topEndEquiv endEdge).1 =
      definition57AllODeletionEdgeMap deletion endEdge.1 := by
  induction deletion with
  | done _ _ _ => rfl
  | step first rest ih =>
      exact (ih (first.topEndEquiv endEdge)).trans
        (congrArg (definition57AllODeletionEdgeMap rest)
          (first.topEndEquiv_edge endEdge))

/-- Bottom-end line ownership commutes with the actual line equivalence. -/
theorem bottomEndEquiv_lineOfEdge {source target : MoleculeData}
    (deletion : AllODeletion source target) (endEdge : source.incidence.BottomEnd) :
    target.incidence.lineOfEdge (deletion.bottomEndEquiv endEdge).1 =
      deletion.lineEquiv (source.incidence.lineOfEdge endEdge.1) := by
  rw [deletion.bottomEndEquiv_edge, definition57AllODeletion_lineOfEdge_map]

/-- Top-end line ownership commutes with the actual line equivalence. -/
theorem topEndEquiv_lineOfEdge {source target : MoleculeData}
    (deletion : AllODeletion source target) (endEdge : source.incidence.TopEnd) :
    target.incidence.lineOfEdge (deletion.topEndEquiv endEdge).1 =
      deletion.lineEquiv (source.incidence.lineOfEdge endEdge.1) := by
  rw [deletion.topEndEquiv_edge, definition57AllODeletion_lineOfEdge_map]

/-- The full unordered initial-link endpoint pair commutes with the actual
composed link and bottom-end maps. No endpoint may be dropped. -/
theorem linkEnds_map {source target : MoleculeData}
    (deletion : AllODeletion source target) (link : source.incidence.Link) :
    target.links.linkEnds (deletion.linkEquiv link) =
      Sym2.map deletion.bottomEndEquiv (source.links.linkEnds link) := by
  induction deletion with
  | done data _ _ =>
      change data.links.linkEnds link = Sym2.map id (data.links.linkEnds link)
      rw [Sym2.map_id]
      rfl
  | @step source middle target first rest ih =>
      change target.links.linkEnds (rest.linkEquiv (first.linkEquiv link)) =
        Sym2.map (fun endEdge => rest.bottomEndEquiv (first.bottomEndEquiv endEdge))
          (source.links.linkEnds link)
      rw [ih, first.linkEnds_map, Sym2.map_map]
      rfl

/-- Membership of each actual endpoint in the full link pair is preserved
and reflected, not just the number of endpoints. -/
theorem bottomEndEquiv_mem_linkEnds_iff {source target : MoleculeData}
    (deletion : AllODeletion source target) (link : source.incidence.Link)
    (endEdge : source.incidence.BottomEnd) :
    deletion.bottomEndEquiv endEdge ∈ target.links.linkEnds (deletion.linkEquiv link) ↔
      endEdge ∈ source.links.linkEnds link := by
  rw [deletion.linkEnds_map, Sym2.mem_map]
  constructor
  · rintro ⟨sourceEnd, hmem, heq⟩
    exact (deletion.bottomEndEquiv.injective heq) ▸ hmem
  · intro hmem
    exact ⟨endEdge, hmem, rfl⟩

end AllODeletion

end

end Boltzmann.Molecule
