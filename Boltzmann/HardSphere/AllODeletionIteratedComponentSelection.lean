module

public import Boltzmann.HardSphere.Definition514AllODeletionComponentEndLinkSquare
public import Boltzmann.Molecule.ODeletionSelectedComponentCarriers

/-!
# Iterated actual component selection agrees with the original-slot selection

Each deletion step selects the exact target complete components met by the
images of the currently selected edges. Iterating that operation along the
SUPPLIED chain preserves and reflects edge membership. The actual chain
edge map is surjective because every certified step is surjective.

For an original Definition-5.14 slot, the iterated target component finset
equals the previously constructed inverse-cluster target selection. This
is proved on actual edge representatives using both exact membership laws,
not assumed from counts or labels. It identifies the target SET required
by a future surgery-localization induction, not the missing local deletion
chain, full target isomorphism, or prescribed-flow compatibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace AllODeletion

/-- Iteration of the exact one-step target selection along this actual chain. -/
def selectedComponentSet {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    Finset source.incidence.MoleculeComponent → Finset target.incidence.MoleculeComponent := by
  induction deletion with
  | done _ _ _ => exact id
  | step first _ ih => exact fun components => ih (first.selectedTargetComponents components)

/-- The actual composite raw-edge map is surjective, including the empty
carrier case. No independent reconstruction or cardinality map is chosen. -/
theorem edgeMap_surjective {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    Function.Surjective (definition57AllODeletionEdgeMap deletion) := by
  induction deletion with
  | done _ _ _ => exact Function.surjective_id
  | step first _ ih => exact ih.comp first.edgeMap_surjective

/-- Every actual source edge has exactly the same selection status after
the complete chain, with the genuinely iterated selected union. -/
theorem selectedComponentSet_edge_mem_iff {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    ∀ (components : Finset source.incidence.MoleculeComponent)
      (edge : source.incidence.Edge),
    target.EdgeInMoleculeComponents (deletion.selectedComponentSet components)
        (definition57AllODeletionEdgeMap deletion edge) ↔
      source.EdgeInMoleculeComponents components edge := by
  induction deletion with
  | done _ _ _ => intro components edge; rfl
  | step first rest ih =>
      intro components edge
      exact (ih (first.selectedTargetComponents components) (first.edgeMap edge)).trans
        (first.edgeIn_selectedTargetComponents_iff components edge)

end AllODeletion

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The target set needed by one-step localization induction is EXACTLY
the original-slot inverse-cluster selection, including an empty residual.
This is equality of the actual component finsets, not a chosen equivalence. -/
theorem definition514AllODeletion_selectedComponentSet_eq
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q)
    {target : MoleculeData} (deletion : AllODeletion M.1.data target)
    (Hprev : Finset ℕ) (part : Option (Definition514SingleRoot M Hprev)) :
    deletion.selectedComponentSet (definition514ActualComponentSet M Hprev part) =
      definition514AllODeletionTargetComponentSet M deletion Hprev part := by
  ext component
  induction component using Quotient.inductionOn with
  | _ targetEdge =>
      obtain ⟨sourceEdge, hmap⟩ := deletion.edgeMap_surjective targetEdge
      change target.incidence.moleculeComponentOfEdge targetEdge ∈
          deletion.selectedComponentSet (definition514ActualComponentSet M Hprev part) ↔
        target.incidence.moleculeComponentOfEdge targetEdge ∈
          definition514AllODeletionTargetComponentSet M deletion Hprev part
      rw [← hmap]
      exact (deletion.selectedComponentSet_edge_mem_iff
        (definition514ActualComponentSet M Hprev part) sourceEdge).trans
          (definition514AllODeletion_edge_mem_restriction_iff
            M deletion Hprev part sourceEdge).symm

end

end Boltzmann.HardSphere
