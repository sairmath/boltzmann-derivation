module

public import Boltzmann.HardSphere.ExactPenroseEquation510BottomEndTransport
public import Boltzmann.HardSphere.Definition514ComponentRestrictionTransport

/-!
# Actual all-O-deletion/component-restriction square for particle lines

Each original deleted cluster maps through the certified complete deletion
to a deleted cluster of the terminal C-molecule, hence to an actual terminal
complete component. A terminal component is selected precisely when its
inverse original cluster belongs to the original Definition-5.14 slot.
The selected terminal carrier is one restriction to that WHOLE component
set, not an assembly of singleton restrictions that could lose initial links.

Bottom-end transport and deleted-cluster naturality prove exact membership
preservation under the actual deletion line equivalence. Restricting that
equivalence and composing with the two actual restriction realizations gives
the literal line-carrier square and its inverse reader. Empty residual
slots and atom-free lines are included by the same total constructions.

No cardinality bijection is substituted. This proves only the particle-line
square: no deletion of the restricted source, full molecule-data surgery
square, initial-link identification, or prescribed-flow restriction theorem
is supplied or assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q)
    {target : MoleculeData} (deletion : AllODeletion M.1.data target)

/-- Original deleted clusters correspond to the actual complete components
of the terminal C-molecule, through the SAME certified deletion. -/
def definition514AllODeletionClusterComponentEquiv :
    Definition57ExactCluster M.1 ≃ target.incidence.MoleculeComponent :=
  (definition57AllODeletionClusterEquiv deletion).trans
    deletion.target_isCMolecule.deletedClusterEquivMoleculeComponent

/-- The cluster-to-terminal-component equivalence reads the owner of the
actual transported line. This follows from proved bottom-end transport and
chain naturality, including lines represented only by empty ends. -/
theorem definition514AllODeletionClusterComponentEquiv_clusterOfLine
    (line : M.1.data.incidence.Line) :
    definition514AllODeletionClusterComponentEquiv M deletion
        (definition57ExactClusterOfLine M.1 line) =
      target.incidence.moleculeComponentOfLine
        deletion.target_wellFormed.lineEndWellFormed (deletion.lineEquiv line) := by
  change target.incidence.deletedClusterToMoleculeComponent
      (definition57AllODeletionClusterEquiv deletion
        (M.1.data.incidence.deletedClusterOfEdge
          (M.1.wellFormed.lineEndWellFormed.bottomEndOf line).1)) = _
  rw [← definition57AllODeletion_deletedClusterOfEdge_map deletion]
  rw [← definition57AllODeletion_bottomEndOf_map deletion
    M.1.wellFormed deletion.target_wellFormed line]
  rfl

variable (Hprev : Finset ℕ)

/-- The exact terminal component set selected by ORIGINAL complete-component
ownership. A residual slot may select several terminal components at once. -/
def definition514AllODeletionTargetComponentSet
    (part : Option (Definition514SingleRoot M Hprev)) :
    Finset target.incidence.MoleculeComponent :=
  Finset.univ.filter (fun component =>
    definition57ExactComponentOfCluster M.1
        ((definition514AllODeletionClusterComponentEquiv M deletion).symm component) ∈
      definition514ActualComponentSet M Hprev part)

/-- Literal membership criterion for the selected terminal component set. -/
@[simp]
theorem definition514AllODeletionTargetComponentSet_mem_iff
    (part : Option (Definition514SingleRoot M Hprev))
    (component : target.incidence.MoleculeComponent) :
    component ∈ definition514AllODeletionTargetComponentSet M deletion Hprev part ↔
      definition57ExactComponentOfCluster M.1
          ((definition514AllODeletionClusterComponentEquiv M deletion).symm component) ∈
        definition514ActualComponentSet M Hprev part := by
  simp only [definition514AllODeletionTargetComponentSet, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Actual target line-owner membership is exactly the original line-owner
membership, under the certified deletion's line map. -/
theorem definition514AllODeletion_lineOwner_mem_iff
    (part : Option (Definition514SingleRoot M Hprev))
    (line : M.1.data.incidence.Line) :
    target.incidence.moleculeComponentOfLine
        deletion.target_wellFormed.lineEndWellFormed (deletion.lineEquiv line) ∈
      definition514AllODeletionTargetComponentSet M deletion Hprev part ↔
    definition57ExactComponentOfLine M.1 line ∈
      definition514ActualComponentSet M Hprev part := by
  rw [definition514AllODeletionTargetComponentSet_mem_iff,
    ← definition514AllODeletionClusterComponentEquiv_clusterOfLine M deletion line,
    Equiv.symm_apply_apply, definition57ExactComponentOfCluster_clusterOfLine]

/-- The exact finite retained-line predicates commute with the deletion.
No nonempty-component or nonempty-line assumption is needed. -/
theorem definition514AllODeletion_line_mem_restriction_iff
    (part : Option (Definition514SingleRoot M Hprev))
    (line : M.1.data.incidence.Line) :
    deletion.lineEquiv line ∈ target.linesInMoleculeComponents
        deletion.target_wellFormed.lineEndWellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part) ↔
      line ∈ M.1.data.linesInMoleculeComponents M.1.wellFormed.lineEndWellFormed
        (definition514ActualComponentSet M Hprev part) := by
  rw [target.mem_linesInMoleculeComponents_iff,
    M.1.data.mem_linesInMoleculeComponents_iff]
  exact definition514AllODeletion_lineOwner_mem_iff M deletion Hprev part line

/-- Exact particle-line square: the actual original component's lines are
the lines of the ONE terminal restriction to the complete selected set.
The middle equivalence is the certified deletion, restricted by the proved
membership iff, not a map constructed from equality of line counts. -/
def definition514AllODeletionComponentLineEquiv
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.Line ≃
      (componentRestrictionData target deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)).incidence.Line :=
  (definition514ActualComponentRestriction M Hprev part).lineEquiv.symm.trans
    ((Equiv.subtypeEquiv deletion.lineEquiv (fun line =>
      (definition514AllODeletion_line_mem_restriction_iff M deletion Hprev part line).symm
        )).trans
      (canonicalComponentRestrictionRealization deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)).lineEquiv)

/-- Forward literal reader square: decode the terminal restricted line
and obtain the actual deletion image of the original component embedding. -/
theorem definition514AllODeletionComponentLineEquiv_target_source
    (part : Option (Definition514SingleRoot M Hprev))
    (line : (definition514ComponentPart M Hprev part).data.incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
      (definition514AllODeletionTargetComponentSet M deletion Hprev part)).lineEquiv.symm
        (definition514AllODeletionComponentLineEquiv M deletion Hprev part line)).1 =
      deletion.lineEquiv (definition514ComponentLineEmbedding M Hprev part line) := by
  unfold definition514AllODeletionComponentLineEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change deletion.lineEquiv
      ((definition514ActualComponentRestriction M Hprev part).lineEquiv.symm line).1 = _
  rw [definition514ActualComponentRestriction_line_source]

/-- Inverse literal reader square on EVERY line of the complete selected
terminal restriction, with the same actual deletion inverse. -/
theorem definition514AllODeletionComponentLineEquiv_source_target
    (part : Option (Definition514SingleRoot M Hprev))
    (line : (componentRestrictionData target deletion.target_wellFormed
      (definition514AllODeletionTargetComponentSet M deletion Hprev part)).incidence.Line) :
    definition514ComponentLineEmbedding M Hprev part
        ((definition514AllODeletionComponentLineEquiv M deletion Hprev part).symm line) =
      deletion.lineEquiv.symm
        ((canonicalComponentRestrictionRealization deletion.target_wellFormed
          (definition514AllODeletionTargetComponentSet M deletion Hprev part)
            ).lineEquiv.symm line).1 := by
  apply deletion.lineEquiv.injective
  rw [deletion.lineEquiv.apply_symm_apply]
  have hforward := definition514AllODeletionComponentLineEquiv_target_source
    M deletion Hprev part
      ((definition514AllODeletionComponentLineEquiv M deletion Hprev part).symm line)
  rw [Equiv.apply_symm_apply] at hforward
  exact hforward.symm

end

end Boltzmann.HardSphere
