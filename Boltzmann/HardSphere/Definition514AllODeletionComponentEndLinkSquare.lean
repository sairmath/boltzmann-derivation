module

public import Boltzmann.HardSphere.Definition514AllODeletionComponentLineSquare
public import Boltzmann.HardSphere.AllODeletionEndLinkTransport

/-!
# Actual all-O-deletion/component square for ends and internal links

The terminal restriction is taken to the ENTIRE selected component union
from the particle-line square. The exact chain end and link maps preserve
and reflect its membership predicates. In particular, internal-link
membership tests BOTH endpoints; a link between distinct terminal complete
components of the selected union is retained.

The resulting equivalences compare the actual original Definition-5.14
component carriers with the actual terminal restricted carriers. Their
literal ambient readers and complete unordered link-end pair commute.
Empty residual slots and empty particle lines require no separate premise.

This does not construct a deletion of the restricted source or a full
molecule-data surgery/restriction square. Atom, port and edge surgery, and
prescribed-flow compatibility, remain separate obligations.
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
    (Hprev : Finset ℕ) (part : Option (Definition514SingleRoot M Hprev))

/-- Every actual chain edge image belongs to the selected terminal union
exactly when the source edge belongs to the original component slot. This
uses its actual owner line; it does not assert injectivity of the edge map. -/
theorem definition514AllODeletion_edge_mem_restriction_iff
    (edge : M.1.data.incidence.Edge) :
    target.EdgeInMoleculeComponents
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)
        (definition57AllODeletionEdgeMap deletion edge) ↔
      M.1.data.EdgeInMoleculeComponents
        (definition514ActualComponentSet M Hprev part) edge := by
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [target.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      deletion.target_wellFormed.linePathWellFormed
      (target.incidence.lineOfEdge (definition57AllODeletionEdgeMap deletion edge))
      (definition57AllODeletionEdgeMap deletion edge) rfl,
    M.1.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.1.wellFormed.linePathWellFormed (M.1.data.incidence.lineOfEdge edge) edge rfl,
    definition57AllODeletion_lineOfEdge_map]
  exact definition514AllODeletion_lineOwner_mem_iff M deletion Hprev part
    (M.1.data.incidence.lineOfEdge edge)

/-- Exact bottom-end membership under the actual deletion chain. -/
theorem definition514AllODeletion_bottomEnd_mem_restriction_iff
    (endEdge : M.1.data.incidence.BottomEnd) :
    target.EdgeInMoleculeComponents
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)
        (deletion.bottomEndEquiv endEdge).1 ↔
      M.1.data.EdgeInMoleculeComponents
        (definition514ActualComponentSet M Hprev part) endEdge.1 := by
  rw [deletion.bottomEndEquiv_edge]
  exact definition514AllODeletion_edge_mem_restriction_iff
    M deletion Hprev part endEdge.1

/-- Exact top-end membership under the actual deletion chain. -/
theorem definition514AllODeletion_topEnd_mem_restriction_iff
    (endEdge : M.1.data.incidence.TopEnd) :
    target.EdgeInMoleculeComponents
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)
        (deletion.topEndEquiv endEdge).1 ↔
      M.1.data.EdgeInMoleculeComponents
        (definition514ActualComponentSet M Hprev part) endEdge.1 := by
  rw [deletion.topEndEquiv_edge]
  exact definition514AllODeletion_edge_mem_restriction_iff
    M deletion Hprev part endEdge.1

/-- Exact internal-link membership: every member of the unordered endpoint
pair is preserved and reflected, including links crossing between selected
terminal components within the complete selected union. -/
theorem definition514AllODeletion_link_mem_restriction_iff
    (link : M.1.data.incidence.Link) :
    deletion.linkEquiv link ∈ target.initialLinksInternalToMoleculeComponents
        (definition514AllODeletionTargetComponentSet M deletion Hprev part) ↔
      link ∈ M.1.data.initialLinksInternalToMoleculeComponents
        (definition514ActualComponentSet M Hprev part) := by
  rw [target.mem_initialLinksInternalToMoleculeComponents_iff,
    M.1.data.mem_initialLinksInternalToMoleculeComponents_iff]
  constructor
  · intro hinternal sourceEnd hincident
    apply (definition514AllODeletion_bottomEnd_mem_restriction_iff
      M deletion Hprev part sourceEnd).mp
    apply hinternal (deletion.bottomEndEquiv sourceEnd)
    exact (deletion.bottomEndEquiv_mem_linkEnds_iff link sourceEnd).mpr hincident
  · intro hinternal targetEnd hincident
    let sourceEnd := deletion.bottomEndEquiv.symm targetEnd
    have htargetEnd : deletion.bottomEndEquiv sourceEnd = targetEnd :=
      deletion.bottomEndEquiv.apply_symm_apply targetEnd
    rw [← htargetEnd] at hincident ⊢
    apply (definition514AllODeletion_bottomEnd_mem_restriction_iff
      M deletion Hprev part sourceEnd).mpr
    apply hinternal sourceEnd
    exact (deletion.bottomEndEquiv_mem_linkEnds_iff link sourceEnd).mp hincident

/-- The actual chain bottom-end equivalence restricted to exact selected
ambient end carriers. -/
def definition514AllODeletionSelectedBottomEndEquiv :
    ComponentRestrictionBottomEnd M.1.data
        (definition514ActualComponentSet M Hprev part) ≃
      ComponentRestrictionBottomEnd target
        (definition514AllODeletionTargetComponentSet M deletion Hprev part) :=
  Equiv.subtypeEquiv deletion.bottomEndEquiv (fun endEdge =>
    (definition514AllODeletion_bottomEnd_mem_restriction_iff
      M deletion Hprev part endEdge).symm)

/-- The actual chain top-end equivalence restricted to exact selected
ambient end carriers. -/
def definition514AllODeletionSelectedTopEndEquiv :
    ComponentRestrictionTopEnd M.1.data
        (definition514ActualComponentSet M Hprev part) ≃
      ComponentRestrictionTopEnd target
        (definition514AllODeletionTargetComponentSet M deletion Hprev part) :=
  Equiv.subtypeEquiv deletion.topEndEquiv (fun endEdge =>
    (definition514AllODeletion_topEnd_mem_restriction_iff
      M deletion Hprev part endEdge).symm)

/-- The actual chain initial-link equivalence restricted to exact internal
links of the original slot and the entire selected terminal union. -/
def definition514AllODeletionSelectedLinkEquiv :
    ComponentRestrictionLink M.1.data
        (definition514ActualComponentSet M Hprev part) ≃
      ComponentRestrictionLink target
        (definition514AllODeletionTargetComponentSet M deletion Hprev part) :=
  Equiv.subtypeEquiv deletion.linkEquiv (fun link =>
    (definition514AllODeletion_link_mem_restriction_iff
      M deletion Hprev part link).symm)

/-- The exact selected ambient endpoint pair commutes with the selected
link and bottom-end equivalences. -/
theorem definition514AllODeletionSelectedLinkEquiv_linkEnds
    (link : ComponentRestrictionLink M.1.data
      (definition514ActualComponentSet M Hprev part)) :
    (definition514AllODeletionSelectedLinkEquiv M deletion Hprev part link).linkEnds =
      Sym2.map (definition514AllODeletionSelectedBottomEndEquiv M deletion Hprev part)
        link.linkEnds := by
  apply Sym2.map.injective Subtype.val_injective
  rw [ComponentRestrictionLink.linkEnds_map_val]
  change target.links.linkEnds (deletion.linkEquiv link.1) = _
  rw [deletion.linkEnds_map]
  calc
    Sym2.map deletion.bottomEndEquiv (M.1.data.links.linkEnds link.1) =
        Sym2.map deletion.bottomEndEquiv (Sym2.map Subtype.val link.linkEnds) := by
      exact congrArg (Sym2.map deletion.bottomEndEquiv)
        (ComponentRestrictionLink.linkEnds_map_val link).symm
    _ = Sym2.map Subtype.val
        (Sym2.map (definition514AllODeletionSelectedBottomEndEquiv
          M deletion Hprev part) link.linkEnds) := by
      induction link.linkEnds using Sym2.inductionOn with
      | _ first second => rfl

/-- Actual bottom-end carriers of the original slot and the one complete
terminal restriction correspond by the supplied deletion chain. -/
def definition514AllODeletionComponentBottomEndEquiv :
    (definition514ComponentPart M Hprev part).data.incidence.BottomEnd ≃
      (componentRestrictionData target deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)
          ).incidence.BottomEnd :=
  (definition514ActualComponentRestriction M Hprev part).bottomEndEquiv.symm.trans
    ((definition514AllODeletionSelectedBottomEndEquiv M deletion Hprev part).trans
      (canonicalComponentRestrictionRealization deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)).bottomEndEquiv)

/-- Actual top-end carriers correspond, including empty particle ends. -/
def definition514AllODeletionComponentTopEndEquiv :
    (definition514ComponentPart M Hprev part).data.incidence.TopEnd ≃
      (componentRestrictionData target deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)
          ).incidence.TopEnd :=
  (definition514ActualComponentRestriction M Hprev part).topEndEquiv.symm.trans
    ((definition514AllODeletionSelectedTopEndEquiv M deletion Hprev part).trans
      (canonicalComponentRestrictionRealization deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)).topEndEquiv)

/-- Actual internal-link carriers correspond without replacing the selected
terminal union by an assembly of singleton restrictions. -/
def definition514AllODeletionComponentLinkEquiv :
    (definition514ComponentPart M Hprev part).data.incidence.Link ≃
      (componentRestrictionData target deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)).incidence.Link :=
  (definition514ActualComponentRestriction M Hprev part).linkEquiv.symm.trans
    ((definition514AllODeletionSelectedLinkEquiv M deletion Hprev part).trans
      (canonicalComponentRestrictionRealization deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)).linkEquiv)

/-- Literal ambient bottom-end reader square. -/
theorem definition514AllODeletionComponentBottomEndEquiv_target_source
    (endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
      (definition514AllODeletionTargetComponentSet M deletion Hprev part)).bottomEndEquiv.symm
        (definition514AllODeletionComponentBottomEndEquiv M deletion Hprev part endEdge)).1 =
      deletion.bottomEndEquiv
        ((definition514ActualComponentRestriction M Hprev part).bottomEndEquiv.symm
          endEdge).1 := by
  unfold definition514AllODeletionComponentBottomEndEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

/-- Literal ambient top-end reader square. -/
theorem definition514AllODeletionComponentTopEndEquiv_target_source
    (endEdge : (definition514ComponentPart M Hprev part).data.incidence.TopEnd) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
      (definition514AllODeletionTargetComponentSet M deletion Hprev part)).topEndEquiv.symm
        (definition514AllODeletionComponentTopEndEquiv M deletion Hprev part endEdge)).1 =
      deletion.topEndEquiv
        ((definition514ActualComponentRestriction M Hprev part).topEndEquiv.symm
          endEdge).1 := by
  unfold definition514AllODeletionComponentTopEndEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

/-- Literal ambient internal-link reader square. -/
theorem definition514AllODeletionComponentLinkEquiv_target_source
    (link : (definition514ComponentPart M Hprev part).data.incidence.Link) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
      (definition514AllODeletionTargetComponentSet M deletion Hprev part)).linkEquiv.symm
        (definition514AllODeletionComponentLinkEquiv M deletion Hprev part link)).1 =
      deletion.linkEquiv
        ((definition514ActualComponentRestriction M Hprev part).linkEquiv.symm link).1 := by
  unfold definition514AllODeletionComponentLinkEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

/-- The complete unordered endpoint pair commutes on the ACTUAL restricted
link carriers. This retains every internal link, not only links whose ends
lie in one terminal complete component. -/
theorem definition514AllODeletionComponentLinkEquiv_linkEnds
    (link : (definition514ComponentPart M Hprev part).data.incidence.Link) :
    (componentRestrictionData target deletion.target_wellFormed
      (definition514AllODeletionTargetComponentSet M deletion Hprev part)).links.linkEnds
        (definition514AllODeletionComponentLinkEquiv M deletion Hprev part link) =
      Sym2.map (definition514AllODeletionComponentBottomEndEquiv M deletion Hprev part)
        ((definition514ComponentPart M Hprev part).data.links.linkEnds link) := by
  let sourceRestriction := definition514ActualComponentRestriction M Hprev part
  let targetRestriction := canonicalComponentRestrictionRealization
    deletion.target_wellFormed
      (definition514AllODeletionTargetComponentSet M deletion Hprev part)
  let retained := sourceRestriction.linkEquiv.symm link
  have hsourceEnds :
      (definition514ComponentPart M Hprev part).data.links.linkEnds link =
        Sym2.map sourceRestriction.bottomEndEquiv retained.linkEnds := by
    simpa only [retained, Equiv.apply_symm_apply] using
      sourceRestriction.linkEnds_map retained
  change (componentRestrictionData target deletion.target_wellFormed
    (definition514AllODeletionTargetComponentSet M deletion Hprev part)).links.linkEnds
    (targetRestriction.linkEquiv
      (definition514AllODeletionSelectedLinkEquiv M deletion Hprev part retained)) = _
  rw [targetRestriction.linkEnds_map,
    definition514AllODeletionSelectedLinkEquiv_linkEnds, hsourceEnds,
    Sym2.map_map, Sym2.map_map]
  apply Sym2.map_congr
  intro endEdge _
  change targetRestriction.bottomEndEquiv
      (definition514AllODeletionSelectedBottomEndEquiv M deletion Hprev part endEdge) =
    targetRestriction.bottomEndEquiv
      (definition514AllODeletionSelectedBottomEndEquiv M deletion Hprev part
        (sourceRestriction.bottomEndEquiv.symm (sourceRestriction.bottomEndEquiv endEdge)))
  rw [sourceRestriction.bottomEndEquiv.symm_apply_apply]

end

end Boltzmann.HardSphere
