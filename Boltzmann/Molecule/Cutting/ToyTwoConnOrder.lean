module

public import Boltzmann.Molecule.Cutting.ToyTwoConnForest

/-!
# Model III: the lowest surviving ancestor meets the removed lower set

These order lemmas use the original parent relation and the actual restricted
ancestor focus of Definition 11.21. They do not replace that focus by all
ancestors in the ambient molecule, which could include upper atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A lowest surviving lower ancestor is either the anchor itself or has
an immediate lower child which has already been removed. The intervening
child stays in `D` by the original direction and layer-cover conditions. -/
theorem toyTwoConn_lowest_ancestor_or_missing_child (M : RawIncidence)
    {S U D : Finset M.Atom} (hcover : U ∪ D = Finset.univ)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {anchor atom : M.Atom}
    (hlow : M.IsLowestIn ((S ∩ D) ∩ M.ancestorsOf anchor) atom) :
    atom = anchor ∨ ∃ child ∈ D \ S, M.Parent atom child := by
  have hatomD := (Finset.mem_inter.mp (Finset.mem_inter.mp hlow.1).1).2
  have hancestor := (M.mem_ancestorsOf anchor atom).mp (Finset.mem_inter.mp hlow.1).2
  rcases Relation.ReflTransGen.cases_head hancestor with heq | ⟨child, hparent, hrest⟩
  · exact Or.inl heq
  · have hchildD : child ∈ D := by
      have hchild : child ∈ U ∪ D := hcover.symm ▸ Finset.mem_univ child
      rcases Finset.mem_union.mp hchild with hU | hD
      · exact False.elim (hreverse atom hatomD child hU hparent)
      · exact hD
    have hchildS : child ∉ S := by
      intro hS
      exact hlow.2 child
        (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hS, hchildD⟩,
          (M.mem_ancestorsOf anchor child).mpr hrest⟩)
        (M.precedes_of_parent hparent)
    exact Or.inr ⟨child, Finset.mem_sdiff.mpr ⟨hchildD, hchildS⟩, hparent⟩

/-- If the anchor still survives, it is the first lower atom cut in its
ancestor phase. This follows from the actual lowest-choice test. -/
theorem toyTwoConn_lowest_eq_surviving_anchor (M : RawIncidence)
    {S D : Finset M.Atom} {anchor atom : M.Atom}
    (hanchor : anchor ∈ S ∩ D)
    (hlow : M.IsLowestIn ((S ∩ D) ∩ M.ancestorsOf anchor) atom) : atom = anchor := by
  have hancestor := (M.mem_ancestorsOf anchor atom).mp (Finset.mem_inter.mp hlow.1).2
  rcases (M.isAncestor_iff_eq_or_precedes atom anchor).mp hancestor with heq | hbefore
  · exact heq.symm
  · exact False.elim (hlow.2 anchor
      (Finset.mem_inter.mpr ⟨hanchor, M.self_mem_ancestorsOf anchor⟩) hbefore)

/-- Adding the next selected lower atom preserves connectedness of the
already removed lower set, once the anchor has a boundary to that set.
The boundary premise is a local source choice condition, not a count. -/
theorem toyTwoConn_removed_connected_next (M : RawIncidence)
    {S U D : Finset M.Atom} (hcover : U ∪ D = Finset.univ)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hconnected : (M.bondSimpleGraph (D \ S)).Preconnected)
    {anchor atom : M.Atom}
    (hanchor : atom = anchor → D \ S = ∅ ∨ ∃ b ∈ D \ S, M.BondAdjacent b anchor)
    (hlow : M.IsLowestIn ((S ∩ D) ∩ M.ancestorsOf anchor) atom) :
    (M.bondSimpleGraph ((D \ S) ∪ {atom})).Preconnected := by
  have hsingle : (M.bondSimpleGraph {atom}).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  by_cases hempty : D \ S = ∅
  · rw [hempty, Finset.empty_union]
    exact hsingle
  · obtain ⟨b, hb, hba⟩ : ∃ b ∈ D \ S, M.BondAdjacent b atom := by
      rcases M.toyTwoConn_lowest_ancestor_or_missing_child hcover hreverse hlow with heq | ⟨b, hb, hab⟩
      · rcases hanchor heq with hzero | ⟨b, hb, hba⟩
        · exact False.elim (hempty hzero)
        · exact ⟨b, hb, heq.symm ▸ hba⟩
      · exact ⟨b, hb, Or.inr hab⟩
    exact toy_union_preconnected_of_bond hconnected hsingle hb (Finset.mem_singleton_self atom) hba

end Boltzmann.Molecule.RawIncidence
