module

public import Boltzmann.HardSphere.Equation571CanonicalInitialForest

/-!
# Genuine initial-link support and the singleton obstruction

Source: the forest on precisely H0 following equation (5.71), printed
page 54, and Proposition 10.1, printed pages 95--96. The existing canonical
forest uses every original link identity and its actual physical labels.
Loop exclusion and the impossibility of singleton support follow from that
actual forest, not from an extra support restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section

theorem originalInitialForest_loopFree {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0)
    (edge : forest.Edge) : ¬ edge.1.IsDiag := by
  let graph := equation571InitialPairGraph forest.pairs
  let certificate := graph.rankedForestCertificateOfForest forest.forest
  have endpoints := certificate.connects edge
  change edge.1 = Sym2.mk (certificate.edgeParent edge) (certificate.edgeChild edge)
    at endpoints
  intro diagonal
  rw [endpoints, Sym2.mk_isDiag_iff] at diagonal
  have decreases := certificate.rank_decreases edge
  rw [diagonal] at decreases
  exact (lt_irrefl _ decreases)

/-- A genuine supported vertex has a different incident vertex. This is
derived from actual link incidence together with the original forest. -/
theorem originalInitialForest_exists_other {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0)
    (vertex : Equation571InitialVertex H0) :
    ∃ other : Equation571InitialVertex H0,
      other ≠ vertex ∧ Sym2.mk vertex other ∈ forest.pairs := by
  obtain ⟨pair, belongs, incident⟩ := forest.fullSupport vertex
  obtain ⟨other, equal⟩ := Sym2.mem_iff_exists.mp incident
  refine ⟨other, ?_, equal ▸ belongs⟩
  intro same
  have diagonal : pair.IsDiag := by rw [equal, same]; exact Sym2.mk_isDiag_iff.mpr rfl
  exact originalInitialForest_loopFree forest ⟨pair, belongs⟩ diagonal

theorem originalInitialForest_not_singleton {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0) : H0.card ≠ 1 := by
  intro one
  have carrierOne : Fintype.card (Equation571InitialVertex H0) = 1 := by
    simpa only [Equation571InitialVertex, Fintype.card_coe] using one
  obtain ⟨vertex, unique⟩ := Fintype.card_eq_one_iff.mp carrierOne
  obtain ⟨other, distinct, _belongs⟩ := originalInitialForest_exists_other forest vertex
  exact distinct (unique other)

/-- The actual molecule adapter excludes singleton support without changing
the original predicate or silently assuming two supported particles. -/
theorem actualInitialLinkSupport_not_singleton
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    (initialLinkLabelSet M).card ≠ 1 :=
  originalInitialForest_not_singleton (equation571CanonicalInitialForest M lowest forest)

/-- Complete product transport for the OLD literal links. This bridge makes
no isomorphism claim between the old forest and a replacement path forest. -/
theorem originalInitialLink_product_on_exactSupport
    {R : Type*} [CommMonoid R]
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (contribution : Sym2 M.data.incidence.Line → R) :
    (∏ link : M.data.incidence.Link,
      contribution (M.data.links.linkLines M.wellFormed.lineEndWellFormed link)) =
    ∏ edge : {pair : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) //
      pair ∈ equation571CanonicalInitialLinkPairs M},
      contribution (Sym2.map
        (fun vertex => (equation571InitialSupportBottomLineEmbedding M lowest vertex).1)
        edge.1) := by
  apply Fintype.prod_equiv (equation571RawLinkEquivCanonicalInitialPair M)
  intro link
  congr 1
  exact equation571CanonicalInitialLinkPair_map_line M lowest link

end

end Boltzmann.Molecule.Section10
