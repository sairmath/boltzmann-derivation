module

public import Boltzmann.Molecule.Cutting.ToyLayerSource

/-!
# Section 11's empty initial-link support has no link identities

The printed `H0 = ∅` hypothesis concerns every line involved in an initial
link. Each actual link has a nonempty unordered endpoint pair, so the existing
pointwise exclusion of linked lines eliminates the entire link carrier. Thus
the Section 11 specialization has no cross-part links to discard after a cut.
This does not impose a zero-link hypothesis on general Definition 8.3 cuts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

/-- The original empty canonical `H0` condition implies that the literal
initial-link identity carrier is empty. -/
theorem toy_linkCount_zero_of_empty_initialLinkLabelSet (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅) : M.data.incidence.linkCount = 0 := by
  classical
  have noLink (link : M.data.incidence.Link) : False := by
    have pairNonempty (pair : Sym2 M.data.incidence.BottomEnd) : ∃ endEdge, endEdge ∈ pair := by
      induction pair using Sym2.inductionOn with
      | hf first second => exact ⟨first, by simp⟩
    obtain ⟨edge, member⟩ := pairNonempty (M.data.links.linkEnds link)
    apply M.toy_no_initialLink_of_empty hH0 (M.data.incidence.lineOfEdge edge.val)
    refine ⟨link, ?_⟩
    exact (M.data.links.lineIncident_iff_exists_end M.wellFormed.lineEndWellFormed
      link _).mpr ⟨edge, member, rfl⟩
  rw [← M.data.incidence.card_linkFinset]
  exact Finset.card_eq_zero.mpr
    (Finset.eq_empty_of_forall_notMem fun link _ => noLink link)

end Boltzmann.Molecule.LabeledMolecule
