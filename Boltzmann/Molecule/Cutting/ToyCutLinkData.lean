module

public import Boltzmann.Molecule.InitialLink

/-!
# All initial links retained by a cut

A Definition 8.3 cut retains the original bottom ends, although their serial
line owners may change. Transporting each original unordered endpoint pair
through the actual bottom-end embedding therefore retains every original
link, including links crossing the free/fixed atom partition and links at
empty ends. This construction does not identify the result with a disjoint
union of two independently linked molecules.

The link equivalence retains every original link identity. Well-formedness
uses the inherited lower layer bound and start layers at the retained bottom
ends; it does not require a bijection between old and new particle lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialLinkData

variable {M N : RawIncidence}

/-- Retain every original initial link at the actual copied bottom ends. -/
def toyCutTransport (links : InitialLinkData M) (linkNames : M.Link ≃ N.Link)
    (bottomEnds : M.BottomEnd ↪ N.BottomEnd) : InitialLinkData N where
  linkEnds link := Sym2.map bottomEnds (links.linkEnds (linkNames.symm link))

/-- The actual target pair of a named source link is its original unordered
pair with both bottom ends mapped; multiplicity and diagonal pairs are kept. -/
@[simp] theorem toyCutTransport_linkEnds (links : InitialLinkData M)
    (linkNames : M.Link ≃ N.Link) (bottomEnds : M.BottomEnd ↪ N.BottomEnd)
    (link : M.Link) :
    (links.toyCutTransport linkNames bottomEnds).linkEnds (linkNames link) =
      Sym2.map bottomEnds (links.linkEnds link) := by
  simp only [toyCutTransport, Equiv.symm_apply_apply]

/-- All original initial-link conditions survive an injective actual bottom
end transport preserving the endpoint start layer and lower layer bound.
No source link is discarded, including links between the two cut parts. -/
theorem toyCutTransport_wellFormed (links : InitialLinkData M)
    (linkNames : M.Link ≃ N.Link) (bottomEnds : M.BottomEnd ↪ N.BottomEnd)
    (sourceLayers : LayerData M) (targetLayers : LayerData N)
    (hlinks : links.WellFormed sourceLayers)
    (hlower : targetLayers.bounds.ellLo = sourceLayers.bounds.ellLo)
    (hstart : ∀ edge : M.BottomEnd,
      (targetLayers.startLayerOfBottomEnd (bottomEnds edge)).val =
        (sourceLayers.startLayerOfBottomEnd edge).val) :
    (links.toyCutTransport linkNames bottomEnds).WellFormed targetLayers where
  linkEnds_injective := by
    intro first second equal
    apply linkNames.symm.injective
    apply hlinks.linkEnds_injective
    exact Sym2.map.injective bottomEnds.injective equal
  ellLo_eq_one := by
    intro link
    exact hlower.trans (hlinks.ellLo_eq_one (linkNames.symm link))
  endpoints_start_at_one := by
    intro link edge incident
    change edge ∈ Sym2.map bottomEnds (links.linkEnds (linkNames.symm link)) at incident
    obtain ⟨original, horiginal, rfl⟩ := Sym2.mem_map.mp incident
    change (targetLayers.startLayerOfBottomEnd (bottomEnds original)).val = 1
    rw [hstart]
    exact hlinks.endpoints_start_at_one (linkNames.symm link) original horiginal

end Boltzmann.Molecule.InitialLinkData
