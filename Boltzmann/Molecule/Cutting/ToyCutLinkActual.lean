module

public import Boltzmann.Molecule.Cutting.ToyCutLayerActual
public import Boltzmann.Molecule.Cutting.ToyCutLinkData

/-!
# All original initial links on the actual complete cut

The literal link carrier is unchanged by the complete cut and its serial
relining. Every original unordered pair is mapped through the actual retained
bottom ends, including empty ends and pairs between the two cut parts. These
are the global inherited links; a component restriction's internal links do
not replace this global pair data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Original link identities with their actual retained bottom-end pairs
on the complete cut's new serial lines. -/
def toyCutLinks (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) :
    InitialLinkData (data.incidence.toyCutRaw A).toyCutReline :=
  data.links.toyCutTransport (Equiv.refl _)
    (data.incidence.toyCutBottomEndEmbedding A hdata.linePathWellFormed)

/-- Each original link retains its entire unordered endpoint pair. -/
@[simp] theorem toyCutLinks_linkEnds (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (link : data.incidence.Link) :
    (data.toyCutLinks hdata A).linkEnds link =
      Sym2.map (data.incidence.toyCutBottomEndEmbedding A hdata.linePathWellFormed)
        (data.links.linkEnds link) := rfl

/-- The actual complete cut satisfies all original initial-link conditions.
The endpoint-start condition uses the proved retained-end layer identity. -/
theorem toyCutLinks_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) :
    (data.toyCutLinks hdata A).WellFormed (data.toyCutLayers hdata A) := by
  apply InitialLinkData.toyCutTransport_wellFormed (N := data.incidence.toyCutIncidence A)
    data.links (Equiv.refl _)
    (data.incidence.toyCutBottomEndEmbedding A hdata.linePathWellFormed)
    data.layers (data.toyCutLayers hdata A) hdata.initialLinkWellFormed rfl
  intro edge
  exact congrArg Subtype.val (data.toyCutLayers_start_retained hdata A edge)

end
end Boltzmann.Molecule.MoleculeData
