module

public import Boltzmann.Molecule.Definition83GeneralCutSelection
public import Boltzmann.Molecule.Cutting.SegmentSaturation

/-!
# The selected carrier in the actual general-cut incidence

The actual general cut has no bond crossing its selection boundary. Every
maximal ov-segment lies in one bond component, so a segment incident to a
selected atom stays entirely in the selected carrier. Restricting this new
incidence to that carrier therefore leaves its selected port forms and
degrees unchanged.

All segments and port forms here belong to the constructed general-cut
incidence. These statements do not compare them with a legacy cut state
of the original incidence or prescribe any later cutting sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath OvSegment.GeneralCutSelection

variable {M : RawIncidence}

/-- A selected port's actual new maximal segment contains only selected
atoms. The component closure follows from the constructed cut itself. -/
theorem p1218_selectedCut_segmentIntact
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.SegmentIntact A (N.portEdge p) := by
  let N := generalCutIncidence hpath hacyclic A
  have path : N.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic A
  change N.segmentAtoms (N.portEdge p) ⊆ A
  intro a ha
  have atPort : N.portAtom p ∈ N.segmentAtoms (N.portEdge p) :=
    N.portAtom_mem_segmentAtoms p
  have connected := N.sat_segmentAtoms_sameBondComponent
    path.bondOrientation path.nonemptyEndArity path.emptyEndArity
    (S := Finset.univ) (fun _ _ => Finset.mem_univ _) atPort ha
  have same := generalCutIncidence_sameBondComponentWithin_selection_iff
    hpath hacyclic A Finset.univ
    ⟨N.portAtom p, Finset.mem_univ _⟩ ⟨a, Finset.mem_univ _⟩ connected
  exact same.mp hp

/-- Restricting the new incidence to the selected side changes none of
the actual edge forms at its selected ports. -/
theorem p1218_selectedCut_portForm
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.portForm A p = N.edgeForm (N.portEdge p) := by
  let N := generalCutIncidence hpath hacyclic A
  exact N.portForm_of_intact (p1218_selectedCut_segmentIntact hpath hacyclic A hp)

/-- A selected atom has the same degree in the selected carrier and in
the whole actual general-cut incidence. -/
theorem p1218_selectedCut_degree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A : Finset M.Atom) {a : M.Atom} (ha : a ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.degreeIn A a = N.degreeIn Finset.univ a := by
  let N := generalCutIncidence hpath hacyclic A
  change N.degreeIn A a = N.degreeIn Finset.univ a
  unfold degreeIn
  congr 1
  ext p
  rw [N.mem_nonFixedPortsIn, N.mem_nonFixedPortsIn]
  refine and_congr_right fun hp => ?_
  have selected : M.portAtom p ∈ A := by
    change N.portAtom p ∈ A
    rw [hp]
    exact ha
  have form : N.portForm A p = N.edgeForm (N.portEdge p) :=
    p1218_selectedCut_portForm hpath hacyclic A selected
  rw [form, N.portForm_univ p]

end Boltzmann.Molecule.RawIncidence
