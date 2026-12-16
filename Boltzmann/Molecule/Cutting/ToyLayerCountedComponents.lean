module

public import Boltzmann.Molecule.Cutting.ToyLayerPaths

/-!
# Actual component ownership in the slab defining v-star

The component witnesses used by Definition 11.23(2) are unique for each
original particle line. This follows from its actual oriented traversal
inside `[lower, upper)`, not from component or line cardinalities.

The transport results retain the original component quotient, line identities,
and atom-incidence witnesses. They make no counting claim and do not replace
the exact paired-bond conclusion of Proposition 11.24 by a deficit estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

variable {M : RawIncidence}

/-- A line meets at most one actual component of the half-open connection slab. -/
theorem toyConnection_component_unique (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) {line : M.Line}
    {first second : (M.inducedBondMultigraph orientation
      (data.toyConnectionAtoms lower upper)).Component}
    (hfirst : data.LineMeetsToyComponent orientation
      (data.toyConnectionAtoms lower upper) first line)
    (hsecond : data.LineMeetsToyComponent orientation
      (data.toyConnectionAtoms lower upper) second line) :
    first = second := by
  obtain ⟨a, ha, haline⟩ := hfirst
  obtain ⟨b, hb, hbline⟩ := hsecond
  have hsame := data.toyConnection_sameLine_connected hdata hpath
    lower upper line a b haline hbline
  have heq := ((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mpr
    ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr hsame)
  exact ha.symm.trans (heq.trans hb)

/-- A connection transports actual intersection with the same slab component. -/
theorem toyConnection_lineMeets_of_connected (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) {first second : M.Line}
    {component : (M.inducedBondMultigraph orientation
      (data.toyConnectionAtoms lower upper)).Component}
    (hconn : M.LinesConnectedVia (data.toyConnectionAtoms lower upper) first second)
    (hmeets : data.LineMeetsToyComponent orientation
      (data.toyConnectionAtoms lower upper) component second) :
    data.LineMeetsToyComponent orientation
      (data.toyConnectionAtoms lower upper) component first := by
  obtain ⟨a, b, ha, hb, haline, hbline, hab⟩ := hconn
  have habComponent :=
    ((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr hab)
  have hbComponent := data.toyConnection_component_unique hdata hpath orientation lower upper
    (show data.LineMeetsToyComponent orientation _
      ((M.inducedBondMultigraph orientation _).componentOf ⟨b, hb⟩) second from
        ⟨⟨b, hb⟩, rfl, hbline⟩) hmeets
  exact ⟨⟨a, ha⟩, habComponent.trans hbComponent, haline⟩

/-- For two displayed intersection witnesses, line connectivity is exactly
equality of their existing actual slab components. -/
theorem toyConnection_linesConnected_iff_component_eq (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower upper : AtomLayer data.bounds) {first second : M.Line}
    {firstComponent secondComponent : (M.inducedBondMultigraph orientation
      (data.toyConnectionAtoms lower upper)).Component}
    (hfirst : data.LineMeetsToyComponent orientation
      (data.toyConnectionAtoms lower upper) firstComponent first)
    (hsecond : data.LineMeetsToyComponent orientation
      (data.toyConnectionAtoms lower upper) secondComponent second) :
    M.LinesConnectedVia (data.toyConnectionAtoms lower upper) first second ↔
      firstComponent = secondComponent := by
  constructor
  · intro hconn
    exact data.toyConnection_component_unique hdata hpath orientation lower upper hfirst
      (data.toyConnection_lineMeets_of_connected hdata hpath orientation lower upper
        hconn hsecond)
  · intro heq
    obtain ⟨a, ha, haline⟩ := hfirst
    obtain ⟨b, hb, hbline⟩ := hsecond
    refine ⟨a.1, b.1, a.2, b.2, haline, hbline, ?_⟩
    exact (M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mp
      (((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mp
        (ha.trans (heq.trans hb.symm)))

end
end Boltzmann.Molecule.LayerData
