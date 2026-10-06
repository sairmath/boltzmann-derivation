module

public import Boltzmann.Molecule.Cutting.OvSegmentIndexedEndpoints

/-!
# Literal original bond-port coordinates

Each original bond of an ov-segment has its original bottom and top port.
The resulting equivalence uses the original `M.Port` subtype, not a new port
carrier with only the same cardinality. Its inverse reads the port's actual
edge and actual side. Original bond membership is supplied by the subtype
witness; port recovery follows from the certified unique side fiber of the
bond, not from an assumed port bijection.

Only the original line-path certificate is used. There is no nonemptiness,
maximality, parent-acyclicity, atom-selection, or cut-output premise. Empty
original bond carriers give empty original bond-port carriers. These are
source incidence coordinates, not a standalone general-cut output molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

noncomputable section

variable {M : RawIncidence}

/-- Literal source ports incident to a bond in the original segment. -/
abbrev OriginalBondPort (segment : M.OvSegment) :=
  {port : M.Port // ∃ bond : OriginalBond segment, M.portEdge port = bond.val.val}

/-- Read the original bond from the port's actual edge identity. The
existential carrier witness is used only to prove its form and membership. -/
def originalBondAtPort (segment : M.OvSegment) (port : OriginalBondPort segment) :
    OriginalBond segment := by
  let actual : M.BondEdge := ⟨M.portEdge port.val, by
    obtain ⟨bond, edgeEq⟩ := port.property
    rw [edgeEq]
    exact bond.val.property⟩
  refine ⟨actual, ?_⟩
  apply (mem_bondsInSegment segment actual).mpr
  change M.portEdge port.val ∈ segment.edges
  obtain ⟨bond, edgeEq⟩ := port.property
  rw [edgeEq]
  exact (mem_bondsInSegment segment bond.val).mp bond.property

/-- The inverse source-edge reader is literally the input port's edge. -/
theorem originalBondAtPort_edge (segment : M.OvSegment)
    (port : OriginalBondPort segment) :
    (originalBondAtPort segment port).val.val = M.portEdge port.val := rfl

/-- The actual original side port of each original bond, as a source-port
subtype retaining the same raw port identity. -/
def originalBondSideToPort (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (coordinate : OriginalBond segment × Side) : OriginalBondPort segment :=
  ⟨hpath.bondOrientation.portOnSide coordinate.1.val coordinate.2,
    coordinate.1, hpath.bondOrientation.portEdge_portOnSide coordinate.1.val coordinate.2⟩

/-- Original edge labels are unchanged by the port-coordinate map. -/
theorem originalBondSideToPort_edge (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (coordinate : OriginalBond segment × Side) :
    M.portEdge (originalBondSideToPort hpath segment coordinate).val = coordinate.1.val.val :=
  hpath.bondOrientation.portEdge_portOnSide coordinate.1.val coordinate.2

/-- Original local sides are unchanged by the port-coordinate map. -/
theorem originalBondSideToPort_side (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (coordinate : OriginalBond segment × Side) :
    M.portSide (originalBondSideToPort hpath segment coordinate).val = coordinate.2 :=
  hpath.bondOrientation.portSide_portOnSide coordinate.1.val coordinate.2

/-- A bottom coordinate is the actual original parent atom. -/
theorem originalBondSideToPort_bottom_atom (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (bond : OriginalBond segment) :
    M.portAtom (originalBondSideToPort hpath segment (bond, .bottom)).val =
      hpath.bondOrientation.parentAtom bond.val := rfl

/-- A top coordinate is the actual original child atom, not its parent. -/
theorem originalBondSideToPort_top_atom (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (bond : OriginalBond segment) :
    M.portAtom (originalBondSideToPort hpath segment (bond, .top)).val =
      hpath.bondOrientation.childAtom bond.val := rfl

/-- Exact recovery of a source port from its edge and side. The proof uses
the genuine cardinal-one side fiber supplied by bond orientation. -/
theorem portOnSide_originalBondAtPort (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (port : OriginalBondPort segment) :
    hpath.bondOrientation.portOnSide (originalBondAtPort segment port).val
      (M.portSide port.val) = port.val := by
  classical
  let bond := (originalBondAtPort segment port).val
  have arity : (M.portsOfEdgeOnSide bond.val (M.portSide port.val)).card = 1 := by
    cases side : M.portSide port.val with
    | bottom => exact hpath.bondOrientation.bottomPort_card bond.val bond.property
    | top => exact hpath.bondOrientation.topPort_card bond.val bond.property
  apply (Finset.card_eq_one_iff_existsUnique.mp arity).unique
  · exact hpath.bondOrientation.portOnSide_mem bond (M.portSide port.val)
  · exact (M.mem_portsOfEdgeOnSide bond.val (M.portSide port.val) port.val).mpr
      ⟨(originalBondAtPort_edge segment port).symm, rfl⟩

/-- Inverse coordinates read the same original source edge and local side. -/
def originalBondPortToSide (segment : M.OvSegment) (port : OriginalBondPort segment) :
    OriginalBond segment × Side :=
  (originalBondAtPort segment port, M.portSide port.val)

/-- Exact left inverse, proved by literal edge and side identities. -/
theorem originalBondPortToSide_toPort (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (coordinate : OriginalBond segment × Side) :
    originalBondPortToSide segment (originalBondSideToPort hpath segment coordinate) =
      coordinate := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact originalBondSideToPort_edge hpath segment coordinate
  · exact originalBondSideToPort_side hpath segment coordinate

/-- Exact right inverse, using port identity from the genuine side arity. -/
theorem originalBondSideToPort_toSide (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (port : OriginalBondPort segment) :
    originalBondSideToPort hpath segment (originalBondPortToSide segment port) = port := by
  apply Subtype.ext
  exact portOnSide_originalBondAtPort hpath segment port

/-- The exact source-bond/side to original-port equivalence, including the
empty bond carrier and preserving every raw port identity. -/
def originalBondPortEquiv (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    (OriginalBond segment × Side) ≃ OriginalBondPort segment where
  toFun := originalBondSideToPort hpath segment
  invFun := originalBondPortToSide segment
  left_inv := originalBondPortToSide_toPort hpath segment
  right_inv := originalBondSideToPort_toSide hpath segment

/-- No two distinct original bond/side coordinates denote the same port. -/
theorem originalBondSideToPort_injective (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) : Function.Injective (originalBondSideToPort hpath segment) :=
  (originalBondPortEquiv hpath segment).injective

/-- Every actual port incident to an original bond is obtained, with its
real source edge and side, not merely counted. -/
theorem originalBondSideToPort_surjective (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) : Function.Surjective (originalBondSideToPort hpath segment) :=
  (originalBondPortEquiv hpath segment).surjective

/-- The displayed equivalence uses exactly the required original port map. -/
theorem originalBondPortEquiv_apply_val (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (bond : OriginalBond segment) (side : Side) :
    (originalBondPortEquiv hpath segment (bond, side)).val =
      hpath.bondOrientation.portOnSide bond.val side := rfl

/-- Its inverse reads the actual source port side without any relabeling. -/
theorem originalBondPortEquiv_symm_side (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (port : OriginalBondPort segment) :
    ((originalBondPortEquiv hpath segment).symm port).2 = M.portSide port.val := rfl

/-- Its inverse reads the actual source edge, not just an equivalent bond. -/
theorem originalBondPortEquiv_symm_edge (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (port : OriginalBondPort segment) :
    ((originalBondPortEquiv hpath segment).symm port).1.val.val = M.portEdge port.val := rfl

/-- With no original bonds there are no source ports in this carrier. -/
theorem no_originalBondPort_of_bonds_empty (segment : M.OvSegment)
    (empty : segment.bondsInSegment = ∅) (port : OriginalBondPort segment) : False := by
  obtain ⟨bond, _⟩ := port.property
  have nonempty : segment.bondsInSegment.Nonempty := ⟨bond.val, bond.property⟩
  rw [empty] at nonempty
  exact Finset.not_nonempty_empty nonempty

end
end Boltzmann.Molecule.RawIncidence.OvSegment
