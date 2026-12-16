module

public import Boltzmann.Molecule.Cutting.ToyLineCycle
public import Boltzmann.Molecule.Cutting.ToyLayerEntryPaths

/-!
# A bond closed by a different original particle line

An original bond whose two atoms lie on a different original line has an
alternative endpoint path: that line's actual traversal uses only bonds
with its own owner. Erasing the displayed bond therefore keeps this path.
The original line-cycle predicate follows in the same layer-convex atom
carrier, without an assumed circuit or a global rank identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

variable {M : RawIncidence}

/-- A different owner's actual same-line traversal closes the displayed
bond into a cycle in its own induced component. -/
theorem toy_lineConnectedToCycleWithin_of_other_owner (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (hconvex : ∀ first last middle : M.Atom, first ∈ A → last ∈ A →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 → middle ∈ A)
    (edge : M.BondIn orientation A) (first second : M.AtomIn A)
    (hconnects : (M.inducedBondMultigraph orientation A).Connects edge first second)
    (other root : M.Line) (howner : M.lineOfEdge edge.1.1 ≠ other)
    (hfirst : M.AtomOnLine first.1 other) (hsecond : M.AtomOnLine second.1 other)
    (hroot : M.AtomOnLine first.1 root) :
    M.LineConnectedToCycleWithin orientation A root := by
  classical
  have hkept : ∀ bond : M.BondIn orientation A, M.lineOfEdge bond.1.1 = other →
      bond ∈ Finset.univ.erase edge := by
    intro bond hline
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    exact howner (heq ▸ hline)
  have hconnection := data.toy_sameLine_kept_connected_of_layer_convex hdata hpath
    orientation A hconvex other (Finset.univ.erase edge) hkept first second hfirst hsecond
  exact data.toy_lineConnectedToCycleWithin_of_erase_connected orientation A
    edge first second hconnects hconnection root hroot

end
end Boltzmann.Molecule.LayerData
