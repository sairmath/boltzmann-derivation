module

public import Boltzmann.Molecule.Cutting.ToyLayerBottomCyclePaths
public import Boltzmann.Molecule.Cutting.ToyLayerBonds

/-!
# Line-owned paths for the actual first-entry construction

Connectivity here retains each original bond and can therefore be restricted
to a specified edge subgraph. The selected atom carrier is any interval
convex in the original physical-layer order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

private theorem toy_entry_prefix_kept (data : LayerData M)
    (hdata : data.WellFormed) (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom)
    (hconvex : ∀ first last middle : M.Atom, first ∈ A → last ∈ A →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 → middle ∈ A)
    (line : M.Line) (kept : Finset (M.BondIn orientation A))
    (hkept : ∀ bond : M.BondIn orientation A, M.lineOfEdge bond.1.1 = line → bond ∈ kept)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (howner : M.lineOfEdge incoming = line)
    {last : M.Atom} (hlast : last ∈ walk.atoms) (hstartA : start ∈ A) (hlastA : last ∈ A) :
    ((M.inducedBondMultigraph orientation A).edgeSubgraph kept).SameComponent
      ⟨start, hstartA⟩ ⟨last, hlastA⟩ := by
  induction walk with
  | @finish incoming top atom serial =>
      have heq : last = atom := by simpa using hlast
      subst last
      exact Relation.EqvGen.refl _
  | @step incoming bond top child parent serial via rest ih =>
      rcases List.mem_cons.mp hlast with heq | hrest
      · subst last
        exact Relation.EqvGen.refl _
      · have hparentLast : (data.atomLayer parent).1 ≤ (data.atomLayer last).1 := by
          obtain ⟨tail, htail⟩ := rest.exists_atoms_tail
          have hpairs := rest.atoms_layerPairwise data hdata.parentLayersMonotone
          rw [htail, List.pairwise_cons] at hpairs
          rw [htail, List.mem_cons] at hrest
          rcases hrest with rfl | hmem
          · exact le_rfl
          · exact hpairs.1 last hmem
        have hparentA := hconvex child last parent hstartA hlastA
          (hdata.parentLayersMonotone ⟨bond, via⟩) hparentLast
        let actual : M.BondEdge := ⟨bond, via.1⟩
        have hparent : orientation.parentAtom actual = parent :=
          (orientation.eq_parentAtom_of_parentVia via).symm
        have hchild : orientation.childAtom actual = child :=
          (orientation.eq_childAtom_of_parentVia via).symm
        let internal : M.BondIn orientation A :=
          ⟨actual, (M.mem_bondsWithin _ _ _).mpr ⟨hparent ▸ hparentA, hchild ▸ hstartA⟩⟩
        have hbondOwner : M.lineOfEdge bond = line := serial.2.2.symm.trans howner
        have hstep : ((M.inducedBondMultigraph orientation A).edgeSubgraph kept).Adjacent
            ⟨child, hstartA⟩ ⟨parent, hparentA⟩ := by
          refine ⟨⟨internal, hkept internal hbondOwner⟩, ?_⟩
          apply (M.inducedBondMultigraph_connects_iff orientation _ internal _ _).mpr
          exact Or.inr ⟨hparent, hchild⟩
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
          (ih hbondOwner hrest hparentA)

private theorem toy_entry_traversal_kept (data : LayerData M)
    (hdata : data.WellFormed) (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom)
    (hconvex : ∀ first last middle : M.Atom, first ∈ A → last ∈ A →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 → middle ∈ A)
    (line : M.Line) (kept : Finset (M.BondIn orientation A))
    (hkept : ∀ bond : M.BondIn orientation A, M.lineOfEdge bond.1.1 = line → bond ∈ kept)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (howner : M.lineOfEdge incoming = line)
    (first second : M.AtomIn A)
    (hfirst : first.1 ∈ walk.atoms) (hsecond : second.1 ∈ walk.atoms) :
    ((M.inducedBondMultigraph orientation A).edgeSubgraph kept).SameComponent first second := by
  induction walk with
  | @finish incoming top atom serial =>
      have hf : first.1 = atom := by simpa using hfirst
      have hs : second.1 = atom := by simpa using hsecond
      have heq : first = second := Subtype.ext (hf.trans hs.symm)
      subst second
      exact Relation.EqvGen.refl _
  | @step incoming bond top child parent serial via rest ih =>
      rcases List.mem_cons.mp hfirst with hf | hf
      · have hc : child ∈ A := hf ▸ first.2
        have hconn := data.toy_entry_prefix_kept hdata orientation A hconvex line kept hkept
          (.step serial via rest) howner hsecond hc second.2
        exact (show (⟨child, hc⟩ : M.AtomIn A) = first from Subtype.ext hf.symm) ▸ hconn
      · rcases List.mem_cons.mp hsecond with hs | hs
        · have hc : child ∈ A := hs ▸ second.2
          have hconn := data.toy_entry_prefix_kept hdata orientation A hconvex line kept hkept
            (.step serial via rest) howner (List.mem_cons_of_mem _ hf) hc first.2
          exact (show (⟨child, hc⟩ : M.AtomIn A) = second from Subtype.ext hs.symm) ▸
            Relation.EqvGen.symm _ _ hconn
        · exact ih (serial.2.2.symm.trans howner) hf hs

/-- Exact same-line paths in any convex layer carrier use only bonds owned
by the original line. The edge subgraph may therefore delete other lines'
bonds without changing this constructed connection. -/
theorem toy_sameLine_kept_connected_of_layer_convex (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom)
    (hconvex : ∀ first last middle : M.Atom, first ∈ A → last ∈ A →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 → middle ∈ A)
    (line : M.Line) (kept : Finset (M.BondIn orientation A))
    (hkept : ∀ bond : M.BondIn orientation A, M.lineOfEdge bond.1.1 = line → bond ∈ kept)
    (first second : M.AtomIn A)
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    ((M.inducedBondMultigraph orientation A).edgeSubgraph kept).SameComponent first second := by
  rcases hpath.formsPath line with hempty | ⟨_, _, start, walk, _, _, hwalk⟩
  · have hf := (M.mem_atomsOnLine line first.1).mpr hfirst
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty.1] at hf
    exact False.elim (Finset.notMem_empty _ hf)
  · exact data.toy_entry_traversal_kept hdata orientation A hconvex line kept hkept
      walk (hpath.lineEnds.lineOfEdge_bottomEndOf line) first second
      (List.mem_toFinset.mp (M.atomsOnLine_subset_traversal_atoms hpath line walk hwalk
        ((M.mem_atomsOnLine line first.1).mpr hfirst)))
      (List.mem_toFinset.mp (M.atomsOnLine_subset_traversal_atoms hpath line walk hwalk
        ((M.mem_atomsOnLine line second.1).mpr hsecond)))

end
end Boltzmann.Molecule.LayerData
