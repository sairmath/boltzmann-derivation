module

public import Boltzmann.Molecule.Cutting.Section15Select2MacroGraph
public import Boltzmann.Molecule.Cutting.Section15Select2MacroMap

/-!
# Section 15: exact original rank inside the actual SELECT2 macro

Locked source: arXiv:2408.07818v3, Proposition 15.8 and Definition 15.9
Option 2(2), pages 183--184. Compose the constructed free-output map with
the original-bond decoder, then restrict that same graph isomorphism to
each specified original subset `B ⊆ A`. Both induced graphs retain all bond
identities. Their Definition-3.13 ranks therefore agree exactly, including
for disconnected carriers, empty subsets, and parallel bonds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
  (A : Finset M.Atom) (hAS : A ⊆ S) (orientation : M.BondOrientationWellFormed)

/-- The actual well-formed macro supplies its own bond orientation. -/
theorem section15Select2MacroOrientation :
    (M.section15Select2Macro S stateMap wf A).incidence.BondOrientationWellFormed :=
  (M.section15Select2Macro_wellFormed S stateMap wf A).bondOrientation

/-- The actual macro and the original induced atom/bond graph are exactly
isomorphic. Extra empty target edges never enter either bond carrier. -/
def section15Select2MacroBondGraphIso :
    FiniteUndirectedMultigraphIso
      ((M.section15Select2Macro S stateMap wf A).incidence.atomBondMultigraph
        (M.section15Select2MacroOrientation S stateMap wf A))
      (M.inducedBondMultigraph orientation A) :=
  ((M.section15Select2MacroMap S stateMap path allC wf A hAS).section15BondGraphIso
    (M.section15RefinementPiece_bondOrientation allC orientation S A)
    (M.section15Select2MacroOrientation S stateMap wf A)).symm.trans
      (M.section15RefinementBondGraphIso path allC orientation hAS)

/-- The graph's atom map is exactly the already constructed macro decoder. -/
theorem section15Select2MacroBondGraphIso_vertices :
    (M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS orientation).vertexEquiv =
      M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS := rfl

/-- Actual selected macro atoms and the same original selected atoms. -/
def section15Select2MacroSelectedAtomEquiv (B : Finset M.Atom) (hBA : B ⊆ A) :
    (M.section15Select2Macro S stateMap wf A).incidence.AtomIn
      (M.section15Select2MacroSelection S stateMap path allC wf A hAS B) ≃ M.AtomIn B where
  toFun n := ⟨(M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n.val).val,
    (M.mem_section15Select2MacroSelection S stateMap path allC wf A hAS B n.val).mp n.property⟩
  invFun n := ⟨(M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS).symm
    ⟨n.val, hBA n.property⟩, by
      apply (M.mem_section15Select2MacroSelection S stateMap path allC wf A hAS B _).mpr
      simpa only [Equiv.apply_symm_apply] using n.property⟩
  left_inv n := by
    apply Subtype.ext
    exact (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS).symm_apply_apply n.val
  right_inv n := by
    apply Subtype.ext
    exact congrArg (fun a : M.AtomIn A => a.val)
      ((M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS).apply_symm_apply
        ⟨n.val, hBA n.property⟩)

/-- Membership of a literal macro bond in a selected induced graph is
equivalent to membership of its same decoded original bond. -/
theorem section15Select2MacroBondGraphIso_bond_mem (B : Finset M.Atom)
    (e : (M.section15Select2Macro S stateMap wf A).incidence.BondEdge) :
    e ∈ (M.section15Select2Macro S stateMap wf A).incidence.bondsWithin
      (M.section15Select2MacroOrientation S stateMap wf A)
      (M.section15Select2MacroSelection S stateMap path allC wf A hAS B) ↔
      ((M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS orientation).edgeEquiv e).val
        ∈ M.bondsWithin orientation B := by
  let iso := M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS orientation
  have endpoints := congrArg (Sym2.map (fun a : M.AtomIn A => a.val)) (iso.endpoints_map e)
  change Sym2.mk (orientation.parentAtom (iso.edgeEquiv e).val)
      (orientation.childAtom (iso.edgeEquiv e).val) =
    Sym2.mk
      (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS
        ((M.section15Select2MacroOrientation S stateMap wf A).parentAtom e)).val
      (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS
        ((M.section15Select2MacroOrientation S stateMap wf A).childAtom e)).val at endpoints
  rw [(M.section15Select2Macro S stateMap wf A).incidence.mem_bondsWithin,
    M.mem_bondsWithin]
  simp only [M.mem_section15Select2MacroSelection]
  rcases Sym2.eq_iff.mp endpoints with direct | swapped
  · rw [direct.1, direct.2]
  · rw [swapped.1, swapped.2]
    exact and_comm

/-- The induced selected bond equivalence is a restriction of the very
same global macro bond equivalence, never a fresh cardinality bijection. -/
def section15Select2MacroSelectedBondEquiv (B : Finset M.Atom) (hBA : B ⊆ A) :
    (M.section15Select2Macro S stateMap wf A).incidence.BondIn
      (M.section15Select2MacroOrientation S stateMap wf A)
      (M.section15Select2MacroSelection S stateMap path allC wf A hAS B) ≃
        M.BondIn orientation B where
  toFun e := ⟨((M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS orientation).edgeEquiv
    e.val).val,
    (M.section15Select2MacroBondGraphIso_bond_mem S stateMap path allC wf A hAS orientation B e.val).mp
      e.property⟩
  invFun e := by
    let old : M.BondIn orientation A := ⟨e.val, (M.mem_bondsWithin orientation A e.val).mpr
      ⟨hBA ((M.mem_bondsWithin orientation B e.val).mp e.property).1,
        hBA ((M.mem_bondsWithin orientation B e.val).mp e.property).2⟩⟩
    let iso := M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS orientation
    refine ⟨iso.edgeEquiv.symm old, ?_⟩
    apply (M.section15Select2MacroBondGraphIso_bond_mem S stateMap path allC wf A hAS
      orientation B _).mpr
    simpa only [iso, Equiv.apply_symm_apply] using e.property
  left_inv e := by
    apply Subtype.ext
    exact (M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS
      orientation).edgeEquiv.symm_apply_apply e.val
  right_inv e := by
    apply Subtype.ext
    exact congrArg (fun b : M.BondIn orientation A => b.val)
      ((M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS
        orientation).edgeEquiv.apply_symm_apply
        ⟨e.val, (M.mem_bondsWithin orientation A e.val).mpr
          ⟨hBA ((M.mem_bondsWithin orientation B e.val).mp e.property).1,
            hBA ((M.mem_bondsWithin orientation B e.val).mp e.property).2⟩⟩)

/-- Any selected original induced graph, not only the whole macro, has a
carrier-exact literal multigraph isomorphism with its actual macro image. -/
def section15Select2MacroSelectedGraphIso (B : Finset M.Atom) (hBA : B ⊆ A) :
    FiniteUndirectedMultigraphIso
      ((M.section15Select2Macro S stateMap wf A).incidence.inducedBondMultigraph
        (M.section15Select2MacroOrientation S stateMap wf A)
        (M.section15Select2MacroSelection S stateMap path allC wf A hAS B))
      (M.inducedBondMultigraph orientation B) where
  vertexEquiv := M.section15Select2MacroSelectedAtomEquiv S stateMap path allC wf A hAS B hBA
  edgeEquiv := M.section15Select2MacroSelectedBondEquiv S stateMap path allC wf A hAS orientation B hBA
  endpoints_map e := by
    apply Sym2.map.injective (f := fun a : M.AtomIn B => a.val) Subtype.val_injective
    exact congrArg (Sym2.map (fun a : M.AtomIn A => a.val))
      ((M.section15Select2MacroBondGraphIso S stateMap path allC wf A hAS orientation).endpoints_map e.val)

/-- The actual macro rank is the original rank on the exact same selected
atom and bond carrier, with the Definition-3.13 integer unchanged. -/
theorem section15Select2MacroSelection_recollisionNumber (B : Finset M.Atom) (hBA : B ⊆ A) :
    (M.section15Select2Macro S stateMap wf A).incidence.recollisionNumber
      (M.section15Select2MacroOrientation S stateMap wf A)
      (M.section15Select2MacroSelection S stateMap path allC wf A hAS B) =
        M.recollisionNumber orientation B := by
  rw [← (M.section15Select2Macro S stateMap wf A).incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber,
    ← M.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  exact (M.section15Select2MacroSelectedGraphIso S stateMap path allC wf A hAS orientation B hBA).circuitRank_eq

end

end Boltzmann.Molecule.RawIncidence
