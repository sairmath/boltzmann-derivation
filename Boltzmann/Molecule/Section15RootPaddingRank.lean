module

public import Boltzmann.Molecule.Section15RootPadding
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Exact bond rank of the genuinely root-padded component

Source: arXiv:2408.07818v3, (5.96)--(5.97), printed pages 59--60.
Root padding adds only empty spectator lines. Its original atom and bond
multigraph is therefore isomorphic to the selected component's graph,
although its complete edge and particle-line carriers are larger.

The isomorphism below retains the actual left-inclusion atom and bond
identities and proves its endpoint square using oriented original ports.
Parallel bonds are not collapsed. Hence the whole padded recollision rank
equals the original component rank; this is not a connectedness claim
about the padded molecule, nor an inference from particle counts alone.
No padded physical E certificate or reduction indicator is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical RawIncidence Boltzmann.Combinatorics

variable (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
  (noLinks : M.data.incidence.linkCount = 0)

local notation "spectators" => section15RootSpectators ell (H \ M.labels.labelSet)
local notation "padded" => section15RootPadding M ell H noLinks

/-- Each padded bond is the SAME original bond; an empty spectator has
no atom and hence cannot support a well-formed bond. -/
def section15RootPaddingBondEquiv :
    M.data.incidence.BondEdge ≃ (padded).data.incidence.BondEdge :=
  Equiv.ofBijective
    (fun bond => ⟨inlEdge M.data.incidence (spectators).data.incidence bond.1,
      by
        change (disjointUnion M.data.incidence (spectators).data.incidence).edgeForm
          (inlEdge M.data.incidence (spectators).data.incidence bond.1) = .bond
        exact (disjointUnion_edgeForm_inl _ _ bond.1).trans bond.2⟩) (by
    constructor
    · intro first second equal
      apply Subtype.ext
      exact (inlEdge _ _).injective (congrArg Subtype.val equal)
    · intro bond
      obtain ⟨edge, equal⟩ :=
        (disjointUnionEdgeEquiv M.data.incidence (spectators).data.incidence).surjective bond.1
      cases edge with
      | inl edge =>
          have form : M.data.incidence.edgeForm edge = .bond := by
            have original := bond.2
            rw [← equal] at original
            exact (disjointUnion_edgeForm_inl _ _ edge).symm.trans original
          exact ⟨⟨edge, form⟩, Subtype.ext equal⟩
      | inr edge =>
          have form : (spectators).data.incidence.edgeForm edge = .bond := by
            have original := bond.2
            rw [← equal] at original
            exact (disjointUnion_edgeForm_inr _ _ edge).symm.trans original
          exact (Identity.equivFin
            ((spectators).wellFormed.bondOrientation.parentAtom ⟨edge, form⟩)).elim0)

/-- The bond equivalence is the literal left coproduct inclusion. -/
theorem section15RootPaddingBondEquiv_val (bond : M.data.incidence.BondEdge) :
    (section15RootPaddingBondEquiv M ell H noLinks bond).1 =
      inlEdge M.data.incidence (spectators).data.incidence bond.1 := rfl

/-- The original atom and bond graph, including all parallel edge
identities, is unchanged by adding empty root spectators. -/
def section15RootPaddingBondGraphIso :
    FiniteUndirectedMultigraphIso
      (M.data.incidence.atomBondMultigraph M.wellFormed.bondOrientation)
      ((padded).data.incidence.atomBondMultigraph (padded).wellFormed.bondOrientation) where
  vertexEquiv := section15RootPaddingAtomEquiv M ell H noLinks
  edgeEquiv := section15RootPaddingBondEquiv M ell H noLinks
  endpoints_map bond := by
    have via := disjointUnion_parentVia_inl M.data.incidence (spectators).data.incidence
      (M.wellFormed.bondOrientation.parentVia_endpoints bond)
    change Sym2.mk
        ((padded).wellFormed.bondOrientation.parentAtom
          (section15RootPaddingBondEquiv M ell H noLinks bond))
        ((padded).wellFormed.bondOrientation.childAtom
          (section15RootPaddingBondEquiv M ell H noLinks bond)) =
      Sym2.map (section15RootPaddingAtomEquiv M ell H noLinks)
        (Sym2.mk (M.wellFormed.bondOrientation.parentAtom bond)
          (M.wellFormed.bondOrientation.childAtom bond))
    rw [Sym2.map_mk]
    exact congrArg₂ Sym2.mk
      ((padded).wellFormed.bondOrientation.eq_parentAtom_of_parentVia via).symm
      ((padded).wellFormed.bondOrientation.eq_childAtom_of_parentVia via).symm

private theorem whole_rank (data : MoleculeData) (wf : data.WellFormed) :
    (data.incidence.atomBondMultigraph wf.bondOrientation).circuitRank =
      data.incidence.recollisionNumber wf.bondOrientation Finset.univ := by
  let h := wf.bondOrientation
  let comparison : FiniteUndirectedMultigraphIso (data.incidence.atomBondMultigraph h)
      (data.incidence.inducedBondMultigraph h Finset.univ) :=
    { vertexEquiv :=
        { toFun := fun atom => ⟨atom, Finset.mem_univ atom⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      edgeEquiv :=
        { toFun := fun bond => ⟨bond, (data.incidence.mem_bondsWithin h Finset.univ bond).mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      endpoints_map := fun _ => rfl }
  exact comparison.circuitRank_eq.trans
    (data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber h Finset.univ)

/-- The whole padded molecule has the original component's exact integer
recollision number. Its extra empty components contribute no circuit. -/
theorem section15RootPadding_recollision :
    (padded).data.incidence.recollisionNumber (padded).wellFormed.bondOrientation Finset.univ =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  rw [← whole_rank (padded).data (padded).wellFormed, ← whole_rank M.data M.wellFormed]
  exact (section15RootPaddingBondGraphIso M ell H noLinks).circuitRank_eq.symm

end
end Boltzmann.Molecule
