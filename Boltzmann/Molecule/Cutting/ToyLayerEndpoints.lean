module

public import Boltzmann.Molecule.Cutting.ToyForestEndpoints
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Molecule.Layering

/-!
# Actual bond endpoint uniqueness from layer forests and crossing bonds

Bonds whose endpoints lie in one original layer are compared inside that
layer's original induced multigraph. For endpoints in different layers,
the given pointwise crossing-bond uniqueness compares their original
ParentVia witnesses. Layer monotonicity excludes reversing such a pair.
This constructs injectivity of the complete unordered endpoint map; the
global graph need not be a forest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

private theorem bond_eq_of_forest_endpoints
    {M : RawIncidence} (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (hforest : (M.inducedBondMultigraph orientation A).IsForest)
    (first second : M.BondEdge)
    (hf : first ∈ M.bondsWithin orientation A)
    (hs : second ∈ M.bondsWithin orientation A)
    (heq : Sym2.mk (orientation.parentAtom first) (orientation.childAtom first) =
      Sym2.mk (orientation.parentAtom second) (orientation.childAtom second)) :
    first = second := by
  have he : (M.inducedBondMultigraph orientation A).endpoints ⟨first, hf⟩ =
      (M.inducedBondMultigraph orientation A).endpoints ⟨second, hs⟩ := by
    apply Sym2.eq_iff.mpr
    rcases Sym2.eq_iff.mp heq with heq | heq
    · exact Or.inl ⟨Subtype.ext heq.1, Subtype.ext heq.2⟩
    · exact Or.inr ⟨Subtype.ext heq.1, Subtype.ext heq.2⟩
  exact congrArg Subtype.val
    ((M.inducedBondMultigraph orientation A).toy_endpoints_injective_of_isForest hforest he)

/-- Layer forests and actual ordered crossing-bond uniqueness imply
injectivity of the complete original unordered bond endpoint map. Only
the original non-strict layer monotonicity is needed to exclude swapping
endpoints in distinct layers. -/
theorem toy_endpoints_injective_of_layer_forests
    {M : RawIncidence} (data : LayerData M)
    (orientation : M.BondOrientationWellFormed)
    (hmono : data.ParentLayersMonotone)
    (hforests : ∀ layer, (M.inducedBondMultigraph orientation (data.atomsAt layer)).IsForest)
    (hcross : ∀ (first second : M.Edge) (parent child : M.Atom),
      M.ParentVia first parent child → M.ParentVia second parent child →
        data.atomLayer parent ≠ data.atomLayer child → first = second) :
    Function.Injective (M.inducedBondMultigraph orientation Finset.univ).endpoints := by
  classical
  intro first second heq
  have hraw : Sym2.mk (orientation.parentAtom first.1) (orientation.childAtom first.1) =
      Sym2.mk (orientation.parentAtom second.1) (orientation.childAtom second.1) := by
    rcases Sym2.eq_iff.mp heq with heq | heq
    · exact Sym2.eq_iff.mpr (Or.inl
        ⟨congrArg Subtype.val heq.1, congrArg Subtype.val heq.2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr
        ⟨congrArg Subtype.val heq.1, congrArg Subtype.val heq.2⟩)
  apply Subtype.ext
  by_cases hsame : data.atomLayer (orientation.parentAtom first.1) =
      data.atomLayer (orientation.childAtom first.1)
  · let layer := data.atomLayer (orientation.parentAtom first.1)
    have hf : first.1 ∈ M.bondsWithin orientation (data.atomsAt layer) := by
      apply (M.mem_bondsWithin orientation _ _).mpr
      exact ⟨(data.mem_atomsAt _ _).mpr rfl, (data.mem_atomsAt _ _).mpr hsame.symm⟩
    have hs : second.1 ∈ M.bondsWithin orientation (data.atomsAt layer) := by
      apply (M.mem_bondsWithin orientation _ _).mpr
      rcases Sym2.eq_iff.mp hraw with hp | hp
      · exact ⟨(data.mem_atomsAt _ _).mpr (by rw [← hp.1]),
          (data.mem_atomsAt _ _).mpr (by rw [← hp.2]; exact hsame.symm)⟩
      · exact ⟨(data.mem_atomsAt _ _).mpr (by rw [← hp.2]; exact hsame.symm),
          (data.mem_atomsAt _ _).mpr (by rw [← hp.1])⟩
    exact bond_eq_of_forest_endpoints orientation _ (hforests layer) first.1 second.1 hf hs hraw
  · apply Subtype.ext
    rcases Sym2.eq_iff.mp hraw with hp | hp
    · apply hcross first.1.1 second.1.1
        (orientation.parentAtom first.1) (orientation.childAtom first.1)
      · exact orientation.parentVia_endpoints first.1
      · rw [hp.1, hp.2]
        exact orientation.parentVia_endpoints second.1
      · exact hsame
    · have hf := hmono ⟨first.1.1, orientation.parentVia_endpoints first.1⟩
      have hs := hmono ⟨second.1.1, orientation.parentVia_endpoints second.1⟩
      rw [hp.1, hp.2] at hf
      have hlayer : data.atomLayer (orientation.parentAtom second.1) =
          data.atomLayer (orientation.childAtom second.1) := Subtype.ext (by omega)
      exact (hsame (by rw [hp.1, hp.2]; exact hlayer.symm)).elim

end

end Boltzmann.Molecule.LayerData
