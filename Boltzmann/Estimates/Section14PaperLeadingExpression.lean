module

public import Boltzmann.Molecule.Section14FullLayerInput
public import Boltzmann.Estimates.Section14FiniteApproximationDiameter

/-!
# The actual Q_M expression of the finite descendant-tree sum

At time tau the canonical positive tree term is the signed normalized
retained integral of exactly (14.1). Summing the equality over the original
classes and retained orders identifies the finite expression already
estimated in (14.27), including its explicit free term, with the displayed
descendant-tree expression in (14.6). The physical IN equality and removal
of the non-descendant part of the physical leading family remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped BigOperators

noncomputable section

/-- The original canonical positive tree term uses exactly the full
paper input Q_M at the layer endpoint. No integral identity is assumed. -/
theorem Section14DescendantTree.canonicalSignedPositiveInput_at_layer_end
    {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
    tree.canonicalSignedPositiveInput epsilon tau tau.val g root =
      (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card *
        (definition73AssociatedEpsilonFactor d B.data.incidence epsilon *
          ∫ state, B.data.section14InputQ tau g state
            ∂retainedFixedTopKernel tree.canonicalSchedule B.wellFormed.linePathWellFormed
              B.section14CanonicalPresentations epsilon (fun _ => root)) := by
  dsimp only
  unfold Section14DescendantTree.canonicalSignedPositiveInput
  congr 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun state =>
    MoleculeData.section14TreeTimeInput_at_layer_end_eq_inputQ
      (M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom).data
      tree.lowerLayer tree.upperLayer tau g state)

/-- The actual finite approximation is the free term plus one signed
Q_M integral for each original descendant class and retained order. This
is an equality of the expressions to which the existing estimate applies. -/
theorem section14FinitePositiveTreeApproximation_eq_paper_expression
    {d : ℕ} (offset : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    section14FinitePositiveTreeApproximation offset epsilon tau tau.val g root =
      g root + ∑ i : Fin offset, section14TreeClassSum (i.val + 1)
        (fun treeClass =>
          let M := treeClass.out.val
          let tree := treeClass.out.property
          let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
          (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card *
            (definition73AssociatedEpsilonFactor d B.data.incidence epsilon *
              ∫ state, B.data.section14InputQ tau g state
                ∂retainedFixedTopKernel tree.canonicalSchedule B.wellFormed.linePathWellFormed
                  B.section14CanonicalPresentations epsilon (fun _ => root))) := by
  unfold section14FinitePositiveTreeApproximation section14PositiveTreeClassIntegralCoefficient
  simp only [section14TreeClassSignedPositiveInput,
    Section14DescendantTree.canonicalSignedPositiveInput_at_layer_end]

end
end Boltzmann.Molecule
