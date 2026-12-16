module

public import Boltzmann.Estimates.Prop1217ActualFreeEffectiveMajorant

/-!
# Original far-factor payment on actual reached OWN identities

Count precisely the reached OWN pairs whose actual native distance is
strictly above the original relaxed threshold. Equality belongs to near.
Every such factor has the original far value. All remaining factors are
positive and at most one, so the actual reached product is bounded by
the far value to this exact finite cardinality. This supplies scalar far
payment while keeping the original physical D and equality conventions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open scoped BigOperators

/-- The actual strictly far reached OWN identities under the existing
native physical reader. The original family and pair IDs remain fixed. -/
noncomputable def q1217ActualFreeFarEffectiveEdges (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d) :
    Finset (q1217ActualFreeEffectiveEdge M lowest A candidate) :=
  Finset.univ.filter fun edge =>
    (p1218_actual_output_splittingData M.data M.wellFormed A true D).epsOneMinusUpsilon <
      initialLinkPairDistance
        (fun ending => (p1218_actual_output_splittingData M.data M.wellFormed A true D).x ending.val)
        (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge)

/-- The concrete far OWN cardinality pays the corresponding power of
the SAME original far factor; no far count or gain is supplied as input. -/
theorem q1217_actual_free_effective_far_payment (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) → InitialLinkBoundaryConvention) :
    q1217ActualFreeEffectiveProduct M lowest A closed candidate D boundary ≤
      initialLinkFarFactor d D.eps ^ (q1217ActualFreeFarEffectiveEdges M lowest A closed candidate D).card := by
  let native := p1218_actual_output_splittingData M.data M.wellFormed A true D
  let far := q1217ActualFreeFarEffectiveEdges M lowest A closed candidate D
  let factor := fun edge : q1217ActualFreeEffectiveEdge M lowest A candidate =>
    initialLinkRelaxedFactor (boundary edge.val.val) d D.eps
      (initialLinkPairDistance (fun ending => native.x ending.val)
        (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge))
  change (∏ edge, factor edge) ≤ _
  calc
    _ ≤ ∏ edge ∈ far, factor edge :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.filter_subset _ _)
        (fun edge _ => (initialLinkRelaxedFactor_pos (boundary edge.val.val) D.eps_pos).le)
        (fun edge _ _ => initialLinkRelaxedFactor_le_one (boundary edge.val.val) D.eps_pos.le small)
    _ = ∏ _edge ∈ far, initialLinkFarFactor d D.eps := by
      apply Finset.prod_congr rfl
      intro edge member
      exact initialLinkRelaxedFactor_of_gt (boundary edge.val.val) (Finset.mem_filter.mp member).2
    _ = _ := by rw [Finset.prod_const]

end Boltzmann.HardSphere
