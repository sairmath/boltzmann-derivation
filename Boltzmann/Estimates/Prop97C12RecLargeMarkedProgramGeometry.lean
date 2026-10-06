module

public import Boltzmann.Estimates.Prop97ActualRecLargeCyclicSeeds

/-!
# Original layers of the actual Case B marked union

The same upper-only target, prefix, distinguished original layer, thin
indices and actual cyclic seed family determine the marked union. Its atoms
cannot lie below `one`. The seed-family expression is the literal definition
of `q97ActualRecLargeCyclicSeedFamily`, inlined to avoid importing its later
marked-tally consumer.

For a subsequently produced full-J family, pair membership in this same
marked union makes its low part lie exactly at `one`; the other part lies
strictly above it. This lemma supplies the geometric bound for that split.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule

noncomputable section

/-- Every atom of the same actual marked union belongs to the original
distinguished layer or a higher layer. The lower bound follows from its
literal thin-interval membership. -/
theorem c12_recLarge_actual_marked_atom_layer_ge_one
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (plus : ThinLayer N.data.layers.bounds) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := fun cluster : {cluster : M.data.ExactLayerCluster one //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster} =>
        q97ActualRecLargeCyclicSeed M N trace one cluster.val
    ∀ atom ∈ N.data.incidence.p1211MarkedUnion (R.atomsThinIcc bot plus) X,
      one.val ≤ (N.data.layers.atomLayer atom).val := by
  intro R bot X atom member
  have inside := N.data.incidence.p1211_markedUnion_subset
    (R.atomsThinIcc bot plus) X member
  have lower := ((R.mem_atomsThinIcc bot plus atom).mp inside).2.1
  have originalLower : (AtomLayer.cast trace.bounds_eq one).val ≤
      (N.data.layers.atomLayer atom).val := by
    change (AtomLayer.cast trace.bounds_eq one).val < (N.data.layers.atomLayer atom).val ∨
      ((AtomLayer.cast trace.bounds_eq one).val = (N.data.layers.atomLayer atom).val ∧
        0 ≤ R.index atom) at lower
    omega
  simpa only [AtomLayer.val_cast] using originalLower

end

end Boltzmann.HardSphere.Proposition97Qualified
