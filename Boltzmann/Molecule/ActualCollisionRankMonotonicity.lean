module

public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.Cutting.Section15Select2RankEmbedding

/-!
# Actual C-only collision rank inside the all-atom collision graph

The Section9 rank comparison uses the ORIGINAL particle-line carrier in
both graphs. The edge inclusion is literally the value map from C-atoms
to all atoms, and the unordered endpoint pair is unchanged. The existing
finite-multigraph embedding theorem therefore gives rank monotonicity.
No connected-component identification or simplicity assumption is needed.
In particular collision-free lines stay as vertices, and loops and
parallel edge identities are not discarded. The existing general rank
result is only consumed here; no new structural counting argument is
introduced. No forest, all-C or supplied rank inequality is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCollisionRankMonotonicity

open Classical

/-- Forgetting only the C-tag embeds every literal collision edge into
the all-atom graph on the SAME original lines, so its rank cannot decrease. -/
theorem circuitRank_cCollision_le_lineCollision
    (M : RawIncidence) (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.cCollisionLineGraph bottom).circuitRank ≤
      (M.lineCollisionGraph bottom).circuitRank := by
  let edges : M.CAtom ↪ M.Atom := {
    toFun := Subtype.val
    inj' := Subtype.val_injective }
  apply (M.cCollisionLineGraph bottom).section15_circuitRank_le_of_embeddings
    (M.lineCollisionGraph bottom) (Function.Embedding.refl M.Line) edges
  intro atom
  change M.lineEndpoints bottom atom.1 =
    Sym2.map (fun line : M.Line => line) (M.lineEndpoints bottom atom.1)
  exact (congrFun Sym2.map_id (M.lineEndpoints bottom atom.1)).symm

end Boltzmann.Molecule.ActualCollisionRankMonotonicity
