module

public import Boltzmann.HardSphere.RootedPenroseCreationTrace
public import Boltzmann.HardSphere.Definition57OrderPreservingLabelPostcomposition
public import Boltzmann.Molecule.ODeletionSameAtomTargetIso

/-!
# Creation chains under relabeling, and under exchanging a creation's roles

Two ingredients the retagging of a Penrose creation trace needs, both of them
consequences of what the underlying surgery does and does not touch.

The first is that a labeled O-creation, and hence a whole creation chain,
survives postcomposition of the labelings.  A creation certificate lives on the
molecule *data*, which postcomposition leaves definitionally unchanged, and the
one labeled field transports because `transportLabeling` reads only the line
equivalence.  The cumulative reverse map back to the start of the chain is then
literally the same function.

The second is that exchanging the two named roles of a creation -- which is what
reorienting a possible overlap forces -- is available on the labeled level too.
`ODeletion.swapSite` already exchanges the strands and the two replacement edges
of a deletion certificate without changing its source, target, edge map, or line
equivalence, and since the labeled layer's only extra field reads the line
equivalence, it comes along unchanged.

Neither of these is the retagging itself.  The tagged chain binds each creation's
first replacement to an overlap's first edge, and rebuilding those bindings after
a reorientation is the step these two feed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-! ## Exchanging the two roles of a labeled creation -/

/-- Exchange the two named strands and replacement edges of a labeled
O-creation.

The labeling condition is untouched: it is stated through `transportLabeling`,
which reads only the line equivalence, and the exchange preserves that. -/
def LabeledOCreation.swapSite {source target : LabeledMolecule}
    (created : LabeledOCreation source target) :
    LabeledOCreation source target where
  creation := created.creation.swapSite
  labels_eq := created.labels_eq

@[simp]
theorem LabeledOCreation.swapSite_edgeMap {source target : LabeledMolecule}
    (created : LabeledOCreation source target) :
    (LabeledOCreation.swapSite created).creation.edgeMap = created.creation.edgeMap := rfl

@[simp]
theorem LabeledOCreation.swapSite_firstReplacement
    {source target : LabeledMolecule}
    (created : LabeledOCreation source target) :
    (LabeledOCreation.swapSite created).creation.firstReplacement =
      created.creation.secondReplacement := rfl

@[simp]
theorem LabeledOCreation.swapSite_secondReplacement
    {source target : LabeledMolecule}
    (created : LabeledOCreation source target) :
    (LabeledOCreation.swapSite created).creation.secondReplacement =
      created.creation.firstReplacement := rfl

/-! ## Relabeling a creation and a creation chain -/

/-- A labeled O-creation survives postcomposition of both labelings. -/
def LabeledOCreation.postcomposeLabels {source target : LabeledMolecule}
    (created : LabeledOCreation source target) (sigma : Equiv.Perm ℕ) :
    LabeledOCreation (source.postcomposeLabels sigma)
      (target.postcomposeLabels sigma) where
  creation := created.creation
  labels_eq := by
    have base := created.labels_eq
    apply LineLabeling.ext
    intro line
    show sigma (target.labels line) = sigma (source.labels _)
    exact congrArg sigma (congrArg (fun labeling : LineLabeling _ ℕ ↦
      labeling line) base)

/-- A whole creation chain survives postcomposition of the labelings. -/
def LabeledOCreationChain.postcomposeLabels {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) (sigma : Equiv.Perm ℕ) :
    LabeledOCreationChain (start.postcomposeLabels sigma)
      (target.postcomposeLabels sigma) :=
  match chain with
  | .nil => .nil
  | .snoc prior created =>
      (LabeledOCreationChain.postcomposeLabels prior sigma).snoc
        (LabeledOCreation.postcomposeLabels created sigma)

/-- Relabeling does not move the cumulative reverse map: it is literally the
same function on the same edge carrier. -/
theorem LabeledOCreationChain.edgeToStart_postcomposeLabels
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) (sigma : Equiv.Perm ℕ)
    (edge : target.data.incidence.Edge) :
    (chain.postcomposeLabels sigma).edgeToStart edge =
      chain.edgeToStart edge := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      exact ih (created.creation.edgeMap edge)

end

end Boltzmann.HardSphere
