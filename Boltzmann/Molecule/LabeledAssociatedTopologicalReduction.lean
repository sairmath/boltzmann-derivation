module

public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# Label-compatible associated topological reduction

The bare shifted topological-reduction certificate identifies maximal
molecule segments with physical trajectory pieces but does not identify the
particle coordinate of those pieces with a supplied normalized line labeling.
The explicit agreement predicate below records exactly that representation
bridge.

The labeled certificate packages this bridge together with the shifted
reduction.  Its support predicate is a coordinate-compatible refinement of
the implemented associated-reduction support; no converse from the bare
certificate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

/-- The explicit representation bridge between a reduction's trajectory
piece particles and the molecule's normalized line labels. -/
def MatchesNormalizedLineLabels {d : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d data.incidence.lineCount}
    {tau : ℝ≥0}
    (labels : NormalizedLineLabeling data.incidence)
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau) : Prop :=
  ∀ edge : data.incidence.Edge,
    (reduction.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf edge)).1.particle =
        labels (data.incidence.lineOfEdge edge)

end AssociatedTopologicalReduction

/-- An associated reduction whose represented physical particles agree
edgewise with a supplied normalized molecule-line labeling. -/
structure LabeledAssociatedTopologicalReduction {d : ℕ}
    (data : MoleculeData) (epsilon : ℝ)
    (gamma : RawTrajectory d data.incidence.lineCount) (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence) where
  reduction : AssociatedTopologicalReduction data epsilon gamma tau
  matchesLabels :
    AssociatedTopologicalReduction.MatchesNormalizedLineLabels
      labels reduction

/-- The coordinate-compatible refinement of equation (3.8)'s implemented
associated-reduction support. -/
def reducesByLabeledAssociatedTopologicalReductionCertificate
    (d : ℕ) (data : MoleculeData) (epsilon : ℝ)
    (tau : PositiveLayerWidth)
    (labels : NormalizedLineLabeling data.incidence) :
    TopologicallyReducesToM d data :=
  fun gamma => Nonempty
    (LabeledAssociatedTopologicalReduction data epsilon gamma tau.1 labels)

end

end Boltzmann.Molecule
