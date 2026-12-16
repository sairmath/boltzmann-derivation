module

public import Boltzmann.HardSphere.HistoryOracleFirstLayerObstruction

/-!
# Corrected positive first-layer reduction readback

The historical module path is retained. Its former exclusion of every
positive reduction before tau used the erroneous lower bound ell*tau.
Those claims are retired. The actual reduction now has one physical layer
at every positive first-band query, including histories with collisions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PrescribedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal

/-- A genuine positive reduction has strictly positive elapsed time. -/
theorem terminal_pos
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    0 < terminal := reduction.positive_band.terminal_pos

/-- Its highest layer is one whenever its query is in the first band. -/
theorem highestLayer_eq_one_of_firstBand
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal)
    (bounded : terminal ≤ tau) : data.layers.bounds.ellHi = 1 :=
  InPrescribedLayerBand.index_eq_one reduction.terminal_in_band reduction.terminal_pos bounded

end Boltzmann.Molecule.PrescribedTopologicalReduction
