module

public import Boltzmann.HardSphere.Definition43EmptyEventGate
public import Boltzmann.HardSphere.Definition43PositiveHistoryGateInvariant

/-!
# The existing Definition 4.3 gate depends only on a noncollision history

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 3.17
with Footnote 6 and Definition 4.3, printed pages 27--30 and 35.

This compares two EXISTING semantic history-reduction witnesses, including
the mixed zero/positive cases. Their common closed history and an explicit
terminal noncollision condition suffice. Positive/positive comparison uses
the actual physical event graph; mixed comparison uses its actual empty
event carrier. Neither full molecule isomorphism nor equality of layer
indices is claimed or assumed. Both original size readings remain separate.

The terminal exclusion is required for every extension of this supplied
history. It is not proved for every history or every time in this module.
No witness is constructed, and no reduction oracle or selected-map
measurability is assumed or established.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- All actual semantic witnesses of one closed history give the same
existing ordered gate when terminal collisions of its extensions are
excluded. The four zero/positive constructor combinations are explicit. -/
theorem definition43OrderedClusterGate_iff_of_historyReductionWitnesses
    {d N : ℕ} {epsilon : ℝ} {tau terminal : ℝ≥0}
    (history : AdmissibleHistory d N epsilon terminal)
    {firstView secondView : Definition43CMoleculePrefixView N}
    (firstWitness : Definition43HistoryReductionWitness (tau := tau) history firstView)
    (secondWitness : Definition43HistoryReductionWitness (tau := tau) history secondView)
    (noTerminal : ∀ gamma : RawTrajectory d N,
      restrictTrajectory gamma terminal = history.1 → ¬ CollisionAt epsilon gamma terminal)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma firstView first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma secondView first second := by
  cases firstWitness with
  | zeroLayer gamma admissible history_eq reduction =>
      cases secondWitness with
      | zeroLayer delta admissible' history_eq' reduction' => exact Iff.rfl
      | positiveLayers view delta admissible' history_eq' reduction' labels =>
          exact (definition43OrderedClusterGate_positive_iff_zeroLayer_of_zeroHistory
            reduction view reduction' labels (history_eq.trans history_eq'.symm)
            (noTerminal delta history_eq') reading Lambda Gamma first second).symm
  | positiveLayers view gamma admissible history_eq reduction labels =>
      cases secondWitness with
      | zeroLayer delta admissible' history_eq' reduction' =>
          exact definition43OrderedClusterGate_positive_iff_zeroLayer_of_zeroHistory
            reduction' view reduction labels (history_eq'.trans history_eq.symm)
            (noTerminal gamma history_eq) reading Lambda Gamma first second
      | positiveLayers view' delta admissible' history_eq' reduction' labels' =>
          exact definition43OrderedClusterGate_positive_iff_of_sameHistory
            view view' reduction reduction' labels labels'
            (history_eq.trans history_eq'.symm)
            (noTerminal gamma history_eq) (noTerminal delta history_eq')
            reading Lambda Gamma first second

end

end Boltzmann.HardSphere
