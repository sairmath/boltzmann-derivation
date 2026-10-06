module

public import Boltzmann.HardSphere.Section15FiniteHistoryGate

/-!
# A total causal governing property from the actual finite collision history

Source: arXiv:2408.07818v3, Definitions 3.7 and 3.15, Remark 3.16,
Definition 4.3 and Appendix A, printed pages 27, 29, 35 and 187--188.
The Boolean guard below is a genuine `ModifiedGoverningProperty`: its only
trajectory data are the given closed admissible history. A regular extension
of that SAME history supplies its strictly-past collision graph. The proved
history comparison makes the decision independent of every such extension.
Actual unordered particle labels and repeated collision identities are kept.
No layer parameter, zero-layer convention or globally sound layered oracle
occurs in this construction.

An admissible history with NO regular extension is assigned `false`. This
is an explicit unresolved exceptional domain, not an assertion that all
admissible histories have finite collision sets. A regular history can also
have value `false` because its genuine cap/rank test fails. The source's two
size readings remain explicit. Positive local prescribed reductions agree
with this guard away from a terminal collision; a closed graph containing
that terminal event is not substituted for the strictly-past graph.

This constructs the guard, not its physical realization or an AE theorem.
It does not alter the existing dynamics definitions, identify the original
Definition-4.8 error, or prove (3.20). Those consumer and exceptional-set
obligations remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The concrete finite-history decision on the ORIGINAL unordered pair. -/
def RegularTrajectoryOn.section15FiniteHistoryPairGate
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) : Prop :=
  Sym2.lift
    ⟨fun first second => regular.section15FiniteHistoryGate reading Lambda Gamma first second,
      fun first second => propext (section15UnlayeredGraphGate_comm _
        reading Lambda Gamma first second)⟩ pair.1

@[simp]
theorem RegularTrajectoryOn.section15FiniteHistoryPairGate_mk
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) (different : first ≠ second) :
    regular.section15FiniteHistoryPairGate reading Lambda Gamma
        (distinctParticlePair first second different) ↔
      regular.section15FiniteHistoryGate reading Lambda Gamma first second :=
  Iff.rfl

/-- Different future extensions of the same CLOSED history give the same
unordered decision, even when their terminal outgoing germs differ. -/
theorem section15FiniteHistoryPairGate_history_iff
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N} {query : ℝ≥0}
    (firstRegular : RegularTrajectoryOn epsilon gamma query)
    (secondRegular : RegularTrajectoryOn epsilon delta query)
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    firstRegular.section15FiniteHistoryPairGate reading Lambda Gamma pair ↔
      secondRegular.section15FiniteHistoryPairGate reading Lambda Gamma pair := by
  unfold RegularTrajectoryOn.section15FiniteHistoryPairGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro first second
  exact section15FiniteHistoryGate_history_iff firstRegular secondRegular history
    reading Lambda Gamma first second

/-- Existence is over extensions of precisely the supplied history, not
over unrelated trajectories or arbitrary graph presentations. -/
def Section15CausalHistoryGate {d N : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon query)
    (pair : DistinctParticlePair N) : Prop :=
  ∃ gamma : RawTrajectory d N, ∃ regular : RegularTrajectoryOn epsilon gamma query,
    restrictTrajectory gamma query = history.1 ∧
      regular.section15FiniteHistoryPairGate reading Lambda Gamma pair

/-- Every genuine regular extension computes the same guard, without
assuming a canonical extension or a global trajectory realization. -/
theorem section15CausalHistoryGate_iff_regular
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon query)
    (same : restrictTrajectory gamma query = history.1)
    (pair : DistinctParticlePair N) :
    Section15CausalHistoryGate reading Lambda Gamma history pair ↔
      regular.section15FiniteHistoryPairGate reading Lambda Gamma pair := by
  constructor
  · rintro ⟨delta, otherRegular, otherSame, gate⟩
    exact (section15FiniteHistoryPairGate_history_iff otherRegular regular
      (otherSame.trans same.symm) reading Lambda Gamma pair).mp gate
  · exact fun gate => ⟨gamma, regular, same, gate⟩

/-- A total causal Boolean property on the existing Definition-3.15
carrier. The nonregular-extension fallback is `false`, not an axiom. -/
def section15CausalHistoryGoverning {d N : ℕ} {epsilon : ℝ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) :
    ModifiedGoverningProperty d N epsilon :=
  fun _query history pair => by
    classical
    exact decide (Section15CausalHistoryGate reading Lambda Gamma history pair)

@[simp]
theorem section15CausalHistoryGoverning_eq_true_iff
    {d N : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon query) (pair : DistinctParticlePair N) :
    section15CausalHistoryGoverning reading Lambda Gamma query history pair = true ↔
      Section15CausalHistoryGate reading Lambda Gamma history pair := by
  classical
  simp [section15CausalHistoryGoverning]

/-- Exact agreement for EVERY actual regular history, not merely AE and
not just for the extension selected inside the existential definition. -/
theorem section15CausalHistoryGoverning_actual_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    section15CausalHistoryGoverning reading Lambda Gamma query
        (admissibleHistoryOfTrajectory gamma regular.admissible query) pair = true ↔
      regular.section15FiniteHistoryPairGate reading Lambda Gamma pair := by
  rw [section15CausalHistoryGoverning_eq_true_iff]
  exact section15CausalHistoryGate_iff_regular regular reading Lambda Gamma _ rfl pair

/-- The fallback domain is explicit. No assertion of its emptiness or
nullness is made, and bare admissibility is not upgraded to regularity. -/
theorem section15CausalHistoryGoverning_false_of_no_regular_extension
    {d N : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon query) (pair : DistinctParticlePair N)
    (noExtension : ¬ ∃ gamma : RawTrajectory d N,
      RegularTrajectoryOn epsilon gamma query ∧ restrictTrajectory gamma query = history.1) :
    section15CausalHistoryGoverning reading Lambda Gamma query history pair = false := by
  classical
  have noGate : ¬ Section15CausalHistoryGate reading Lambda Gamma history pair := by
    rintro ⟨gamma, regular, same, _gate⟩
    exact noExtension ⟨gamma, regular, same⟩
  simp [section15CausalHistoryGoverning, noGate]

/-- A true positive local witness computes the original unordered (4.2)
decision. Terminal collisions remain explicitly excluded in this bridge. -/
theorem section15FiniteHistoryPairGate_iff_positive
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau query)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    regular.section15FiniteHistoryPairGate reading Lambda Gamma pair ↔
      Definition43ClusterGate reading Lambda Gamma (.positiveLayers view) pair := by
  unfold RegularTrajectoryOn.section15FiniteHistoryPairGate Definition43ClusterGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro first second
  exact section15FiniteHistoryGate_iff_positive regular noTerminal view reduction labels
    reading Lambda Gamma first second

/-- The constructed TOTAL guard agrees with the original positive local
source gate whenever the genuine reduction and no-terminal condition hold. -/
theorem section15CausalHistoryGoverning_positive_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau query)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    section15CausalHistoryGoverning reading Lambda Gamma query
        (admissibleHistoryOfTrajectory gamma regular.admissible query) pair = true ↔
      Definition43ClusterGate reading Lambda Gamma (.positiveLayers view) pair :=
  (section15CausalHistoryGoverning_actual_iff regular reading Lambda Gamma pair).trans
    (section15FiniteHistoryPairGate_iff_positive regular noTerminal view reduction labels
      reading Lambda Gamma pair)

/-- At time zero there are no strictly-past events, even if a chosen
extension has an outgoing collision germ at zero. -/
theorem section15FiniteHistoryGate_zero_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (regular : RegularTrajectoryOn epsilon gamma 0)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) (different : first ≠ second) :
    regular.section15FiniteHistoryGate reading Lambda Gamma first second ↔
      match reading with
      | .printedAtomCount => True
      | .particleLineCount => 2 ≤ Lambda := by
  have lengthZero : regular.strictPastCollisionOrderedPairs.length = 0 := by
    rw [regular.strictPastCollisionOrderedPairs_length]
    simp [RegularTrajectoryOn.strictPastCollisionCount,
      RegularTrajectoryOn.strictPastCollisionTimeFinset]
  letI : IsEmpty (Fin regular.strictPastCollisionOrderedPairs.length) :=
    ⟨fun index => by have bound := index.isLt; omega⟩
  exact section15UnlayeredGraphGate_empty_iff
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
    reading Lambda Gamma first second different

/-- EVERY admissible time-zero history has the exact empty-past rule.
Only this zero horizon is made regular from bare admissibility: its closed
collision set is contained in the singleton `{0}`. -/
theorem section15CausalHistoryGoverning_zero_iff
    {d N : ℕ} {epsilon : ℝ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon 0)
    (first second : Fin N) (different : first ≠ second) :
    section15CausalHistoryGoverning reading Lambda Gamma 0 history
        (distinctParticlePair first second different) = true ↔
      match reading with
      | .printedAtomCount => True
      | .particleLineCount => 2 ≤ Lambda := by
  rcases history.2 with ⟨gamma, admissible, same⟩
  have regular : RegularTrajectoryOn epsilon gamma 0 := by
    refine ⟨admissible, (Set.finite_singleton (0 : ℝ≥0)).subset ?_⟩
    intro time member
    exact Set.mem_singleton_iff.mpr (le_antisymm member.2 zero_le)
  rw [section15CausalHistoryGoverning_eq_true_iff,
    section15CausalHistoryGate_iff_regular regular reading Lambda Gamma history same,
    regular.section15FiniteHistoryPairGate_mk]
  exact section15FiniteHistoryGate_zero_iff regular reading Lambda Gamma first second different

end
end Boltzmann.HardSphere
