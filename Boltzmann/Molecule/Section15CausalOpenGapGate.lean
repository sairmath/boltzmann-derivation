module

public import Boltzmann.HardSphere.Section15UnlayeredGraphGate
public import Boltzmann.Molecule.ActualCollisionOpenGapGate

/-!
# The literal finite-history cap rule on an open physical flight interval

Source: arXiv:2408.07818v3, Definitions 3.15 and 4.3, equation (4.2),
and Appendix A, printed pages 29, 35 and 187--188. A collision word keeps
the original nominal particle-line labels and a distinct edge for every
event, including repeated pairs. The exact cap/rank decision on its graph
specifies which pairs may collide next.

The physical gate excludes strict incoming contacts ONLY for these enabled
pairs. Disabled pairs may pass through one another. In particular the
all-pair E gate must not be substituted for this T gate. Both size readings,
the original Lambda/Gamma constants, both open endpoints, and all original
phase coordinates are retained. Joint measurability is proved by a finite
pair intersection and the genuine contact-time selector, not by an
uncountable intersection of arbitrary trajectory conditions.

This is a measurable local condition. It does not assert physical-history
coverage, endpoint genericity, realization or selected-flow measurability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Boltzmann.Combinatorics Boltzmann.HardSphere

noncomputable section

/-- The actual ordered line word as a multigraph, before any particle
relabeling. Parallel collision events remain distinct list positions. -/
def section15LineWordGraph {M : RawIncidence}
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    FiniteUndirectedMultigraph M.Line (Fin word.length) where
  endpoints index := Sym2.mk (word.get index).1.1 (word.get index).1.2

/-- The literal decision (4.2) after precisely the preceding line word. -/
def section15LineWordPairEnabled {M : RawIncidence}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (first second : M.Line) : Prop :=
  Section15UnlayeredGraphGate (section15LineWordGraph past)
    reading Lambda Gamma first second

/-- Every strict contact of an ENABLED pair is excluded from the open
gap. No condition is imposed by an off-domain selector or disabled pair. -/
def section15CausalOpenGapGate {M : RawIncidence} {d : ℕ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (epsilon start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) : Prop :=
  ∀ first second : M.Line, first ≠ second →
    section15LineWordPairEnabled reading Lambda Gamma past first second →
    (phases first, phases second) ∈ definition73StrictIncomingContactDomain epsilon →
      ¬ (start < definition73ActualCollisionContactTime epsilon (phases first, phases second) ∧
        definition73ActualCollisionContactTime epsilon (phases first, phases second) < stop)

/-- Exact physical interpretation, with the enabled-pair qualifier kept
before the quantifier over ALL strict contact times in the open gap. -/
theorem section15CausalOpenGapGate_iff_no_strictContact {M : RawIncidence} {d : ℕ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (epsilon start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) :
    section15CausalOpenGapGate reading Lambda Gamma past epsilon start stop phases ↔
      ∀ first second : M.Line, first ≠ second →
        section15LineWordPairEnabled reading Lambda Gamma past first second →
        ∀ time : ℝ, start < time → time < stop →
          ¬ (time ∈ definition73IncomingTimes
              ((phases first).1 - (phases second).1)
              ((phases first).2 - (phases second).2) ∧
            ‖(phases first).1 - (phases second).1 +
              time • ((phases first).2 - (phases second).2)‖ = epsilon) := by
  constructor
  · intro gate first second different enabled time lower upper contact
    have member : (phases first, phases second) ∈
        definition73StrictIncomingContactDomain epsilon := ⟨time, contact.1, contact.2⟩
    have selected := definition73ActualCollisionContactTime_eq_of_contact epsilon
      (phases first, phases second) contact.1 contact.2
    apply gate first second different enabled member
    rw [selected]
    exact ⟨lower, upper⟩
  · intro noContact first second different enabled member inside
    exact noContact first second different enabled _ inside.1 inside.2
      (definition73ActualCollisionContactTime_spec epsilon
        (z := (phases first, phases second)) member)

/-- The E gate implies the enabled-pair gate, not conversely. -/
theorem section15CausalOpenGapGate_of_extended {M : RawIncidence} {d : ℕ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    {epsilon start stop : ℝ} {phases : Definition73LinePhaseConfiguration d M}
    (gate : definition73ActualCollisionOpenGapGate epsilon start stop phases) :
    section15CausalOpenGapGate reading Lambda Gamma past epsilon start stop phases :=
  fun first second different _enabled => gate first second different

/-- Joint measurability of the original cap-qualified physical open gap. -/
theorem measurableSet_section15CausalOpenGapGate_joint {M : RawIncidence} {d : ℕ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (epsilon : ℝ) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d M |
      section15CausalOpenGapGate reading Lambda Gamma past epsilon
        state.1.1 state.1.2 state.2} := by
  let State := (ℝ × ℝ) × Definition73LinePhaseConfiguration d M
  unfold section15CausalOpenGapGate
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro first
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro second
  let pair : State → PhasePoint d × PhasePoint d :=
    fun state => (state.2 first, state.2 second)
  let contactTime : State → ℝ := fun state =>
    definition73ActualCollisionContactTime epsilon (pair state)
  have pairMeasurable : Measurable pair :=
    ((measurable_pi_apply first).comp measurable_snd).prodMk
      ((measurable_pi_apply second).comp measurable_snd)
  have timeMeasurable : Measurable contactTime :=
    (measurable_definition73ActualCollisionContactTime epsilon).comp pairMeasurable
  have domainMeasurable : MeasurableSet {state : State |
      pair state ∈ definition73StrictIncomingContactDomain epsilon} :=
    (measurableSet_definition73StrictIncomingContactDomain epsilon).preimage pairMeasurable
  have lowerMeasurable : MeasurableSet {state : State | state.1.1 < contactTime state} :=
    measurableSet_lt (measurable_fst.comp measurable_fst) timeMeasurable
  have upperMeasurable : MeasurableSet {state : State | contactTime state < state.1.2} :=
    measurableSet_lt timeMeasurable (measurable_snd.comp measurable_fst)
  exact (MeasurableSet.const (first ≠ second)).imp
    ((MeasurableSet.const (section15LineWordPairEnabled reading Lambda Gamma past first second)).imp
      (domainMeasurable.imp (lowerMeasurable.inter upperMeasurable).compl))

end

end Boltzmann.Molecule
