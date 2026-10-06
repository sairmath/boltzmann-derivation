module

public import Boltzmann.Molecule.Section14CanonicalInputTransport

/-!
# Proposition 14.2: canonical signed regular pair cancellation

Use the actual highest outsider and the original unique-fixed-root
boundary. The proved canonical last schedule and four-port ordering are
used on both molecules, so the result matches the representative-natural
regular expression. Both the overlap sign and the original integer-power
epsilon factor are retained. Physical IN identification remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open MeasureTheory RetainedFixedTopDisintegration BackwardPrefixSuccessor
open TerminalFixedTopRawSurface

noncomputable section

/-- With the paper's unique fixed root boundary, the canonical actual
regular expressions cancel pointwise, including both original scalars. -/
theorem section14Canonical_signed_normalized_pair_cancels (M : LabeledMolecule) {d : ℕ}
    (root current : M.data.incidence.Atom)
    (highest : M.data.incidence.IsHighestIn
      (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root) current)
    (rootPort : M.data.incidence.Port) (rootPort_mem : rootPort ∈ M.data.incidence.topPortsAt root)
    (uniqueFixed : ∀ edge : M.data.incidence.Edge,
      M.data.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = M.data.incidence.portEdge rootPort)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M.data.incidence)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) :
    let noParent := (M.data.incidence.section14_highest_outside_has_no_parent root current highest).2
    (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d M.data.incidence epsilon *
      (∫ state, M.data.section14InputQ tau g state
        ∂retainedFixedTopKernel (M.section14CanonicalLastSchedule current noParent)
          M.wellFormed.linePathWellFormed M.section14CanonicalPresentations epsilon fixed) +
    (-1 : ℝ) ^ (M.section14TwistAt current).data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d (M.section14TwistAt current).data.incidence epsilon *
      (∫ state, (M.section14TwistAt current).data.section14InputQ tau g state
        ∂retainedFixedTopKernel
          ((M.section14TwistAt current).section14CanonicalLastSchedule current noParent)
          (M.section14TwistAt current).wellFormed.linePathWellFormed
          (M.section14TwistAt current).section14CanonicalPresentations epsilon fixed) = 0 := by
  dsimp only
  let noParent := (M.data.incidence.section14_highest_outside_has_no_parent root current highest).2
  let schedule := M.section14CanonicalLastSchedule current noParent
  let path := M.wellFormed.linePathWellFormed
  let presentations := M.section14CanonicalPresentations
  have last := M.section14CanonicalLastSchedule_last current noParent
  have free (port : M.data.incidence.Port) (htop : port ∈ M.data.incidence.topPortsAt current) :
      M.data.incidence.portEdge port ∉ M.data.incidence.fixedEndEdges := by
    have form := M.data.incidence.section14_highest_outside_topEdge_free path root current highest
      rootPort rootPort_mem uniqueFixed port htop
    rw [M.data.incidence.mem_fixedEndEdges, form]
    simp
  have firstTop := terminal_topFirst_eq_originalTop schedule path presentations
    (schedule.indexOf current) last
  have secondTop := terminal_topSecond_eq_originalTop schedule path presentations
    (schedule.indexOf current) last
  rw [schedule.atomAt_indexOf] at firstTop secondTop
  have firstFree := firstTop ▸ free (presentations current).topFirst (presentations current).topFirst_mem
  have secondFree := secondTop ▸ free (presentations current).topSecond (presentations current).topSecond_mem
  have equal := M.data.section14InputQ_pointwise_fixedTop_integral_twist_eq
    schedule path presentations current last firstFree secondFree hd positiveEpsilon fixed tau g hg
  have scheduleEq : (M.section14TwistAt current).section14CanonicalLastSchedule current noParent =
      schedule.section14Twist current := rfl
  have presentationsEq : (M.section14TwistAt current).section14CanonicalPresentations =
      fun atom => (presentations atom).section14Twist current := by
    funext atom
    exact M.section14CanonicalPresentations_twist current atom
  have kernelEq :
      retainedFixedTopKernel (schedule.section14Twist current)
        (M.data.incidence.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) epsilon fixed =
      retainedFixedTopKernel
        ((M.section14TwistAt current).section14CanonicalLastSchedule current noParent)
        (M.section14TwistAt current).wellFormed.linePathWellFormed
        (M.section14TwistAt current).section14CanonicalPresentations epsilon fixed := by
    rw [← scheduleEq, ← presentationsEq]
    rfl
  have canonicalEqual := equal.trans (congrArg
    (fun mu : Measure (Definition73AllEdgeRealAssociatedVariables d
      (M.section14TwistAt current).data.incidence) =>
      ∫ state, (M.section14TwistAt current).data.section14InputQ tau g state ∂mu) kernelEq)
  have factorEq : definition73AssociatedEpsilonFactor d (M.section14TwistAt current).data.incidence epsilon =
      definition73AssociatedEpsilonFactor d M.data.incidence epsilon := rfl
  have signEq : (-1 : ℝ) ^ (M.section14TwistAt current).data.incidence.overlapAtoms.card =
      -((-1 : ℝ) ^ M.data.incidence.overlapAtoms.card) :=
    M.data.incidence.section14TwistAt_sign current
  rw [canonicalEqual, factorEq, signEq]
  ring

end

end Boltzmann.Molecule.LabeledMolecule
