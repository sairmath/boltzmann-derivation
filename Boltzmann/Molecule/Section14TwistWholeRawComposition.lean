module

public import Boltzmann.Molecule.Section14TwistStateIntegral

/-!
# Proposition 14.2: the whole actual raw composition retains the same measure

A parentless atom's two outgoing edges are read by no atom. For states
agreeing away from those two edges and at every time, each original raw
step and its actual C/O-twisted counterpart either both vanish or have
Dirac outputs which still agree on those retained coordinates. Induction
therefore gives equality of the retained measures for the existing whole
finite raw composition. No new dynamics or integral kernel is defined.

Every original edge except the selected two top edges, and all original
atom times, remain in the conclusion. Any actual atom list is allowed;
the original schedule is a special case. This is not yet the physical
integral realization, a fixed-root conditional identity at every root
value, or the cancellation over quotient molecule classes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem forward_cons {State : Type*} [MeasurableSpace State]
    (first : Kernel State State) (rest : List (Kernel State State)) :
    definition73ForwardKernelComposition (first :: rest) =
      definition73ForwardKernelComposition rest ∘ₖ first := by
  induction rest using List.reverseRecOn with
  | nil => simp [definition73ForwardKernelComposition]
  | append_singleton rest last ih =>
      change definition73ForwardKernelComposition ((first :: rest) ++ [last]) =
        definition73ForwardKernelComposition (rest ++ [last]) ∘ₖ first
      simp only [definition73ForwardKernelComposition_append_singleton,
        ih, Kernel.comp_assoc]

private theorem raw_dirac {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (time : ℝ)
    (incoming : time ∈ definition73IncomingTimes
      ((p.incomingPhasePair state.1).1.1 - (p.incomingPhasePair state.1).2.1)
      ((p.incomingPhasePair state.1).1.2 - (p.incomingPhasePair state.1).2.2))
    (radius : ‖(p.incomingPhasePair state.1).1.1 - (p.incomingPhasePair state.1).2.1 +
      time • ((p.incomingPhasePair state.1).1.2 - (p.incomingPhasePair state.1).2.2)‖ = epsilon) :
    p.definition73RawAtomStateKernel epsilon state =
      Measure.dirac (p.updateAllEdgePhaseTimeState state
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, p.incomingPhasePair state.1), time)) := by
  rw [p.definition73RawAtomStateKernel_apply,
    p.definition73RawAtomPhaseTimeKernel_apply,
    definition73PhaseTimeRegularContactKernel_eq_dirac _ _ incoming radius]
  exact Measure.map_dirac'
    (p.measurable_updateAllEdgePhaseTimeState.comp (measurable_const.prodMk measurable_id)) _

private theorem raw_zero {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (noContact : ¬∃ time ∈ definition73IncomingTimes
      ((p.incomingPhasePair state.1).1.1 - (p.incomingPhasePair state.1).2.1)
      ((p.incomingPhasePair state.1).1.2 - (p.incomingPhasePair state.1).2.2),
      ‖(p.incomingPhasePair state.1).1.1 - (p.incomingPhasePair state.1).2.1 +
        time • ((p.incomingPhasePair state.1).1.2 - (p.incomingPhasePair state.1).2.2)‖ = epsilon) :
    p.definition73RawAtomStateKernel epsilon state = 0 := by
  rw [p.definition73RawAtomStateKernel_apply,
    p.definition73RawAtomPhaseTimeKernel_apply,
    definition73PhaseTimeRegularContactKernel_eq_zero _ _ _ noContact,
    Measure.map_zero]

/-- Every original atom reads identical incoming phases in two states
which agree away from the parentless atom's top edges. -/
theorem section14Twist_incoming_eq_of_retained
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current)
    (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (agreement : (presentations current).section14RetainOtherEdges first =
      (presentations current).section14RetainOtherEdges second)
    (reader : M.Atom) :
    (presentations reader).incomingPhasePair first.1 =
      (presentations reader).incomingPhasePair second.1 := by
  have edges : ∀ edge ∈ (presentations reader).incomingEdgeSupport,
      first.1 edge = second.1 edge := by
    intro edge hinput
    have outside : edge ∉ (presentations current).outgoingEdgeSupport := by
      intro houtput
      exact noParent reader ⟨edge,
        (M.parentVia_iff_mem_definition73Incoming_outgoing
          path presentations edge reader current).mpr ⟨hinput, houtput⟩⟩
    exact congrArg (fun retained => retained.1 ⟨edge, outside⟩) agreement
  apply Prod.ext
  · exact edges _ (by simp [Definition73AtomBranchPresentation.incomingEdgeSupport])
  · exact edges _ (by simp [Definition73AtomBranchPresentation.incomingEdgeSupport])

private theorem retain_update_same
    (presentations : M.Definition73AtomBranchPresentationFamily) (current reader : M.Atom)
    (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (agreement : (presentations current).section14RetainOtherEdges first =
      (presentations current).section14RetainOtherEdges second)
    (output : Definition73LocalPhaseTimeOutput d) :
    (presentations current).section14RetainOtherEdges
        ((presentations reader).updateAllEdgePhaseTimeState first output) =
      (presentations current).section14RetainOtherEdges
        ((presentations reader).updateAllEdgePhaseTimeState second output) := by
  apply Prod.ext
  · funext edge
    have original : first.1 edge.1 = second.1 edge.1 :=
      congrArg (fun retained => retained.1 edge) agreement
    change Function.update (Function.update first.1 _ output.1.1) _ output.1.2 edge.1 =
      Function.update (Function.update second.1 _ output.1.1) _ output.1.2 edge.1
    by_cases hsecond : edge.1 = M.portEdge (presentations reader).topSecond
    · simp [hsecond]
    · by_cases hfirst : edge.1 = M.portEdge (presentations reader).topFirst
      · rw [Function.update_of_ne hsecond, Function.update_of_ne hsecond]
        simp only [hfirst, Function.update_self]
      · simp [hsecond, hfirst, original]
  · exact congrArg (fun times => Function.update times reader output.2)
      (congrArg Prod.snd agreement)

private theorem raw_step_coupled
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current)
    (reader : M.Atom) (epsilon : ℝ)
    (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (agreement : (presentations current).section14RetainOtherEdges first =
      (presentations current).section14RetainOtherEdges second) :
    ((presentations reader).definition73RawAtomStateKernel epsilon first = 0 ∧
      ((presentations reader).section14Twist current).definition73RawAtomStateKernel
        epsilon second = 0) ∨
    ∃ nextFirst nextSecond,
      (presentations reader).definition73RawAtomStateKernel epsilon first = Measure.dirac nextFirst ∧
      ((presentations reader).section14Twist current).definition73RawAtomStateKernel
        epsilon second = Measure.dirac nextSecond ∧
      (presentations current).section14RetainOtherEdges nextFirst =
        (presentations current).section14RetainOtherEdges nextSecond := by
  let p := presentations reader
  let q := p.section14Twist current
  have incomingEq : p.incomingPhasePair first.1 = q.incomingPhasePair second.1 :=
    M.section14Twist_incoming_eq_of_retained path presentations current noParent
      first second agreement reader
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      ((p.incomingPhasePair first.1).1.1 - (p.incomingPhasePair first.1).2.1)
      ((p.incomingPhasePair first.1).1.2 - (p.incomingPhasePair first.1).2.2),
      ‖(p.incomingPhasePair first.1).1.1 - (p.incomingPhasePair first.1).2.1 +
        time • ((p.incomingPhasePair first.1).1.2 - (p.incomingPhasePair first.1).2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    right
    refine ⟨_, _, raw_dirac p epsilon first time incoming radius,
      raw_dirac q epsilon second time (incomingEq ▸ incoming) (incomingEq ▸ radius), ?_⟩
    by_cases same : reader = current
    · subst reader
      change (presentations current).section14RetainOtherEdges
          ((presentations current).updateAllEdgePhaseTimeState first _) =
        (presentations current).section14RetainOtherEdges
          ((presentations current).updateAllEdgePhaseTimeState second _)
      rw [(presentations current).section14RetainOtherEdges_update,
        (presentations current).section14RetainOtherEdges_update, agreement]
      apply Prod.ext
      · rfl
      · exact congrArg (fun times => Function.update times current time)
          (congrArg Prod.snd agreement)
    · have kind : (M.section14TwistAt current).atomKind reader = M.atomKind reader := by
        simp only [ite_eq_right same]
      change (presentations current).section14RetainOtherEdges
          ((presentations reader).updateAllEdgePhaseTimeState first _) =
        (presentations current).section14RetainOtherEdges
          ((presentations reader).updateAllEdgePhaseTimeState second _)
      rw [kind, ← incomingEq]
      exact retain_update_same presentations current reader first second agreement _
  · left
    exact ⟨raw_zero p epsilon first contact,
      raw_zero q epsilon second (incomingEq ▸ contact)⟩

/-- The whole finite original raw composition has the same retained
measure after switching any parentless atom. Initial states may already
differ at its two erased top edges; no other coordinate is discarded. -/
theorem section14Twist_wholeRaw_retainedMeasure_eq
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current)
    (atoms : List M.Atom) (epsilon : ℝ)
    (first second : Definition73AllEdgeRealAssociatedVariables d M)
    (agreement : (presentations current).section14RetainOtherEdges first =
      (presentations current).section14RetainOtherEdges second) :
    (definition73ForwardKernelComposition
        (atoms.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon) first).map
        (presentations current).section14RetainOtherEdges =
      (definition73ForwardKernelComposition
        (atoms.map fun atom =>
          ((presentations atom).section14Twist current).definition73RawAtomStateKernel epsilon) second).map
        (presentations current).section14RetainOtherEdges := by
  induction atoms generalizing first second with
  | nil =>
      simp only [List.map_nil, definition73ForwardKernelComposition_nil, Kernel.id_apply,
        Measure.map_dirac' (presentations current).section14RetainOtherEdges_measurable,
        agreement]
  | cons reader rest ih =>
      simp only [List.map_cons, forward_cons, Kernel.comp_apply]
      rcases raw_step_coupled path presentations current noParent reader epsilon
        first second agreement with ⟨zeroFirst, zeroSecond⟩ |
          ⟨nextFirst, nextSecond, diracFirst, diracSecond, nextAgreement⟩
      · rw [zeroFirst, zeroSecond]
        simp only [Measure.bind_zero_left, Measure.map_zero]
      · rw [diracFirst, diracSecond,
          Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)]
        exact ih nextFirst nextSecond nextAgreement

end

end Boltzmann.Molecule.RawIncidence
