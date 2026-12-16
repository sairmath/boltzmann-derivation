module

public import Boltzmann.Molecule.Definition93OutgoingTwoAtomSchedule
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration

/-!
# Original outgoing-bond source as its actual two forward contacts

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the j=3/j=4 outgoing-bond part of (9.26).

The literal F.top(slot)=G.bottom0 incidence forces every original schedule
to run F then G. Expanding the ORIGINAL raw bottom kernel therefore gives
the two actual regular contact kernels, with G reading the SAME intermediate
state produced by F. Both original signed clocks and all raw edge labels
are retained by the double update. No source-law, contact-support, finite
mass, positivity, atom-kind or time-domain hypothesis is introduced.

The retained-bottom formula still integrates the exact native complementary
bottom carrier. A subsequent geometric singleton chart identifies that
carrier with the free F.bottom1 phase; this module does not assume that
chart or any original fixed-end classification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingTwoAtomForwardSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem forward_two {State : Type*} [MeasurableSpace State]
    (first last : Kernel State State) :
    definition73ForwardKernelComposition [first, last] = last ∘ₖ first := by
  simp only [definition73ForwardKernelComposition, List.foldl_cons, List.foldl_nil,
    Kernel.comp_id]

private theorem rawBottom_two
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2)
    (bond : (presentations F).topEdgeAtSlot slot =
      (presentations G).bottomEdgeAtSlot 0)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      (((presentations G).definition73RawAtomStateKernel epsilon) ∘ₖ
        (presentations F).definition73RawAtomStateKernel epsilon)
        (definition73BottomSeed bottom) := by
  calc
    _ = definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom =>
          (presentations atom).definition73RawAtomStateKernel epsilon)
        (definition73BottomSeed bottom) :=
      schedule.definition73RawBottomBoundaryKernel_apply presentations epsilon bottom
    _ = definition73ForwardKernelComposition
        [(presentations F).definition73RawAtomStateKernel epsilon,
          (presentations G).definition73RawAtomStateKernel epsilon]
        (definition73BottomSeed bottom) :=
      congrArg (fun atoms : List M.Atom => definition73ForwardKernelComposition
        (atoms.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon)
        (definition73BottomSeed bottom))
        (schedule_list_eq hpath schedule F G different exhaustive presentations slot bond)
    _ = _ := congrArg
      (fun kernel : Kernel (Definition73AllEdgeRealAssociatedVariables d M)
        (Definition73AllEdgeRealAssociatedVariables d M) => kernel (definition73BottomSeed bottom))
      (forward_two ((presentations F).definition73RawAtomStateKernel epsilon)
        ((presentations G).definition73RawAtomStateKernel epsilon))

private theorem lintegral_rawAtom_local
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ final, Q final ∂presentation.definition73RawAtomStateKernel epsilon state) =
      ∫⁻ output, Q (presentation.updateAllEdgePhaseTimeState state output)
        ∂definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
          (epsilon, presentation.incomingPhasePair state.1) := by
  have update : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      presentation.updateAllEdgePhaseTimeState state output) :=
    presentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [presentation.definition73RawAtomStateKernel_apply,
    lintegral_map hQ update, presentation.definition73RawAtomPhaseTimeKernel_apply]

/-- Exact original raw source, with dependent G input and SAME original Q. -/
theorem lintegral_rawBottomBoundaryKernel_two_forward
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2)
    (bond : (presentations F).topEdgeAtSlot slot =
      (presentations G).bottomEdgeAtSlot 0)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    let seed := definition73BottomSeed bottom
    (∫⁻ state, Q state
      ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom) =
      ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
        let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
        ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
          Q ((presentations G).updateAllEdgePhaseTimeState middle outputG)
          ∂definition73PhaseTimeRegularContactKernel d (M.atomKind G)
            (epsilon, (presentations G).incomingPhasePair middle.1)
        ∂definition73PhaseTimeRegularContactKernel d (M.atomKind F)
          (epsilon, (presentations F).incomingPhasePair seed.1) := by
  let seed := definition73BottomSeed bottom
  have inner : Measurable (fun middle : Definition73AllEdgeRealAssociatedVariables d M =>
      ∫⁻ state, Q state ∂(presentations G).definition73RawAtomStateKernel epsilon middle) :=
    hQ.lintegral_kernel
  calc
    _ = ∫⁻ state, Q state
        ∂(((presentations G).definition73RawAtomStateKernel epsilon) ∘ₖ
          (presentations F).definition73RawAtomStateKernel epsilon) seed :=
      congrArg (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d M) =>
        ∫⁻ state, Q state ∂measure)
        (rawBottom_two hpath schedule F G different exhaustive presentations slot bond epsilon bottom)
    _ = ∫⁻ middle, (∫⁻ state, Q state
        ∂(presentations G).definition73RawAtomStateKernel epsilon middle)
        ∂(presentations F).definition73RawAtomStateKernel epsilon seed :=
      Kernel.lintegral_comp _ _ seed hQ
    _ = ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
        (∫⁻ state, Q state ∂(presentations G).definition73RawAtomStateKernel epsilon
          ((presentations F).updateAllEdgePhaseTimeState seed outputF))
        ∂definition73PhaseTimeRegularContactKernel d (M.atomKind F)
          (epsilon, (presentations F).incomingPhasePair seed.1) :=
      lintegral_rawAtom_local (presentations F) epsilon seed inner
    _ = _ := by
      apply lintegral_congr
      intro outputF
      exact lintegral_rawAtom_local (presentations G) epsilon
        ((presentations F).updateAllEdgePhaseTimeState seed outputF) hQ

/-- Native original complementary bottom volume, followed by both actual
forward kernels. Original fixed-bottom parameters are never erased. -/
theorem lintegral_retainedFixedBottomKernel_two_forward
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (F G : M.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : M.Atom, atom = F ∨ atom = G)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2)
    (bond : (presentations F).topEdgeAtSlot slot =
      (presentations G).bottomEdgeAtSlot 0)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ other : ComplementBottomPhase d M,
        let seed := definition73BottomSeed ((bottomSplit d M).symm (fixed, other))
        ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
          let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
          ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
            Q ((presentations G).updateAllEdgePhaseTimeState middle outputG)
            ∂definition73PhaseTimeRegularContactKernel d (M.atomKind G)
              (epsilon, (presentations G).incomingPhasePair middle.1)
          ∂definition73PhaseTimeRegularContactKernel d (M.atomKind F)
            (epsilon, (presentations F).incomingPhasePair seed.1)
        ∂(volume : Measure (ComplementBottomPhase d M)) := by
  rw [lintegral_retainedFixedBottomKernel schedule presentations epsilon fixed hQ]
  apply lintegral_congr
  intro other
  exact lintegral_rawBottomBoundaryKernel_two_forward hpath schedule F G different exhaustive
    presentations slot bond epsilon ((bottomSplit d M).symm (fixed, other)) hQ

end

end Boltzmann.Molecule.OutgoingTwoAtomForwardSource
