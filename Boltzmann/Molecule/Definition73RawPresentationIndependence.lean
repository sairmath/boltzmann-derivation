module

public import Boltzmann.Molecule.Definition73RawAtomStateKernel

/-!
# Definition 7.3: presentation independence of actual raw state kernels

Locked source: arXiv:2408.07818v3, Definition 7.3 and Remark 7.4,
printed pages 64--65. A branch presentation orders the two literal serial
strands at one atom. Under line-path well-formedness, any two presentations
are either direct or differ by the same swap on both bottom and top ports;
the top partners are forced by the actual same-line serial pairing.

In the swapped case, the ordered local output measures are related by the
proved phase-pair pushforward, not naively equated. Writing the swapped
output into the correspondingly swapped actual top ports produces exactly
the same all-edge/time state. The two distinct top-edge writes commute, and
the atom-time write is unchanged. Thus the actual raw atom-state kernels
are equal on their common literal state carrier.

Every fixed finite atom list consequently gives the same raw composition
for any two presentation families, including empty or repeated lists. This
retains all real diameters, natural dimensions, original C/O kinds, shared
edge identities, fixed and empty ends, and atom-time coordinates. It does
not compare different execution orders, erase fixed-output compatibility,
normalize any mass, impose time windows, identify the paper's global Delta,
or assert a physical-indicator or Proposition 7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom} {d : ℕ}

/-- The actual all-edge/time write is unchanged when both the literal
serial presentation and its ordered phase output are simultaneously
swapped. The time remains at the same actual atom. -/
theorem updateAllEdgePhaseTimeState_eq_of_simultaneouslySwapped
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hpath : M.LinePathWellFormed)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (output : Definition73LocalPhaseTimeOutput d) :
    first.updateAllEdgePhaseTimeState state
        (definition73LocalPhaseTimeBranchSwap d output) =
      second.updateAllEdgePhaseTimeState state output := by
  apply Prod.ext
  · change Function.update
        (Function.update state.1 (M.portEdge first.topFirst) output.1.2)
        (M.portEdge first.topSecond) output.1.1 =
      Function.update
        (Function.update state.1 (M.portEdge second.topFirst) output.1.1)
        (M.portEdge second.topSecond) output.1.2
    rw [swapped.2.2.1, swapped.2.2.2]
    exact Function.update_comm (second.topEdge_ne hpath).symm
      output.1.2 output.1.1 state.1
  · rfl

/-- Any two actual presentations of one atom give the same raw state
kernel. Ordered local fibers are transported by their exact swap before
the actual shared-edge/time insertion is compared. -/
theorem definition73RawAtomStateKernel_eq_of_presentation
    (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ) :
    first.definition73RawAtomStateKernel (d := d) epsilon =
      second.definition73RawAtomStateKernel epsilon := by
  apply Kernel.ext
  intro state
  rcases direct_or_simultaneouslySwapped hpath first second with direct | swapped
  · have hlocal : first.definition73RawAtomPhaseTimeKernel epsilon state =
        second.definition73RawAtomPhaseTimeKernel epsilon state := by
      rw [first.definition73RawAtomPhaseTimeKernel_apply,
        second.definition73RawAtomPhaseTimeKernel_apply,
        incomingPhasePair_eq_of_direct direct state.1]
    rw [first.definition73RawAtomStateKernel_apply,
      second.definition73RawAtomStateKernel_apply, hlocal]
    apply Measure.map_congr
    exact Filter.Eventually.of_forall (fun output ↦ by
      apply Prod.ext
      · change first.updateOutgoingAllEdgePhase state.1 output.1 =
          second.updateOutgoingAllEdgePhase state.1 output.1
        simp only [updateOutgoingAllEdgePhase, direct.2.2.1, direct.2.2.2]
      · rfl)
  · have hlocal : first.definition73RawAtomPhaseTimeKernel epsilon state =
        (second.definition73RawAtomPhaseTimeKernel epsilon state).map
          (definition73LocalPhaseTimeBranchSwap d) := by
      rw [first.definition73RawAtomPhaseTimeKernel_apply,
        second.definition73RawAtomPhaseTimeKernel_apply,
        incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
      exact definition73PhaseTimeRegularContactKernel_branchSwap
        (M.atomKind atom) epsilon (second.incomingPhasePair state.1)
    have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
        first.updateAllEdgePhaseTimeState state output) :=
      first.measurable_updateAllEdgePhaseTimeState.comp
        (measurable_const.prodMk measurable_id)
    rw [first.definition73RawAtomStateKernel_apply,
      second.definition73RawAtomStateKernel_apply, hlocal,
      Measure.map_map hupdate (definition73LocalPhaseTimeBranchSwap d).measurable]
    apply Measure.map_congr
    exact Filter.Eventually.of_forall (fun output ↦
      updateAllEdgePhaseTimeState_eq_of_simultaneouslySwapped swapped hpath state output)

end RawIncidence.Definition73AtomBranchPresentation

/-- Changing the literal branch-presentation family leaves the actual raw
composition of any fixed atom list unchanged. The atoms, order, and every
multiplicity remain the same on both sides. -/
theorem definition73ForwardRawAtomStateKernel_eq_of_presentations
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (atoms : List M.Atom)
    (first second : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    definition73ForwardKernelComposition
        (atoms.map fun atom ↦ (first atom).definition73RawAtomStateKernel (d := d) epsilon) =
      definition73ForwardKernelComposition
        (atoms.map fun atom ↦ (second atom).definition73RawAtomStateKernel epsilon) := by
  apply congrArg definition73ForwardKernelComposition
  apply List.map_congr_left
  intro atom _
  exact RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomStateKernel_eq_of_presentation
    hpath (first atom) (second atom) epsilon

end

end Boltzmann.Molecule
