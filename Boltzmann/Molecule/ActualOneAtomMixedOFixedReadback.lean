module

public import Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Every supplied mixed Two tuple is read back by its genuine native source

The existing source is exactly its original raw O atom kernel comapped by
TOP0/BOTTOM1 and the original bottom seed. The raw kernel preserves its
incoming pair and supplies genuine O serial-copy contact at EVERY seed.
Thus TOP0 and BOTTOM1 read back the supplied tuple in every native fiber,
including singular tuples. Consumer: supported Two reverse integration
with the original Section14 allocation on route14.28/P6.1. No native-volume
AE identity is traced to an inherited boundary measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.ActualOneAtomMixedOFixedReadback
open Classical MeasureTheory ProbabilityTheory
open ActualOneAtomMixedOFixedSource ActualFullOneAtomSource
open ActualOneAtomMixedOFixedEvaluation
noncomputable section

/-- The SAME mixed native kernel retains ALL supplied fixed phases in
EVERY fiber, from raw incoming readback and actual O serial contact. -/
theorem mixedFixedKernel_ae_readback {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (bottom : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixedShape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (kind : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d M) :
    ∀ᵐ state ∂mixedFixedKernel schedule hpath p one bottom fixedShape epsilon fixed,
      definition73RestrictFixedPhase d M state.1 = fixed := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let chart := fixedPairChart d hpath (p atom) fixedShape
  let seed := definition73BottomSeed
    ((bottomPairChart d hpath (p atom) bottom).symm (chart fixed))
  change ∀ᵐ state ∂(p atom).definition73RawAtomStateKernel epsilon seed, _
  filter_upwards [schedule.ae_definition73RawAtomStateKernel_self_support
    hpath p epsilon atom seed] with state supported
  have incoming : (p atom).incomingPhasePair state.1 = chart fixed :=
    supported.1.trans (bottomPairChart_symm_incoming d hpath (p atom) bottom (chart fixed))
  have outgoing : (p atom).outgoingPhasePair state.1 = (p atom).incomingPhasePair state.1 := by
    have serial := supported.2.2.2
    rw [kind] at serial
    exact serial
  apply chart.injective
  rw [fixedPairChart_restrict]
  apply Prod.ext
  · have first := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) (outgoing.trans incoming)
    exact first
  · have second := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2) incoming
    exact second

end
end Boltzmann.Molecule.ActualOneAtomMixedOFixedReadback
