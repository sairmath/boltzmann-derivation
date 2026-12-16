module

public import Boltzmann.Molecule.Definition73GrowingHistoryRecursion
public import Boltzmann.Molecule.Definition73RegularJointHistoryAssembly

/-!
# Actual regular integrals from the independent growing construction

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. The independently iterated growing kernel reconstructs
the original raw all-edge/time boundary kernel, not only an auxiliary history
law. Consequently the actual regular joint integral is exactly its literal
bottom-volume and terminal-growing-kernel integral. Each successor is the
actual radial-time and printed incoming-flux/vector integral, with the incoming
phases read from the same earlier output prefix.

All bottom ends and stored output times are retained. Infinite tests and zero
fibers remain valid; there is no Markov normalization, independent incoming
copy, time-domain replacement or incoming-position volume substitution.
These are genuine finite causal-factor identities, not yet a comparison with
an independently defined simultaneous residual-Dirac pullback or the physical
indicator. Global Jacobian, exceptional sets and fixed-end disintegration
remain separate. Every real diameter and natural dimension is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- Reconstructing every actual edge phase and atom time from the completed
independent growing construction gives exactly the original raw boundary. -/
theorem definition73GrowingHistoryPrefixKernel_terminal_map_state
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73GrowingHistoryPrefixKernel (d := d)
      hpath presentations epsilon M.atomCount (Nat.le_refl _)).map
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm ∘
          schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm) =
      schedule.definition73RawBottomBoundaryKernel presentations epsilon := by
  have hterminal :
      (schedule.definition73GrowingHistoryPrefixKernel (d := d)
        hpath presentations epsilon M.atomCount (Nat.le_refl _)).map
          schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm =
        schedule.definition73ScheduledHistoryBoundaryKernel hpath presentations epsilon :=
    schedule.definition73GrowingHistoryPrefixKernel_terminal_map_inverse
      hpath presentations epsilon
  rw [Kernel.map_comp_right _
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable,
    hterminal]
  exact ((Kernel.map_apply_eq_iff_map_symm_apply_eq
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon)
    (f := definition73AtomOutputHistoryMeasurableEquiv hpath presentations)
    (schedule.definition73ScheduledHistoryBoundaryKernel hpath presentations epsilon)).mp
      (schedule.definition73RawBottomBoundaryKernel_map_historyEquiv
        hpath presentations epsilon)).symm

/-- The actual all-bottom regular joint integral is the exact completed
growing construction, followed by both literal inverse coordinate charts. -/
theorem lintegral_definition73ScheduledRegularJointMeasure_eq_growing
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {test : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (htest : Measurable test) :
    ∫⁻ state, test state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ bottom, ∫⁻ outputs,
        test ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm outputs))
        ∂schedule.definition73GrowingHistoryPrefixKernel
          hpath presentations epsilon M.atomCount (Nat.le_refl _) bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon htest]
  apply lintegral_congr
  intro bottom
  have hreader :=
    (definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable
  have hmap := congrArg
    (fun kernel : Kernel (Definition73BottomEndPhaseConfiguration d M)
      (Definition73AllEdgeRealAssociatedVariables d M) ↦ kernel bottom)
    (schedule.definition73GrowingHistoryPrefixKernel_terminal_map_state
      hpath presentations epsilon)
  rw [Kernel.map_apply _ hreader] at hmap
  rw [← hmap]
  exact lintegral_map htest hreader

/-- An actual growing successor integrates precisely the radial-time and
printed flux/vector factors at its own causal incoming phase pair. Earlier
outputs and times are retained, and no factor is inserted or canceled. -/
theorem lintegral_definition73GrowingHistoryPrefixKernel_succ_eq_localFactors
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {test : Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (htest : Measurable test) :
    ∫⁻ outputs, test outputs ∂schedule.definition73GrowingHistoryPrefixKernel
        hpath presentations epsilon (index.val + 1) (Nat.succ_le_of_lt index.isLt) bottom =
      ∫⁻ earlierData,
        let incoming := schedule.definition73CausalHistoryIncomingPhasePair
          hpath presentations index (definition73GrowingHistoryPhaseProjection index.val earlierData)
        ∫⁻ time, ∫⁻ phases,
          test (definition73GrowingHistoryAppend index.val (earlierData, (phases, time)))
          ∂definition73FluxVectorKernel (M.atomKind (schedule.atomAt index)) epsilon
            (time, incoming)
          ∂definition73RadialTimeMeasure
            (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon
        ∂schedule.definition73GrowingHistoryPrefixKernel
          hpath presentations epsilon index.val (Nat.le_of_lt index.isLt) bottom := by
  rw [schedule.definition73GrowingHistoryPrefixKernel_succ,
    Kernel.lintegral_comp _ _ _ htest]
  apply lintegral_congr
  intro earlierData
  have hwrite : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      definition73GrowingHistoryAppend index.val (earlierData, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply, lintegral_map htest hwrite]
  exact lintegral_definition73PhaseTimeRegularContactKernel_eq_iterated
    (M.atomKind (schedule.atomAt index)) epsilon
    (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (definition73GrowingHistoryPhaseProjection index.val earlierData))
    (htest.comp hwrite)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
