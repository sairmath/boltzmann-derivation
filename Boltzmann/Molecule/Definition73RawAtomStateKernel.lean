module

public import Boltzmann.Molecule.Definition73FixedStateMutation
public import Boltzmann.Molecule.Definition73CompatibleKernelFullness

/-!
# Definition 7.3: raw state kernels and exact fixed-state forgetting

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. The associated variables assign one phase coordinate
to each actual edge; updates retain that shared-coordinate interpretation.

This module names the existing raw regular-contact output kernel followed
by the actual outgoing-edge and atom-time writes. When both top edges are
integrated, the fixed-compatible state kernel pushes forward to this raw
kernel at the forgotten initial state. This is proved from the existing
compatible-output carrier bridge and pointwise state-update square, not
assumed. Fullness supplies the integrated-top premise as a corollary.

These are local state-kernel identities. They do not identify the global
associated Delta distribution, impose chronological time windows, or prove
the physical-indicator recursion or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-- The actual raw regular-contact atom output followed by its shared-edge
and atom-time writes on the all-edge associated state. -/
def definition73RawAtomStateKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d M)
      (Definition73AllEdgeRealAssociatedVariables d M) :=
  definition73StateUpdateKernel
    (presentation.definition73RawAtomPhaseTimeKernel epsilon)
    (fun pair ↦ presentation.updateAllEdgePhaseTimeState pair.1 pair.2)
    presentation.measurable_updateAllEdgePhaseTimeState

/-- Explicit bridge to the previously defined generic state-update kernel. -/
theorem definition73RawAtomStateKernel_eq_stateUpdateKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ) :
    presentation.definition73RawAtomStateKernel (d := d) epsilon =
      definition73StateUpdateKernel
        (presentation.definition73RawAtomPhaseTimeKernel epsilon)
        (fun pair ↦ presentation.updateAllEdgePhaseTimeState pair.1 pair.2)
        presentation.measurable_updateAllEdgePhaseTimeState :=
  rfl

/-- Exact raw state fiber, retaining the original atom kind and ordered
outgoing pair in the underlying regular-contact kernel. -/
theorem definition73RawAtomStateKernel_apply {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    presentation.definition73RawAtomStateKernel epsilon state =
      (presentation.definition73RawAtomPhaseTimeKernel epsilon state).map
        (fun output ↦ presentation.updateAllEdgePhaseTimeState state output) := by
  letI := presentation.isSFiniteKernel_definition73RawAtomPhaseTimeKernel (d := d) epsilon
  exact definition73StateUpdateKernel_apply _ _ _ state

/-- S-finiteness is inherited from the actual regular-contact output kernel. -/
theorem isSFiniteKernel_definition73RawAtomStateKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ) :
    IsSFiniteKernel (presentation.definition73RawAtomStateKernel (d := d) epsilon) := by
  letI := presentation.isSFiniteKernel_definition73RawAtomPhaseTimeKernel (d := d) epsilon
  exact isSFiniteKernel_definition73StateUpdateKernel _ _ _

/-- Forgetting fixed-state proofs commutes with the actual atom state kernel
when the two written top edges are integrated. No fixed boundary datum is
discarded from the initial-state restriction. -/
theorem definition73CompatibleAtomStateUpdateKernel_map_forget_eq_raw_of_topEdgesIntegrated
    {d : ℕ} (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition73CompatibleAtomStateUpdateKernel hpath epsilon zFixed).map
        definition73ForgetFixedPhaseTimeState =
      (presentation.definition73RawAtomStateKernel epsilon).comap
        definition73ForgetFixedPhaseTimeState
        measurable_definition73ForgetFixedPhaseTimeState := by
  apply Kernel.ext
  intro state
  have hfixedUpdate : Measurable
      (fun output : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        presentation.definition73UpdateFixedPhaseTimeState hpath zFixed (state, output)) :=
    (presentation.measurable_definition73UpdateFixedPhaseTimeState hpath zFixed).comp
      (measurable_const.prodMk measurable_id)
  have hrawUpdate : Measurable
      (fun output : Definition73LocalPhaseTimeOutput d ↦
        presentation.updateAllEdgePhaseTimeState
          (definition73ForgetFixedPhaseTimeState state) output) :=
    presentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  have hraw :
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed state).map
          Subtype.val =
        presentation.definition73RawAtomPhaseTimeKernel epsilon
          (definition73ForgetFixedPhaseTimeState state) := by
    have h := congrArg (fun kernel ↦ kernel state)
      (presentation.definition73CompatibleAtomPhaseTimeKernel_map_val_eq_raw_of_topEdgesIntegrated
        hintegrated epsilon zFixed)
    simpa only [Kernel.map_apply _ measurable_subtype_coe,
      definition73RawFixedAtomPhaseTimeKernel_apply] using h
  rw [Kernel.map_apply _ measurable_definition73ForgetFixedPhaseTimeState,
    Kernel.comap_apply, definition73CompatibleAtomStateUpdateKernel_apply,
    definition73RawAtomStateKernel_apply,
    Measure.map_map measurable_definition73ForgetFixedPhaseTimeState hfixedUpdate]
  calc
    _ = (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed state).map
        (fun output ↦ presentation.updateAllEdgePhaseTimeState
          (definition73ForgetFixedPhaseTimeState state) output.1) := by
      congr 1
      funext output
      exact presentation.definition73ForgetFixedPhaseTimeState_update_commuting_square
        hpath zFixed (state, output)
    _ = ((presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed state).map
        Subtype.val).map (fun output ↦ presentation.updateAllEdgePhaseTimeState
          (definition73ForgetFixedPhaseTimeState state) output) :=
      (Measure.map_map hrawUpdate measurable_subtype_coe).symm
    _ = _ := by rw [hraw]

/-- The full-molecule hypothesis in Proposition 7.5 discharges the local
integrated-top premise of the fixed-state forgetting identity. -/
theorem definition73CompatibleAtomStateUpdateKernel_map_forget_eq_raw_of_full
    {d : ℕ} (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition73CompatibleAtomStateUpdateKernel hpath epsilon zFixed).map
        definition73ForgetFixedPhaseTimeState =
      (presentation.definition73RawAtomStateKernel epsilon).comap
        definition73ForgetFixedPhaseTimeState
        measurable_definition73ForgetFixedPhaseTimeState :=
  presentation.definition73CompatibleAtomStateUpdateKernel_map_forget_eq_raw_of_topEdgesIntegrated
    (presentation.topEdgesIntegrated_of_full hfull) hpath epsilon zFixed

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
