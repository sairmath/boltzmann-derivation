module

public import Boltzmann.Molecule.Definition73DescendantKernelRecursion

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: exact mutation of the fixed phase--time state

This production module joins the compatible local-output kernel to the literal
fixed-parameter state update.  The local phase pair is inserted into the
current state's restricted star block, the actual atom time is overwritten,
and the result remains in the same fixed phase fiber.  Forgetting the fiber
proof commutes exactly with the pre-existing all-edge update.

The resulting joint and state-only kernels are direct specializations of the
generic state-update kernels.  No support, Markov, schedule-fold, `Delta_n`,
equation (7.15), or Proposition 7.5 assertion is made here.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## Exact compatible insertion source read from the current state -/

/-- Combine a compatible local phase--time output with the current state's
literal restricted star phase.  The output subtype proof supplies exactly the
fixed-end compatibility required by the insertion carrier. -/
def compatibleOutgoingStarSourceOfFixedPhaseTimeState {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    presentation.Definition73CompatibleOutgoingStarSource zFixed :=
  ⟨(source.2.1.1,
      definition73RestrictStarPhase d M source.1.1.1),
    source.2.2⟩

@[simp]
theorem compatibleOutgoingPair_compatibleOutgoingStarSourceOfFixedPhaseTimeState
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    compatibleOutgoingPair
        (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
          zFixed source) = source.2.1.1 :=
  rfl

@[simp]
theorem compatibleOriginalStarPhase_compatibleOutgoingStarSourceOfFixedPhaseTimeState
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    compatibleOriginalStarPhase
        (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
          zFixed source) =
      definition73RestrictStarPhase d M source.1.1.1 :=
  rfl

/-- The current-state/compatible-output insertion source is jointly
measurable. -/
theorem measurable_compatibleOutgoingStarSourceOfFixedPhaseTimeState
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable
      (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
        zFixed) := by
  refine Measurable.subtype_mk ?_
  exact (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)).prodMk
    ((measurable_definition73RestrictStarPhase d M).comp
      (measurable_subtype_coe.comp
        (measurable_fst.comp measurable_fst)))

/-! ## Literal fixed-fiber phase--time mutation -/

/-- Insert the compatible local phase pair into the exact fixed fiber and
overwrite the time coordinate of the actual atom. -/
def definition73UpdateFixedPhaseTimeState {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Definition73FixedPhaseTimeState d M zFixed ×
        presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
      Definition73FixedPhaseTimeState d M zFixed :=
  fun source ↦
    (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
      (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
        zFixed source),
    Function.update source.1.2 atom source.2.1.2)

/-- The phase component of the mutation lies in the same supplied fixed
fiber, pointwise. -/
theorem definition73UpdateFixedPhaseTimeState_agrees {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    Definition73AgreesWithFixed d M zFixed
      (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
        source).1.1 :=
  (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
    source).1.2

/-- Reading the two outgoing phase coordinates after mutation returns the
literal phase pair carried by the compatible local output. -/
@[simp]
theorem definition73UpdateFixedPhaseTimeState_outgoingPhasePair {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    presentation.outgoingPhasePair
        (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          source).1.1 = source.2.1.1 := by
  exact presentation.outgoingPhasePair_insertCompatibleOutgoingIntoFixedFiber
    hpath zFixed
      (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
        zFixed source)

/-- The mutation writes the local output time at the actual atom. -/
@[simp]
theorem definition73UpdateFixedPhaseTimeState_time_self {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
      source).2 atom = source.2.1.2 := by
  simp [definition73UpdateFixedPhaseTimeState]

/-- Every other atom's time coordinate is unchanged by the mutation. -/
theorem definition73UpdateFixedPhaseTimeState_time_of_ne {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed)
    {other : M.Atom} (hne : other ≠ atom) :
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
      source).2 other = source.1.2 other := by
  simp [definition73UpdateFixedPhaseTimeState, hne]

/-- The fixed-state mutation is jointly measurable in the current state and
the compatible local output. -/
theorem measurable_definition73UpdateFixedPhaseTimeState {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable
      (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed) := by
  unfold definition73UpdateFixedPhaseTimeState
  have hphase : Measurable
      (fun source : Definition73FixedPhaseTimeState d M zFixed ×
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
          (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
            zFixed source)) :=
    (presentation.measurable_insertCompatibleOutgoingIntoFixedFiber
      hpath zFixed).comp
        (presentation.measurable_compatibleOutgoingStarSourceOfFixedPhaseTimeState
          zFixed)
  have htime : Measurable
      (fun source : Definition73FixedPhaseTimeState d M zFixed ×
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        Function.update source.1.2 atom source.2.1.2) :=
    measurable_update'.comp
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp
          (measurable_subtype_coe.comp measurable_snd)))
  exact hphase.prodMk htime

/-! ## Exact commuting square with the unrestricted all-edge update -/

/-- At the phase level, compatible insertion into the fixed fiber is exactly
the unrestricted two-edge update after forgetting the fiber proof. -/
theorem insertCompatibleOutgoingIntoFixedFiber_val_eq_updateOutgoingAllEdgePhase
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
      (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
        zFixed source)).1 =
      presentation.updateOutgoingAllEdgePhase source.1.1.1 source.2.1.1 := by
  funext edge
  rw [presentation.insertCompatibleOutgoingIntoFixedFiber_val]
  by_cases hstar : edge ∈ M.starEdges
  · let starEdge : Definition73StarEdge M := ⟨edge, hstar⟩
    calc
      definition73GlueFixedPhase d M zFixed
          (presentation.insertedCompatibleStarPhase hpath zFixed
            (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
              zFixed source)) edge =
          presentation.insertedCompatibleStarPhase hpath zFixed
            (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
              zFixed source) starEdge := by
        simpa [starEdge] using
          definition73GlueFixedPhase_apply_star d M zFixed
            (presentation.insertedCompatibleStarPhase hpath zFixed
              (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
                zFixed source)) starEdge
      _ = presentation.updateOutgoingAllEdgePhase source.1.1.1
          source.2.1.1 edge := by
        simp [insertedCompatibleStarPhase, insertOutgoingStarPhase,
          definition73UpdateStarPhaseAtRawEdge, updateOutgoingAllEdgePhase,
          compatibleOutgoingStarSourceOfFixedPhaseTimeState, starEdge,
          Function.update_apply]
  · let fixedEdge : Definition73FixedEdge M :=
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp hstar⟩
    calc
      definition73GlueFixedPhase d M zFixed
          (presentation.insertedCompatibleStarPhase hpath zFixed
            (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
              zFixed source)) edge = zFixed fixedEdge := by
        simpa [fixedEdge] using
          definition73GlueFixedPhase_apply_fixed d M zFixed
            (presentation.insertedCompatibleStarPhase hpath zFixed
              (presentation.compatibleOutgoingStarSourceOfFixedPhaseTimeState
                zFixed source)) fixedEdge
      _ = presentation.updateOutgoingAllEdgePhase source.1.1.1
          source.2.1.1 edge := by
        by_cases hsecond : edge = M.portEdge presentation.topSecond
        · subst edge
          rw [presentation.updateOutgoingAllEdgePhase_apply_second]
          exact (source.2.2.2 fixedEdge.2).symm
        · by_cases hfirst : edge = M.portEdge presentation.topFirst
          · subst edge
            rw [presentation.updateOutgoingAllEdgePhase_apply_first hpath]
            exact (source.2.2.1 fixedEdge.2).symm
          · have hnot : edge ∉ presentation.outgoingEdgeSupport := by
              simp [RawIncidence.Definition73AtomBranchPresentation.outgoingEdgeSupport,
                hfirst, hsecond]
            rw [presentation.updateOutgoingAllEdgePhase_apply_of_not_mem
              source.1.1.1 source.2.1.1 edge hnot]
            exact (source.1.1.2 fixedEdge).symm

/-- Every phase coordinate outside the exact two-edge output support is
unchanged by the fixed-state mutation. -/
theorem definition73UpdateFixedPhaseTimeState_phase_apply_of_not_mem
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed)
    (edge : M.Edge) (hnot : edge ∉ presentation.outgoingEdgeSupport) :
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
      source).1.1 edge = source.1.1.1 edge := by
  rw [definition73UpdateFixedPhaseTimeState,
    presentation.insertCompatibleOutgoingIntoFixedFiber_val_eq_updateOutgoingAllEdgePhase
      hpath zFixed source]
  exact presentation.updateOutgoingAllEdgePhase_apply_of_not_mem
    source.1.1.1 source.2.1.1 edge hnot

/-- Forgetting the updated fixed-state proof commutes exactly with the
pre-existing raw phase--time state mutation. -/
theorem definition73ForgetFixedPhaseTimeState_update_commuting_square
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :
    definition73ForgetFixedPhaseTimeState
        (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          source) =
      presentation.updateAllEdgePhaseTimeState
        (definition73ForgetFixedPhaseTimeState source.1) source.2.1 := by
  apply Prod.ext
  · exact presentation.insertCompatibleOutgoingIntoFixedFiber_val_eq_updateOutgoingAllEdgePhase
      hpath zFixed source
  · rfl

/-! ## Compatible-output update kernels -/

/-- Retain both the compatible local output and the resulting updated fixed
state. -/
def definition73CompatibleAtomStateUpdateJointKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed) :=
  definition73StateUpdateJointKernel
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-- Discard the compatible local output after mutating the fixed state. -/
def definition73CompatibleAtomStateUpdateKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition73StateUpdateKernel
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-- Exact fiber of the joint compatible-output/state-update kernel. -/
theorem definition73CompatibleAtomStateUpdateJointKernel_apply {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition73CompatibleAtomStateUpdateJointKernel
        hpath epsilon zFixed state =
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed state).map
          (fun output ↦
            (output,
              presentation.definition73UpdateFixedPhaseTimeState hpath
                zFixed (state, output))) := by
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  exact definition73StateUpdateJointKernel_apply
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state

/-- Exact fiber of the state-only compatible atom update. -/
theorem definition73CompatibleAtomStateUpdateKernel_apply {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition73CompatibleAtomStateUpdateKernel
        hpath epsilon zFixed state =
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed state).map
          (fun output ↦
            presentation.definition73UpdateFixedPhaseTimeState hpath
              zFixed (state, output)) := by
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  exact definition73StateUpdateKernel_apply
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state

/-- Exact nonnegative-integral law for the retained-output update kernel. -/
theorem lintegral_definition73CompatibleAtomStateUpdateJointKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {Q : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ pair, Q pair
        ∂presentation.definition73CompatibleAtomStateUpdateJointKernel
          hpath epsilon zFixed state =
      ∫⁻ output,
        Q (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output))
        ∂presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
          zFixed state := by
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  exact lintegral_definition73StateUpdateJointKernel
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state hQ

/-- Exact nonnegative-integral law for the state-only compatible update. -/
theorem lintegral_definition73CompatibleAtomStateUpdateKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {Q : Definition73FixedPhaseTimeState d M zFixed → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ next, Q next
        ∂presentation.definition73CompatibleAtomStateUpdateKernel
          hpath epsilon zFixed state =
      ∫⁻ output,
        Q (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (state, output))
        ∂presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
          zFixed state := by
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  exact lintegral_definition73StateUpdateKernel
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state hQ

/-- The retained-output compatible update kernel is s-finite. -/
theorem isSFiniteKernel_definition73CompatibleAtomStateUpdateJointKernel
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (presentation.definition73CompatibleAtomStateUpdateJointKernel
        hpath epsilon zFixed) := by
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  exact isSFiniteKernel_definition73StateUpdateJointKernel
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-- The state-only compatible atom update kernel is s-finite. -/
theorem isSFiniteKernel_definition73CompatibleAtomStateUpdateKernel
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (presentation.definition73CompatibleAtomStateUpdateKernel
        hpath epsilon zFixed) := by
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  exact isSFiniteKernel_definition73StateUpdateKernel
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
