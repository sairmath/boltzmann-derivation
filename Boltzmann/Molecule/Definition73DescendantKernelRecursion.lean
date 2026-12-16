module

public import Boltzmann.Molecule.Definition73AtomLinearization
public import Boltzmann.Molecule.Definition73CompatibleOutputInsertion
public import Mathlib.Probability.Kernel.Composition.CompProd

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: descendant-first state-dependent kernel recursion

This production module first isolates the measure-theoretic operation needed by
the chronological Definition 7.3 construction.  A state-dependent output
kernel is coupled to the old state, followed by a jointly measurable
deterministic update, and the old output coordinate is then discarded.  The
construction uses `Kernel.compProd`; it is not an atomwise product measure.

The finite recursion deliberately composes a list `[K0, ..., Kn]` as
`Kn ∘ₖ ... ∘ₖ K0`, so a child-to-parent atom list is evaluated in that
same forward order.  The molecule specialization below retains fixed-end
compatibility by restricting the raw local output fiber to an exact subtype.
That restriction may lose mass.  No Markov, support, `Delta_n`, equation
(7.15), Proposition 7.5, or schedule-independence claim is made here.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

/-! ## Generic jointly updated state kernels -/

variable {State Output : Type*}
  [MeasurableSpace State] [MeasurableSpace Output]

/-- Couple a state-dependent output kernel to the state produced by a
jointly measurable deterministic update.  The result retains both the local
output and the updated state, in that order. -/
def definition73StateUpdateJointKernel
    (kernel : Kernel State Output) (update : State × Output → State)
    (hupdate : Measurable update) : Kernel State (Output × State) :=
  kernel.compProd (Kernel.deterministic update hupdate)

/-- Exact iterated-integral formula for the output/update coupling. -/
theorem lintegral_definition73StateUpdateJointKernel
    (kernel : Kernel State Output) [IsSFiniteKernel kernel]
    (update : State × Output → State) (hupdate : Measurable update)
    (state : State) {Q : Output × State → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ pair, Q pair
        ∂definition73StateUpdateJointKernel kernel update hupdate state =
      ∫⁻ output, Q (output, update (state, output)) ∂kernel state := by
  rw [definition73StateUpdateJointKernel,
    Kernel.lintegral_compProd kernel
      (Kernel.deterministic update hupdate) state hQ]
  apply lintegral_congr
  intro output
  exact Kernel.lintegral_deterministic' hupdate
    (hQ.comp measurable_prodMk_left)

/-- Fiberwise, the coupled kernel is the pushforward of the raw output
fiber by the graph of the state update. -/
theorem definition73StateUpdateJointKernel_apply
    (kernel : Kernel State Output) [IsSFiniteKernel kernel]
    (update : State × Output → State) (hupdate : Measurable update)
    (state : State) :
    definition73StateUpdateJointKernel kernel update hupdate state =
      (kernel state).map
        (fun output ↦ (output, update (state, output))) := by
  let graph : Output → Output × State :=
    fun output ↦ (output, update (state, output))
  have hgraph : Measurable graph :=
    measurable_id.prodMk
      (hupdate.comp (measurable_const.prodMk measurable_id))
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_definition73StateUpdateJointKernel kernel update hupdate
      state hQ,
    MeasureTheory.lintegral_map hQ hgraph]

/-- Discard the local output after applying the deterministic update. -/
def definition73StateUpdateKernel
    (kernel : Kernel State Output) (update : State × Output → State)
    (hupdate : Measurable update) : Kernel State State :=
  (definition73StateUpdateJointKernel kernel update hupdate).map Prod.snd

/-- The updated-state fiber is exactly the pushforward of the raw local
output fiber by the state-dependent update map. -/
theorem definition73StateUpdateKernel_apply
    (kernel : Kernel State Output) [IsSFiniteKernel kernel]
    (update : State × Output → State) (hupdate : Measurable update)
    (state : State) :
    definition73StateUpdateKernel kernel update hupdate state =
      (kernel state).map (fun output ↦ update (state, output)) := by
  have hgraph : Measurable
      (fun output : Output ↦ (output, update (state, output))) :=
    measurable_id.prodMk
      (hupdate.comp (measurable_const.prodMk measurable_id))
  rw [definition73StateUpdateKernel,
    Kernel.map_apply _ measurable_snd,
    definition73StateUpdateJointKernel_apply kernel update hupdate state,
    Measure.map_map measurable_snd hgraph]
  rfl

/-- Nonnegative integration against the updated-state fiber is integration
of the test after the literal state update against the raw output fiber. -/
theorem lintegral_definition73StateUpdateKernel
    (kernel : Kernel State Output) [IsSFiniteKernel kernel]
    (update : State × Output → State) (hupdate : Measurable update)
    (state : State) {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ next, Q next
        ∂definition73StateUpdateKernel kernel update hupdate state =
      ∫⁻ output, Q (update (state, output)) ∂kernel state := by
  rw [definition73StateUpdateKernel_apply kernel update hupdate state]
  exact MeasureTheory.lintegral_map hQ
    (hupdate.comp (measurable_const.prodMk measurable_id))

/-- S-finiteness is preserved by coupling to a deterministic update and by
discarding the retained local output. -/
theorem isSFiniteKernel_definition73StateUpdateJointKernel
    (kernel : Kernel State Output) [IsSFiniteKernel kernel]
    (update : State × Output → State) (hupdate : Measurable update) :
    IsSFiniteKernel
      (definition73StateUpdateJointKernel kernel update hupdate) := by
  unfold definition73StateUpdateJointKernel
  infer_instance

/-- The state-only update kernel remains s-finite. -/
theorem isSFiniteKernel_definition73StateUpdateKernel
    (kernel : Kernel State Output) [IsSFiniteKernel kernel]
    (update : State × Output → State) (hupdate : Measurable update) :
    IsSFiniteKernel (definition73StateUpdateKernel kernel update hupdate) := by
  letI : IsSFiniteKernel
      (definition73StateUpdateJointKernel kernel update hupdate) :=
    isSFiniteKernel_definition73StateUpdateJointKernel kernel update hupdate
  unfold definition73StateUpdateKernel
  infer_instance

/-! ## Forward composition of a finite list -/

/-- Compose the list `[K0, ..., Kn]` so that `K0` acts first and `Kn` acts
last.  This direction is frozen explicitly because the paper's atom order is
descendant-first. -/
def definition73ForwardKernelComposition
    (kernels : List (Kernel State State)) : Kernel State State :=
  kernels.foldl (fun accumulated next ↦ next ∘ₖ accumulated) Kernel.id

@[simp]
theorem definition73ForwardKernelComposition_nil :
    definition73ForwardKernelComposition
        ([] : List (Kernel State State)) = Kernel.id :=
  rfl

/-- Appending one transition on the right makes it the last transition
executed by the composite. -/
theorem definition73ForwardKernelComposition_append_singleton
    (kernels : List (Kernel State State)) (next : Kernel State State) :
    definition73ForwardKernelComposition (kernels ++ [next]) =
      next ∘ₖ definition73ForwardKernelComposition kernels := by
  simp [definition73ForwardKernelComposition, List.foldl_append]

/-- Exact successor fiber: first run the accumulated prefix, then bind the
new last transition. -/
theorem definition73ForwardKernelComposition_append_singleton_apply
    (kernels : List (Kernel State State)) (next : Kernel State State)
    (state : State) :
    definition73ForwardKernelComposition (kernels ++ [next]) state =
      (definition73ForwardKernelComposition kernels state).bind next := by
  rw [definition73ForwardKernelComposition_append_singleton,
    Kernel.comp_apply]

/-- Successor nonnegative-integral formula, retaining the same forward
execution direction. -/
theorem lintegral_definition73ForwardKernelComposition_append_singleton
    (kernels : List (Kernel State State)) (next : Kernel State State)
    (state : State) {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ final, Q final
        ∂definition73ForwardKernelComposition (kernels ++ [next]) state =
      ∫⁻ middle, ∫⁻ final, Q final ∂next middle
        ∂definition73ForwardKernelComposition kernels state := by
  rw [definition73ForwardKernelComposition_append_singleton,
    Kernel.lintegral_comp next
      (definition73ForwardKernelComposition kernels) state hQ]

/-! ## Literal molecule state and its raw atom kernel -/

/-- The local output carrier in the phase-before-time representation used by
the literal molecule state. -/
abbrev Definition73LocalPhaseTimeOutput (d : ℕ) :=
  (PhasePoint d × PhasePoint d) × ℝ

/-- The integrated phase variables with the fixed nonempty-end block held at
`zFixed`, together with one real time at every actual atom. -/
abbrev Definition73FixedPhaseTimeState (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M) :=
  Definition73FixedPhaseFiber d M zFixed × Definition73RealAtomTimes M

/-- Forget the proof of fixed-end agreement, without changing any literal
edge phase or atom time coordinate. -/
def definition73ForgetFixedPhaseTimeState {d : ℕ} {M : RawIncidence}
    {zFixed : Definition73FixedPhaseConfiguration d M} :
    Definition73FixedPhaseTimeState d M zFixed →
      Definition73AllEdgeRealAssociatedVariables d M :=
  fun state ↦ (state.1.1, state.2)

/-- The fixed-state forgetful bridge is measurable. -/
theorem measurable_definition73ForgetFixedPhaseTimeState
    {d : ℕ} {M : RawIncidence}
    {zFixed : Definition73FixedPhaseConfiguration d M} :
    Measurable
      (definition73ForgetFixedPhaseTimeState
        (d := d) (M := M) (zFixed := zFixed)) := by
  unfold definition73ForgetFixedPhaseTimeState
  exact (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-- Pull the existing strict regular-contact phase--time kernel back along
the actual two incoming edge readers of an all-edge state.  The diameter is
an external parameter; the atom time already stored in the state is not read
by this raw local fiber. -/
def definition73RawAtomPhaseTimeKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d M)
      (Definition73LocalPhaseTimeOutput d) :=
  (definition73PhaseTimeRegularContactKernel d (M.atomKind atom)).comap
    (fun state ↦ presentation.kernelInputCoordinates (epsilon, state.1))
    (presentation.measurable_kernelInputCoordinates.comp
      (measurable_const.prodMk measurable_fst))

/-- Exact raw atom fiber at the literal phases currently stored on its two
incoming edges. -/
theorem definition73RawAtomPhaseTimeKernel_apply {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    presentation.definition73RawAtomPhaseTimeKernel epsilon state =
      definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
        (epsilon, presentation.incomingPhasePair state.1) := by
  rw [definition73RawAtomPhaseTimeKernel, Kernel.comap_apply]
  rfl

/-- The raw state-dependent atom-output kernel is s-finite. -/
theorem isSFiniteKernel_definition73RawAtomPhaseTimeKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) :
    IsSFiniteKernel
      (presentation.definition73RawAtomPhaseTimeKernel (d := d) epsilon) := by
  letI : IsSFiniteKernel
      (definition73PhaseTimeRegularContactKernel d (M.atomKind atom)) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d
      (M.atomKind atom)
  unfold definition73RawAtomPhaseTimeKernel
  infer_instance

/-- Pull the raw all-edge atom kernel further back along the exact forgetful
map from a supplied fixed-parameter phase--time fiber. -/
def definition73RawFixedAtomPhaseTimeKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73LocalPhaseTimeOutput d) :=
  (presentation.definition73RawAtomPhaseTimeKernel epsilon).comap
    definition73ForgetFixedPhaseTimeState
    measurable_definition73ForgetFixedPhaseTimeState

/-- The fixed-state raw fiber is literally the unrestricted raw atom fiber
at the forgotten all-edge state. -/
theorem definition73RawFixedAtomPhaseTimeKernel_apply {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed
        state =
      presentation.definition73RawAtomPhaseTimeKernel epsilon
        (definition73ForgetFixedPhaseTimeState state) := by
  rw [definition73RawFixedAtomPhaseTimeKernel, Kernel.comap_apply]

/-- S-finiteness survives restriction of the input carrier to the fixed
phase--time fiber. -/
theorem isSFiniteKernel_definition73RawFixedAtomPhaseTimeKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (presentation.definition73RawFixedAtomPhaseTimeKernel epsilon
        zFixed) := by
  letI : IsSFiniteKernel
      (presentation.definition73RawAtomPhaseTimeKernel (d := d) epsilon) :=
    presentation.isSFiniteKernel_definition73RawAtomPhaseTimeKernel epsilon
  unfold definition73RawFixedAtomPhaseTimeKernel
  infer_instance

/-! ## Exact fixed-compatible local-output restriction -/

/-- The measurable locus of local phase--time outputs whose phase pair is
compatible with the supplied fixed-end parameters.  The time coordinate is
unrestricted. -/
def compatibleLocalPhaseTimeOutputSet {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Set (Definition73LocalPhaseTimeOutput d) :=
  {output |
    presentation.Definition73OutgoingPairCompatibleWithFixed
      zFixed output.1}

/-- The exact subtype of fixed-compatible local phase--time outputs. -/
abbrev Definition73CompatibleLocalPhaseTimeOutput {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :=
  presentation.compatibleLocalPhaseTimeOutputSet zFixed

/-- Fixed-output compatibility is a measurable condition on the local
phase--time carrier. -/
theorem measurableSet_compatibleLocalPhaseTimeOutputSet {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    MeasurableSet
      (presentation.compatibleLocalPhaseTimeOutputSet zFixed) := by
  by_cases hfirst :
      M.portEdge presentation.topFirst ∈ M.fixedEndEdges
  · by_cases hsecond :
        M.portEdge presentation.topSecond ∈ M.fixedEndEdges
    · have hfirstMeas : MeasurableSet
          {output : Definition73LocalPhaseTimeOutput d |
            output.1.1 =
              zFixed ⟨M.portEdge presentation.topFirst, hfirst⟩} :=
        measurableSet_eq_fun
          (measurable_fst.comp measurable_fst) measurable_const
      have hsecondMeas : MeasurableSet
          {output : Definition73LocalPhaseTimeOutput d |
            output.1.2 =
              zFixed ⟨M.portEdge presentation.topSecond, hsecond⟩} :=
        measurableSet_eq_fun
          (measurable_snd.comp measurable_fst) measurable_const
      convert hfirstMeas.inter hsecondMeas using 1
      ext output
      simp [compatibleLocalPhaseTimeOutputSet,
        Definition73OutgoingPairCompatibleWithFixed, hfirst, hsecond]
    · have hfirstMeas : MeasurableSet
          {output : Definition73LocalPhaseTimeOutput d |
            output.1.1 =
              zFixed ⟨M.portEdge presentation.topFirst, hfirst⟩} :=
        measurableSet_eq_fun
          (measurable_fst.comp measurable_fst) measurable_const
      convert hfirstMeas using 1
      ext output
      simp [compatibleLocalPhaseTimeOutputSet,
        Definition73OutgoingPairCompatibleWithFixed, hfirst, hsecond]
  · by_cases hsecond :
        M.portEdge presentation.topSecond ∈ M.fixedEndEdges
    · have hsecondMeas : MeasurableSet
          {output : Definition73LocalPhaseTimeOutput d |
            output.1.2 =
              zFixed ⟨M.portEdge presentation.topSecond, hsecond⟩} :=
        measurableSet_eq_fun
          (measurable_snd.comp measurable_fst) measurable_const
      convert hsecondMeas using 1
      ext output
      simp [compatibleLocalPhaseTimeOutputSet,
        Definition73OutgoingPairCompatibleWithFixed, hfirst, hsecond]
    · convert MeasurableSet.univ using 1
      ext output
      simp [compatibleLocalPhaseTimeOutputSet,
        Definition73OutgoingPairCompatibleWithFixed, hfirst, hsecond]

/-- The subtype coercion is the explicit measurable embedding of compatible
local outputs into the raw local-output carrier. -/
theorem measurableEmbedding_compatibleLocalPhaseTimeOutput_val {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    MeasurableEmbedding
      ((↑) : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
        Definition73LocalPhaseTimeOutput d) :=
  MeasurableEmbedding.subtype_coe
    (presentation.measurableSet_compatibleLocalPhaseTimeOutputSet zFixed)

/-- Pull each raw fixed-state output fiber back to the exact compatible
subtype.  This is a restriction of mass, not a normalization. -/
def definition73CompatibleAtomPhaseTimeKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
  Kernel.comapRight
    (presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed)
    (presentation.measurableEmbedding_compatibleLocalPhaseTimeOutput_val
      zFixed)

/-- Mapping a compatible output back to the ambient carrier is exactly the
raw atom kernel restricted to the compatibility locus. -/
theorem definition73CompatibleAtomPhaseTimeKernel_map_val {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed).map Subtype.val =
      (presentation.definition73RawFixedAtomPhaseTimeKernel epsilon
        zFixed).restrict
          (presentation.measurableSet_compatibleLocalPhaseTimeOutputSet
            zFixed) := by
  ext state
  rw [Kernel.map_apply _ measurable_subtype_coe,
    definition73CompatibleAtomPhaseTimeKernel, Kernel.comapRight_apply,
    map_comap_subtype_coe
      (presentation.measurableSet_compatibleLocalPhaseTimeOutputSet zFixed),
    Kernel.restrict_apply]

/-- The compatible fiber has exactly the raw mass of the compatibility
locus; no renormalization is performed. -/
theorem definition73CompatibleAtomPhaseTimeKernel_apply_univ {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed
        state Set.univ =
      presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed
        state (presentation.compatibleLocalPhaseTimeOutputSet zFixed) := by
  rw [definition73CompatibleAtomPhaseTimeKernel,
    Kernel.comapRight_apply' _ _ _ MeasurableSet.univ]
  simp only [Set.image_univ, Subtype.range_coe]

/-- Compatibility restriction can only lose fiber mass. -/
theorem definition73CompatibleAtomPhaseTimeKernel_apply_univ_le {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed
        state Set.univ ≤
      presentation.definition73RawFixedAtomPhaseTimeKernel epsilon zFixed
        state Set.univ := by
  rw [presentation.definition73CompatibleAtomPhaseTimeKernel_apply_univ
    epsilon zFixed state]
  exact measure_mono (Set.subset_univ _)

/-- The compatibility-restricted atom-output kernel remains s-finite. -/
theorem isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) := by
  letI : IsSFiniteKernel
      (presentation.definition73RawFixedAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73RawFixedAtomPhaseTimeKernel
      epsilon zFixed
  unfold definition73CompatibleAtomPhaseTimeKernel
  infer_instance

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
