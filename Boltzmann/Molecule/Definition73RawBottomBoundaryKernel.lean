module

public import Boltzmann.Molecule.Definition73ScheduledSeedIndependence
public import Boltzmann.Molecule.Definition73InputSignIsolation
public import Boltzmann.Molecule.Definition73ScheduledKernelSFinite
public import Boltzmann.Molecule.Definition75HeadBoundaryKernel

/-!
# Definition 7.3: a seed-independent raw bottom-boundary kernel

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. Equations (7.10) and (7.13) fix every bottom-end
phase, including empty ends. The actual raw scheduled kernel can now be
parameterized by precisely that boundary: a measurable zero extension
supplies a concrete initial state, and the proved seed-independence theorem
identifies it with every other extension of the same boundary.

The actual finite composition is s-finite and preserves its bottom phases
almost everywhere. Its boundary pushforward retains its actual total mass,
not an assumed unit mass. This is the regular, all-real-time construction
for one fixed schedule and presentation family. No general fixed-end
restriction, chronological domain, global Delta/(7.6), physical indicator
or Proposition 7.5 conclusion is supplied by naming this kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A measurable extension of the literal bottom phases; every nonbottom
phase and every atom time is initialized to zero only as a choice of seed. -/
def definition73BottomSeed
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge ↦ if h : M.IsBottomEnd edge then bottom ⟨edge, h⟩ else 0,
    fun _ ↦ 0)

/-- The explicit seed retains each actual bottom-end value. -/
@[simp] theorem definition73BottomSeed_bottom
    (bottom : Definition73BottomEndPhaseConfiguration d M) (edge : M.BottomEnd) :
    (definition73BottomSeed bottom).1 edge.1 = bottom edge := by
  simp only [definition73BottomSeed, dite_eq_left edge.2]

/-- The zero extension is jointly measurable in the full bottom boundary. -/
theorem measurable_definition73BottomSeed :
    Measurable (definition73BottomSeed (d := d) (M := M)) := by
  refine Measurable.prodMk ?_ measurable_const
  apply Measurable.of_eval
  intro edge
  by_cases h : M.IsBottomEnd edge
  · simpa only [definition73BottomSeed, dite_eq_left h] using
      (measurable_pi_apply (⟨edge, h⟩ : M.BottomEnd))
  · simpa only [definition73BottomSeed, dite_eq_right h] using
      (measurable_const : Measurable
        (fun _ : Definition73BottomEndPhaseConfiguration d M ↦ (0 : PhasePoint d)))

/-- Restricting the explicit seed is literally the original boundary. -/
@[simp] theorem definition73BottomEndPhaseRestriction_bottomSeed
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    definition73BottomEndPhaseRestriction (definition73BottomSeed bottom).1 = bottom := by
  funext edge
  exact definition73BottomSeed_bottom bottom edge

namespace RawIncidence.Definition73AtomLinearization

/-- The actual raw full-schedule kernel, now with only the literal bottom
phases as input. The zero seed will be eliminated by the exact theorem below. -/
def definition73RawBottomBoundaryKernel
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73BottomEndPhaseConfiguration d M)
      (Definition73AllEdgeRealAssociatedVariables d M) :=
  (definition73ForwardKernelComposition
    ((List.ofFn schedule.atomAt).map fun atom ↦
      (presentations atom).definition73RawAtomStateKernel epsilon)).comap
        definition73BottomSeed measurable_definition73BottomSeed

/-- Explicit defining bridge to the actual finite raw-state composition. -/
theorem definition73RawBottomBoundaryKernel_apply
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)
        (definition73BottomSeed bottom) := rfl

/-- Any initial state extending the same actual bottom phases gives exactly
this boundary kernel. All other initial phases and times are unrestricted. -/
theorem definition73RawBottomBoundaryKernel_apply_eq_of_bottomEndAgreement
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hbottom : ∀ edge : M.BottomEnd, state.1 edge.1 = bottom edge) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) state := by
  rw [definition73RawBottomBoundaryKernel_apply]
  apply schedule.definition73RawScheduledKernel_apply_eq_of_bottomEndAgreement
    hpath presentations epsilon
  intro edge
  exact (definition73BottomSeed_bottom bottom edge).trans (hbottom edge).symm

/-- The actual raw state kernel factors through its literal bottom-phase
reader, as an equality of kernels rather than an assumed factorization. -/
theorem definition73RawBottomBoundaryKernel_comap_eq_raw
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon).comap
        (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
          definition73BottomEndPhaseRestriction state.1)
        (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst) =
      definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) := by
  apply Kernel.ext
  intro state
  exact schedule.definition73RawBottomBoundaryKernel_apply_eq_of_bottomEndAgreement
    hpath presentations epsilon (definition73BottomEndPhaseRestriction state.1)
    state (fun _ ↦ rfl)

/-- S-finiteness is inherited from every actual raw atom transition; no
uniform mass bound or normalization premise is introduced. -/
theorem isSFiniteKernel_definition73RawBottomBoundaryKernel
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel
      (schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon) := by
  let kernels := (List.ofFn schedule.atomAt).map fun atom ↦
    (presentations atom).definition73RawAtomStateKernel (d := d) epsilon
  letI : IsSFiniteKernel (definition73ForwardKernelComposition kernels) := by
    apply isSFiniteKernel_definition73ForwardKernelComposition
    intro kernel hkernel
    obtain ⟨atom, _, rfl⟩ := List.mem_map.mp hkernel
    exact (presentations atom).isSFiniteKernel_definition73RawAtomStateKernel epsilon
  change IsSFiniteKernel ((definition73ForwardKernelComposition kernels).comap
    definition73BottomSeed measurable_definition73BottomSeed)
  infer_instance

/-- Every final state has exactly the supplied bottom boundary almost
everywhere under the actual raw kernel, including all empty ends. -/
theorem definition73RawBottomBoundaryKernel_ae_bottomEndPhase
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    ∀ᵐ final ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom,
      definition73BottomEndPhaseRestriction final.1 = bottom := by
  let boundary : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73BottomEndPhaseConfiguration d M :=
    fun state ↦ definition73BottomEndPhaseRestriction state.1
  have hboundary : Measurable boundary :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  have hseed : boundary (definition73BottomSeed bottom) = bottom :=
    definition73BottomEndPhaseRestriction_bottomSeed bottom
  rw [definition73RawBottomBoundaryKernel_apply]
  suffices hresult : ∀ᵐ final ∂definition73ForwardKernelComposition
      ((List.ofFn schedule.atomAt).map fun atom ↦
        (presentations atom).definition73RawAtomStateKernel epsilon)
      (definition73BottomSeed bottom),
      boundary final = boundary (definition73BottomSeed bottom) by
    simpa only [hseed] using hresult
  apply definition73ForwardKernelComposition_ae_invariant boundary hboundary
  intro kernel hkernel state
  obtain ⟨atom, _, rfl⟩ := List.mem_map.mp hkernel
  let presentation := presentations atom
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      presentation.updateAllEdgePhaseTimeState state output) :=
    presentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [presentation.definition73RawAtomStateKernel_apply]
  apply (ae_map_iff hupdate.aemeasurable
    (show MeasurableSet (boundary ⁻¹' {boundary state}) from
      (measurableSet_singleton _).preimage hboundary)).mpr
  exact Filter.Eventually.of_forall (fun output ↦ by
    funext edge
    exact presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath state.1 output.1 edge.1 edge.2)

/-- Boundary pushforward is the actual mass times its Dirac measure. In
particular, support does not assert that the kernel has total mass one. -/
theorem definition73RawBottomBoundaryKernel_map_bottomEndPhase
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        (fun final ↦ definition73BottomEndPhaseRestriction final.1) =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom Set.univ) •
        Measure.dirac bottom := by
  rw [Measure.map_congr
    (schedule.definition73RawBottomBoundaryKernel_ae_bottomEndPhase
      hpath presentations epsilon bottom)]
  exact Measure.map_const _ _

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
