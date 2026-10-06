module

public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Definition 7.3: actual regular states are exact Dirac fixed points

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.5),
printed page 64, and the descendant-first construction in Proposition 7.5.

Reading an atom's own outgoing phases and stored time and writing them back
does not change the actual all-edge/time state. If that state satisfies the
existing literal strict regular-contact equations, the actual local output
kernel is the Dirac measure at precisely those coordinates. Its actual
state-update kernel is therefore the Dirac measure at the original state.
The coefficient one comes from the proved local regular-contact fiber law,
not from almost-everywhere support or an assumed mass normalization.

Any finite list of actual atoms consequently fixes a state satisfying the
regular-contact equations at every visited atom. The list may be empty,
contain repetitions, or have any order: this statement starts from an
already consistent complete state, and does not assert that arbitrary
initial seeds or arbitrary execution orders produce such a state. All real
diameters, natural dimensions, original C/O kinds, and literal shared-edge
coordinates remain unchanged. No chronology, physical realization, global
Delta, fixed-end disintegration, or Proposition 7.5 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom} {d : ℕ}

/-- Reading the actual two outgoing phases and own time, then writing those
same values, is the identity on the complete all-edge/time state. No path
or distinct-edge premise is needed for this literal read/write identity. -/
theorem updateAllEdgePhaseTimeState_kernelOutputCoordinates
    (presentation : M.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    presentation.updateAllEdgePhaseTimeState state
        (presentation.kernelOutputCoordinates state) = state := by
  simp [updateAllEdgePhaseTimeState, kernelOutputCoordinates,
    updateOutgoingAllEdgePhase, outgoingPhasePair]

/-- At a state satisfying its own literal regular-contact equations, the
actual raw atom transition is exactly its Dirac measure. This uses the
existing local Dirac fiber formula and the exact actual read/write map. -/
theorem definition73RawAtomStateKernel_eq_dirac_of_mem_regularContactStateSet
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon) :
    presentation.definition73RawAtomStateKernel epsilon state =
      Measure.dirac state := by
  rcases hregular with ⟨htime, hradius, hserial⟩
  have hlocal : presentation.definition73RawAtomPhaseTimeKernel epsilon state =
      Measure.dirac (presentation.kernelOutputCoordinates state) := by
    rw [presentation.definition73RawAtomPhaseTimeKernel_apply,
      definition73PhaseTimeRegularContactKernel_eq_dirac
        (M.atomKind atom) (presentation.incomingPhasePair state.1) htime hradius]
    congr 1
    exact Prod.ext hserial.symm rfl
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      presentation.updateAllEdgePhaseTimeState state output) :=
    presentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [presentation.definition73RawAtomStateKernel_apply, hlocal,
    Measure.map_dirac' hupdate,
    presentation.updateAllEdgePhaseTimeState_kernelOutputCoordinates]

end RawIncidence.Definition73AtomBranchPresentation

/-- Every finite literal atom list fixes an already regular complete state
as an exact Dirac measure. Only the visited atoms' existing contact equations
are required; order, multiplicities, and the empty list are retained. -/
theorem definition73ForwardRawAtomStateKernel_eq_dirac_of_regularContact
    {M : RawIncidence} {d : ℕ} (atoms : List M.Atom)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom ∈ atoms,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    definition73ForwardKernelComposition
        (atoms.map fun atom ↦ (presentations atom).definition73RawAtomStateKernel epsilon)
        state = Measure.dirac state := by
  revert hregular
  induction atoms using List.reverseRecOn with
  | nil =>
      intro _
      simp only [List.map_nil, definition73ForwardKernelComposition_nil, Kernel.id_apply]
  | append_singleton atoms atom ih =>
      intro hregular
      have hprefix : ∀ current ∈ atoms,
          state ∈ (presentations current).definition73RegularContactStateSet epsilon := by
        intro current hcurrent
        exact hregular current (by simp only [List.mem_append]; exact Or.inl hcurrent)
      have hlast : state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
        hregular atom (by simp)
      rw [List.map_append, List.map_singleton,
        definition73ForwardKernelComposition_append_singleton_apply, ih hprefix,
        Measure.dirac_bind
          (Kernel.measurable ((presentations atom).definition73RawAtomStateKernel epsilon))]
      exact (presentations atom).definition73RawAtomStateKernel_eq_dirac_of_mem_regularContactStateSet
        epsilon state hlast

end

end Boltzmann.Molecule
