module

public import Boltzmann.Molecule.Definition73ForwardKernelTransport
public import Boltzmann.Molecule.Definition73RawAtomStateKernel
public import Boltzmann.Molecule.Definition73ScheduledFixedStateKernel

/-!
# Definition 7.3: exact fixed-to-raw scheduled state kernels

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4(3), and
Proposition 7.5 proof parts 2--3, printed pages 64--67.

This module propagates the actual local fixed-state forgetting theorem
through the existing forward kernel composition on the same literal atom
list. Every visited presentation has both written top edges integrated;
fullness is a sufficient corollary, not a substituted global premise.
The source state still carries the fixed boundary proof and the target
state is the all-edge phase/time carrier. The measurable forgetting map
is explicit on both initial and final states.

An exact list bridge identifies the existing scheduled kernel list with
the map of `List.ofFn schedule.atomAt`, and supplies prefix and full-list
specializations. No s-finiteness assumption is added. Empty lists and zero
prefixes retain the corresponding identity kernels. No chronological or
layer window, global associated Delta distribution, schedule independence,
physical indicator recursion or Proposition 7.5 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace RawIncidence

variable {M : RawIncidence}

/-- Fixed-compatible transitions on one actual atom list forget to the
corresponding raw transitions in exactly the same order. The integrated-top
premise is required only for visited atoms, including repeated visits. -/
theorem definition73FixedStateForwardComposition_map_forget_eq_raw_of_topEdgesIntegrated
    {d : ℕ} (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed) (atoms : List M.Atom)
    (hintegrated : ∀ atom ∈ atoms, (presentations atom).Definition73TopEdgesIntegrated)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition73ForwardKernelComposition
      (atoms.map fun atom ↦
        (presentations atom).definition73CompatibleAtomStateUpdateKernel
          hpath epsilon zFixed)).map definition73ForgetFixedPhaseTimeState =
      (definition73ForwardKernelComposition
        (atoms.map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)).comap
        definition73ForgetFixedPhaseTimeState
        measurable_definition73ForgetFixedPhaseTimeState := by
  apply definition73ForwardKernelComposition_map_eq_comap atoms
    (fun atom ↦ (presentations atom).definition73CompatibleAtomStateUpdateKernel
      hpath epsilon zFixed)
    (fun atom ↦ (presentations atom).definition73RawAtomStateKernel epsilon)
    definition73ForgetFixedPhaseTimeState
    measurable_definition73ForgetFixedPhaseTimeState
  intro atom hmem
  exact (presentations atom).definition73CompatibleAtomStateUpdateKernel_map_forget_eq_raw_of_topEdgesIntegrated
    (hintegrated atom hmem) hpath epsilon zFixed

/-- Fullness supplies integrated top edges at every visited atom; the
literal list and the fixed initial-state boundary remain unchanged. -/
theorem definition73FixedStateForwardComposition_map_forget_eq_raw_of_full
    {d : ℕ} (presentations : M.Definition73AtomBranchPresentationFamily)
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed) (atoms : List M.Atom)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition73ForwardKernelComposition
      (atoms.map fun atom ↦
        (presentations atom).definition73CompatibleAtomStateUpdateKernel
          hpath epsilon zFixed)).map definition73ForgetFixedPhaseTimeState =
      (definition73ForwardKernelComposition
        (atoms.map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)).comap
        definition73ForgetFixedPhaseTimeState
        measurable_definition73ForgetFixedPhaseTimeState :=
  definition73FixedStateForwardComposition_map_forget_eq_raw_of_topEdgesIntegrated
    presentations hpath atoms
    (fun atom _ ↦ (presentations atom).topEdgesIntegrated_of_full hfull)
    epsilon zFixed

/-- The existing scheduled fixed-state list is exactly the atomwise map of
the actual schedule enumeration. This is a literal list equality, not a
length or cardinality comparison. -/
theorem definition73ScheduledFixedStateKernelList_eq_map_atoms
    {d : ℕ} (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed) (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition73ScheduledFixedStateKernelList presentations hpath schedule
        epsilon zFixed =
      (List.ofFn schedule.atomAt).map fun atom ↦
        (presentations atom).definition73CompatibleAtomStateUpdateKernel
          hpath epsilon zFixed := by
  simp only [definition73ScheduledFixedStateKernelList,
    definition73ScheduledFixedStateAtomKernel, List.map_ofFn, Function.comp_def]

/-- The literal scheduled fixed-state prefix forgets to the raw transitions
at the exact first schedule atoms. No obligation is imposed on later atoms. -/
theorem definition73ScheduledFixedStatePrefixKernel_map_forget_eq_raw_of_topEdgesIntegrated
    {d : ℕ} (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed) (schedule : M.Definition73AtomLinearization)
    (count : Fin (M.atomCount + 1))
    (hintegrated : ∀ atom ∈ (List.ofFn schedule.atomAt).take count.1,
      (presentations atom).Definition73TopEdgesIntegrated)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition73ScheduledFixedStatePrefixKernel presentations hpath schedule
      epsilon zFixed count).map definition73ForgetFixedPhaseTimeState =
      (definition73ForwardKernelComposition
        (((List.ofFn schedule.atomAt).take count.1).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)).comap
        definition73ForgetFixedPhaseTimeState
        measurable_definition73ForgetFixedPhaseTimeState := by
  rw [definition73ScheduledFixedStatePrefixKernel,
    definition73ScheduledFixedStateKernelList_eq_map_atoms,
    ← List.map_take]
  exact definition73FixedStateForwardComposition_map_forget_eq_raw_of_topEdgesIntegrated
    presentations hpath ((List.ofFn schedule.atomAt).take count.1)
    hintegrated epsilon zFixed

/-- Full-molecule specialization of every literal scheduled prefix,
including zero and the complete schedule. -/
theorem definition73ScheduledFixedStatePrefixKernel_map_forget_eq_raw_of_full
    {d : ℕ} (presentations : M.Definition73AtomBranchPresentationFamily)
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization) (count : Fin (M.atomCount + 1))
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition73ScheduledFixedStatePrefixKernel presentations hpath schedule
      epsilon zFixed count).map definition73ForgetFixedPhaseTimeState =
      (definition73ForwardKernelComposition
        (((List.ofFn schedule.atomAt).take count.1).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)).comap
        definition73ForgetFixedPhaseTimeState
        measurable_definition73ForgetFixedPhaseTimeState :=
  definition73ScheduledFixedStatePrefixKernel_map_forget_eq_raw_of_topEdgesIntegrated
    presentations hpath schedule count
    (fun atom _ ↦ (presentations atom).topEdgesIntegrated_of_full hfull)
    epsilon zFixed

/-- The existing complete scheduled fixed-state kernel forgets to raw
composition over `schedule.atomAt 0`, then `schedule.atomAt 1`, and so on. -/
theorem definition73ScheduledFixedStateKernel_map_forget_eq_raw_of_topEdgesIntegrated
    {d : ℕ} (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed) (schedule : M.Definition73AtomLinearization)
    (hintegrated : ∀ atom, (presentations atom).Definition73TopEdgesIntegrated)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition73ScheduledFixedStateKernel presentations hpath schedule
      epsilon zFixed).map definition73ForgetFixedPhaseTimeState =
      (definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)).comap
        definition73ForgetFixedPhaseTimeState
        measurable_definition73ForgetFixedPhaseTimeState := by
  rw [definition73ScheduledFixedStateKernel,
    definition73ScheduledFixedStateKernelList_eq_map_atoms]
  exact definition73FixedStateForwardComposition_map_forget_eq_raw_of_topEdgesIntegrated
    presentations hpath (List.ofFn schedule.atomAt)
    (fun atom _ ↦ hintegrated atom) epsilon zFixed

/-- Fullness closes the local compatibility condition at every schedule
entry while retaining the explicit fixed-to-all-edge state projection. -/
theorem definition73ScheduledFixedStateKernel_map_forget_eq_raw_of_full
    {d : ℕ} (presentations : M.Definition73AtomBranchPresentationFamily)
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition73ScheduledFixedStateKernel presentations hpath schedule
      epsilon zFixed).map definition73ForgetFixedPhaseTimeState =
      (definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)).comap
        definition73ForgetFixedPhaseTimeState
        measurable_definition73ForgetFixedPhaseTimeState :=
  definition73ScheduledFixedStateKernel_map_forget_eq_raw_of_topEdgesIntegrated
    presentations hpath schedule
    (fun atom ↦ (presentations atom).topEdgesIntegrated_of_full hfull)
    epsilon zFixed

end RawIncidence

end

end Boltzmann.Molecule
