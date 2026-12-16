module

public import Boltzmann.Molecule.Definition73RegularStateFixedPoint
public import Boltzmann.Molecule.Definition73GrowingHistoryRecursion

/-!
# Every actual regular stopped prefix is its exact Dirac history

Locked source: arXiv:2408.07818v3, Definition 7.3 and the finite local
construction in Proposition 7.5, printed pages 64--67. Only the atoms
strictly before the stopping count are required to satisfy their original
regular-contact equations. The actual growing kernel at the state's
literal bottom tuple is then Dirac at its literal full-output prefix.

The coefficient one comes from the existing actual local phase--time
Dirac formula and exact read/write fixed point, iterated on the actual
scheduled prefix. The proved whole-history chart and SAME-count growing
projection transport this equality to the independent growing recursion.
Thus no mass-one statement is inferred from almost-everywhere support.

All original bottom ends and all recorded phase pairs and real times are
retained. The empty prefix and terminal count are included. No future
regularity, time ordering, time injectivity, whole domain D, positive
radius or dimension, fullness, physical reduction or prescribed dynamics
is assumed. This is not a projection of a completed future composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- At the literal bottom of any original state whose already visited
atoms are regular, the actual stopped growing law is exactly Dirac at
that state's complete output/time prefix. Unvisited atoms are unrestricted. -/
theorem definition73GrowingHistoryPrefixKernel_eq_dirac_of_regularPrefix
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (hregular : ∀ atom : M.Atom, (schedule.indexOf atom).val < count →
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count hcount
        (definition73BottomEndPhaseRestriction state.1) =
      Measure.dirac (schedule.definition73GrowingHistoryPrefixProjection hcount
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state)) := by
  let atoms : List M.Atom := (List.ofFn schedule.atomAt).take count
  have visited : ∀ atom ∈ atoms,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom member
    obtain ⟨position, before, equal⟩ := List.mem_take_iff_getElem.mp member
    have beforeCount : position < count := lt_of_lt_of_le before (min_le_left _ _)
    have beforeAtoms : position < M.atomCount := beforeCount.trans_le hcount
    have atPosition : schedule.atomAt ⟨position, beforeAtoms⟩ = atom := by
      simpa only [List.getElem_ofFn] using equal
    apply hregular atom
    rw [← atPosition, schedule.indexOf_atomAt]
    exact beforeCount
  have fixed := definition73ForwardRawAtomStateKernel_eq_dirac_of_regularContact
    atoms presentations epsilon state visited
  have chartMeasurable :=
    (definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations).measurable
  have charted := congrArg
    (fun kernel : Kernel (Definition73AllEdgeRealAssociatedVariables d M)
        (Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d)) ↦ kernel state)
    (definition73ForwardRawAtomStateKernel_map_historyEquiv
      hpath presentations atoms epsilon)
  rw [Kernel.map_apply _ chartMeasurable, fixed,
    Measure.map_dirac' chartMeasurable, Kernel.comap_apply] at charted
  have historyFixed :
      definition73ForwardKernelComposition
          (((List.ofFn schedule.atomAt).map fun atom ↦
            definition73AtomOutputHistoryKernel hpath presentations atom epsilon).take count)
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state) =
        Measure.dirac (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state) := by
    simpa only [atoms, List.map_take] using charted.symm
  have prefixMeasurable :=
    schedule.measurable_definition73GrowingHistoryPrefixProjection (d := d) hcount
  have projected := congrArg
    (fun kernel : Kernel
        (Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d))
        (Definition73GrowingHistoryPrefix d M count) ↦
      kernel (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state))
    (schedule.definition73ActualHistoryPrefix_map_eq_growing
      hpath presentations epsilon count hcount)
  rw [Kernel.map_apply _ prefixMeasurable, historyFixed,
    Measure.map_dirac' prefixMeasurable, Kernel.comap_apply] at projected
  exact projected.symm

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
