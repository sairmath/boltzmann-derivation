module

public import Boltzmann.Molecule.Definition75HeadRemovalRegularStateTransport
public import Boltzmann.Molecule.Definition73AssembledGeneralAssociatedReduction
public import Boltzmann.Molecule.Definition73ODeletionAssembledTrajectory
public import Boltzmann.Molecule.Definition73ODeletionTimeDomain

/-!
# Actual associated reduction after canonical smallest-atom removal

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, 3.17
(including Footnote 6), 3.22, Remark 3.24, Definition 7.3, Remark 7.4
and Proposition 7.5 proof part 3, printed pages 27--30, 32--33 and
64--67, especially the retained original variables in (7.14)--(7.16).

The canonical retained state uses the actual upper-representative phases,
literal retained original clocks and the existing transported physical
line labels. Its complete associated reduction is constructed from the
ORIGINAL source regular-contact equations, whole strict D and separately
assumed injective clocks. Target regularity holds for any independently
chosen genuine presentation family. Target D and injectivity follow
privately from the existing kind-neutral clock transport results.

The structural deletion acts on the source with its head retagged to O;
no regularity of that retagged head is asserted or used. Retained atoms
keep their original C/O kinds. The actual generic assembled reduction
supplies all certificate fields, not merely event times or a candidate.
Its local clock subtracts the unchanged layer origin, never the head
clock. The public event reader makes the ORIGINAL origin explicit.

The removal input still requires source well-formedness, fullness and
zero schedule index. Dimension, lowest-layer and diameter positivity are
only the existing reduction requirements. Whole D is not a total time
order, and no earliest-clock premise is introduced. Empty lines and an
atom-free target retain their actual carriers. This is a reduction of
the explicitly assembled target trajectory, not an identification with
governing dynamics, a prescribed-prefix certificate, the physical
indicator recursion or the full Proposition 7.5 measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition75SmallestAtomRemovalInput

open Classical
open scoped NNReal

noncomputable section

variable {source : MoleculeData} {d : ℕ}
  (input : Definition75SmallestAtomRemovalInput source)

private theorem retainedTimes_eq
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (input.retainedAssociatedVariablesTransport state).2 =
      input.deletion.definition73RealAtomTimesTransport state.2 := by
  funext atom
  change (input.retainedAssociatedVariablesTransport state).2 atom =
    state.2 (input.deletion.atomEquiv.symm atom).1
  rw [input.retainedAssociatedVariablesTransport_time,
    input.retainedAtomEquiv_symm_apply_val]

private theorem retained_mem_realAssociatedTimeDomain
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    (input.retainedAssociatedVariablesTransport state).2 ∈
      definition73RealAssociatedTimeDomain input.deletionTarget.layers tau := by
  rw [retainedTimes_eq input state]
  exact input.deletion.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain
    tau state.2 hD

private theorem retainedTimes_injective
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hinjective : Function.Injective state.2) :
    Function.Injective (input.retainedAssociatedVariablesTransport state).2 := by
  rw [retainedTimes_eq input state]
  exact input.deletion.injective_definition73RealAtomTimesTransport state.2 hinjective

private theorem retainedLowestPositive
    (hlowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ input.deletionTarget.layers.bounds.ellLo := by
  rw [← input.deletionTarget_bounds_eq]
  exact hlowest

variable (hd : 2 ≤ d) (hlowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence)
  (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPresentations : input.deletionTarget.incidence.Definition73AtomBranchPresentationFamily)
  (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
  (hregular : ∀ atom,
    state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon)
  (hD : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
  (hinjective : Function.Injective state.2)

/-- The actual canonical retained inverse-clock assembly has the complete
associated reduction, derived from original-kind source data alone. -/
def definition73RetainedAssembledAssociatedReduction :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((input.deletionTarget.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm
        (input.retainedAssociatedVariablesTransport state)
    AssociatedTopologicalReduction input.deletionTarget epsilon
      (input.deletionTarget_wellFormed.linePathWellFormed.definition73AssembledTrajectory
        (input.deletion.definition73TransportNormalizedLineLabeling labels)
        shifted.1 shifted.2) tau.1 :=
  input.deletionTarget_wellFormed.definition73AssembledGeneralAssociatedReduction
    hd (retainedLowestPositive input hlowest)
    (input.deletion.definition73TransportNormalizedLineLabeling labels)
    targetPresentations tau hepsilon (input.retainedAssociatedVariablesTransport state)
    (input.all_mem_regularContactStateSet_retainedAssociatedVariablesTransport
      sourcePresentations epsilon state hregular targetPresentations)
    (retained_mem_realAssociatedTimeDomain input tau state hD)
    (retainedTimes_injective input state hinjective)

/-- Every actual target event retains its literal original atom clock,
shifted by the ORIGINAL layer origin rather than by the removed head time. -/
theorem definition73RetainedAssembledAssociatedReduction_eventTime
    (atom : input.deletionTarget.incidence.Atom) :
    ((input.definition73RetainedAssembledAssociatedReduction hd hlowest labels
      sourcePresentations targetPresentations tau hepsilon state hregular hD
      hinjective).events.eventTime atom : ℝ) =
      state.2 (input.retainedAtomEquiv.symm atom).1 -
        ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) := by
  unfold definition73RetainedAssembledAssociatedReduction
  simpa only [input.retainedAssociatedVariablesTransport_time,
    ← input.deletionTarget_bounds_eq] using
    input.deletionTarget_wellFormed.definition73AssembledGeneralAssociatedReduction_eventTime
      hd (retainedLowestPositive input hlowest)
      (input.deletion.definition73TransportNormalizedLineLabeling labels)
      targetPresentations tau hepsilon (input.retainedAssociatedVariablesTransport state)
      (input.all_mem_regularContactStateSet_retainedAssociatedVariablesTransport
        sourcePresentations epsilon state hregular targetPresentations)
      (retained_mem_realAssociatedTimeDomain input tau state hD)
      (retainedTimes_injective input state hinjective) atom

end

end Boltzmann.Molecule.Definition75SmallestAtomRemovalInput
