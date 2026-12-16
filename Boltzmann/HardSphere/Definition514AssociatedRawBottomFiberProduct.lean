module

public import Boltzmann.HardSphere.Definition514AssociatedRegularDomainFactorization
public import Boltzmann.HardSphere.Definition514AssociatedBottomCoordinates
public import Boltzmann.Molecule.Definition73RawScheduleIndependence
public import Boltzmann.Molecule.Definition73RegularJointSigmaFinite
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Actual regular bottom fibers over the original Definition 5.14 parts

Locked source: arXiv:2408.07818v3, Definition 5.14 and the complete-component
decomposition used in Proposition 5.16; Definition 7.3 and the bottom-conditioned
construction in Proposition 7.5, printed pages 49--53 and 64--67.

At every literal original bottom configuration, the actual regular raw
bottom kernel becomes the finite product of the independently scheduled
actual component kernels under the exact associated-state coordinates.
The proof uses their proved zero/Dirac fiber laws, not contact support alone:
if every component admits a regular extension, the exact inverse state
chart assembles one original extension and all fibers have the corresponding
Dirac mass. Otherwise one actual component fiber and the original fiber
are both zero. Finiteness of each fiber is derived from those same laws.

All original C/O atoms and every bottom end, including empty ends, are
retained. Source and component schedules and genuine presentations are
independent. The diameter is any real number, and no regular-extension
existence, dynamics, oracle or compatibility premise is imposed. This is
an equality of actual singular fixed-bottom measures, not a replacement
by Lebesgue measure, a general fixed-end integral, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

private theorem pi_dirac_eq {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, MeasurableSpace (A i)] (point : ∀ i, A i) :
    Measure.pi (fun i => Measure.dirac (point i)) = Measure.dirac point := by
  apply Measure.pi_eq
  intro sets measurableSets
  by_cases allMem : ∀ i, point i ∈ sets i
  · have member : point ∈ Set.pi Set.univ sets :=
      fun i _ => allMem i
    rw [Measure.dirac_apply_of_mem member]
    symm
    exact Finset.prod_eq_one fun i _ => Measure.dirac_apply_of_mem (allMem i)
  · have notMember : point ∉ Set.pi Set.univ sets := by
      intro member
      exact allMem (fun i => member i (Set.mem_univ i))
    obtain ⟨i, notMem⟩ := not_forall.mp allMem
    rw [Measure.dirac_apply' point (MeasurableSet.univ_pi measurableSets),
      Set.indicator_of_notMem notMember]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Measure.dirac_apply' (point i) (measurableSets i),
      Set.indicator_of_notMem notMem]

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ}
    (sourceSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (componentSchedules : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomLinearization)
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)

-- Use the derived enumeration of the existing finite part carrier only.
attribute [local instance 2000] Fintype.ofFinite

/-- The exact state chart sends the ACTUAL original regular bottom fiber
to the product of the ACTUAL fibers on all Definition-5.14 component parts.
No existence or normalization is assumed, including for empty parts. -/
theorem definition514RawBottomBoundaryKernel_map_eq_components
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M.1.data.incidence) :
    (sourceSchedule.definition73RawBottomBoundaryKernel
      sourcePresentations epsilon bottom).map
        (definition514AssociatedStateMeasurableEquiv M Hprev d) =
      Measure.pi (fun part : Option (Definition514SingleRoot M Hprev) =>
        (componentSchedules part).definition73RawBottomBoundaryKernel
          (componentPresentations part) epsilon
          (definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part)) := by
  let stateChart := definition514AssociatedStateMeasurableEquiv M Hprev d
  let bottomChart := definition514AssociatedBottomMeasurableEquiv M Hprev d
  let localFiber (part : Option (Definition514SingleRoot M Hprev)) :=
    (componentSchedules part).definition73RawBottomBoundaryKernel
      (componentPresentations part) epsilon (bottomChart bottom part)
  letI : ∀ part, IsFiniteMeasure (localFiber part) := fun part =>
    (componentSchedules part).isFiniteMeasure_definition73RawBottomBoundaryKernel
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon (bottomChart bottom part)
  change (sourceSchedule.definition73RawBottomBoundaryKernel
    sourcePresentations epsilon bottom).map stateChart = Measure.pi localFiber
  by_cases allExist : ∀ part : Option (Definition514SingleRoot M Hprev),
      ∃ state : Definition73AllEdgeRealAssociatedVariables d
          (definition514ComponentPart M Hprev part).data.incidence,
        definition73BottomEndPhaseRestriction state.1 = bottomChart bottom part ∧
          ∀ atom, state ∈
            (componentPresentations part atom).definition73RegularContactStateSet epsilon
  · choose states sameBottom regular using allExist
    let assembled := stateChart.symm states
    have assembledBottom : definition73BottomEndPhaseRestriction assembled.1 = bottom :=
      (definition514AssociatedStateMeasurableEquiv_symm_bottom_iff
        M Hprev d states bottom).mpr sameBottom
    have reader (part : Option (Definition514SingleRoot M Hprev)) :
        (definition514ActualComponentRestriction M Hprev part
          ).pullbackAllEdgeRealAssociatedState assembled = states part :=
      (definition514AssociatedStateMeasurableEquiv_apply
        M Hprev d assembled part).symm.trans
          (congrFun (stateChart.apply_symm_apply states) part)
    have assembledRegular : ∀ atom : M.1.data.incidence.Atom,
        assembled ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon := by
      apply (definition514AllRegularContact_iff_componentContacts M Hprev
        sourcePresentations componentPresentations assembled epsilon).mpr
      intro part atom
      rw [reader part]
      exact regular part atom
    have sourceFiber := sourceSchedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      M.1.wellFormed.linePathWellFormed sourcePresentations epsilon bottom
      assembled assembledBottom assembledRegular
    have componentFibers (part : Option (Definition514SingleRoot M Hprev)) :
        localFiber part = Measure.dirac (states part) :=
      (componentSchedules part).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
        (componentPresentations part) epsilon (bottomChart bottom part)
        (states part) (sameBottom part) (regular part)
    rw [sourceFiber, Measure.map_dirac' stateChart.measurable]
    change Measure.dirac (stateChart (stateChart.symm states)) = Measure.pi localFiber
    rw [stateChart.apply_symm_apply states]
    exact ((congrArg Measure.pi (funext componentFibers)).trans (pi_dirac_eq states)).symm
  · obtain ⟨part, absent⟩ := not_forall.mp allExist
    have sourceAbsent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence,
        definition73BottomEndPhaseRestriction state.1 = bottom ∧
          ∀ atom, state ∈
            (sourcePresentations atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, sameBottom, regular⟩
      apply absent
      refine ⟨stateChart state part, ?_, ?_⟩
      · exact (definition514AssociatedStateMeasurableEquiv_bottom M Hprev d state part).trans
          (congrArg (fun boundary => bottomChart boundary part) sameBottom)
      · intro atom
        rw [definition514AssociatedStateMeasurableEquiv_apply]
        exact (definition514AllRegularContact_iff_componentContacts M Hprev
          sourcePresentations componentPresentations state epsilon).mp regular part atom
    have sourceZero := sourceSchedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      M.1.wellFormed.linePathWellFormed sourcePresentations epsilon bottom sourceAbsent
    have componentZero : localFiber part = 0 :=
      (componentSchedules part).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
        (componentPresentations part) epsilon (bottomChart bottom part) absent
    rw [sourceZero, Measure.map_zero]
    symm
    apply Measure.measure_univ_eq_zero.mp
    rw [Measure.pi_univ]
    apply Finset.prod_eq_zero (Finset.mem_univ part)
    rw [componentZero]
    rfl

end

end Boltzmann.HardSphere
