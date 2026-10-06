module

public import Boltzmann.Estimates.Prop1217ActualBackwardNativeFixedPoint
public import Boltzmann.Estimates.ActualTwoComponentNativeSharpBound
public import Boltzmann.Molecule.Definition73RawScheduleIndependence

/-!
# Actual two-fixed native kernels at correlated regular boundaries

The literal component geometry chooses its presentation before dimension,
radius, or tests. One independently constructed ALL-fixed kernel has its
native joint law, s-finiteness, exact unit Dirac value at every genuine
regular state, and coefficient-one bounds for arbitrary measurable tests
with a pointwise bound. All three actual fixed-end orientations are kept.

In particular its pointwise mass theorem is available at boundaries read
from an ancestor, with no restriction of an ambient almost-everywhere law.
This does not identify the remaining fixed subtree's native source law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualOneAtomMixedOFixedSource ActualFullOneAtomSource
open ActualOneAtomMixedOFixedEvaluation
open scoped ENNReal ProbabilityTheory

noncomputable section

section PrivateCarriers

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}

private theorem bottom_mass
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily)
    (allFixed : ∀ edge : M.BottomEnd, edge.1 ∈ M.fixedEndEdges)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    retainedFixedBottomKernel schedule p epsilon (fun edge => state.1 edge.1.1) =
      Measure.dirac state := by
  letI : IsEmpty (ComplementBottomEdge M) := ⟨fun edge => edge.2 (allFixed edge.1)⟩
  let other : ComplementBottomPhase d M := fun edge => isEmptyElim edge
  have volumeOther : (volume : Measure (ComplementBottomPhase d M)) =
      Measure.dirac other := Measure.volume_pi_eq_dirac other
  have split : bottomSplit d M (definition73BottomEndPhaseRestriction state.1) =
      ((fun edge : FixedBottomEdge M => state.1 edge.1.1), other) := by
    refine Prod.ext rfl ?_
    exact Subsingleton.elim _ _
  have assembled : (bottomSplit d M).symm
      ((fun edge : FixedBottomEdge M => state.1 edge.1.1), other) =
        definition73BottomEndPhaseRestriction state.1 := by
    rw [← split, MeasurableEquiv.symm_apply_apply]
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_retainedFixedBottomKernel schedule p epsilon _ hQ, volumeOther,
    lintegral_dirac, assembled,
    schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      hpath p epsilon _ state rfl contact]

private theorem mixed_mass
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (kind : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    mixedFixedKernel schedule hpath p one bottom_shape fixed_shape epsilon
      (definition73RestrictFixedPhase d M state.1) = Measure.dirac state := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let bottomChart := bottomPairChart d hpath (p atom) bottom_shape
  let fixedChart := fixedPairChart d hpath (p atom) fixed_shape
  have atomKind : M.atomKind atom = .O := kind
  have serial : (p atom).outgoingPhasePair state.1 = (p atom).incomingPhasePair state.1 := by
    simpa only [atomKind, definition73SerialOutput] using (contact atom).2.2
  have boundary : bottomChart.symm (fixedChart (definition73RestrictFixedPhase d M state.1)) =
      definition73BottomEndPhaseRestriction state.1 := by
    apply bottomChart.injective
    rw [bottomChart.apply_symm_apply]
    apply Prod.ext
    · change state.1 ((p atom).topEdgeAtSlot 0) = state.1 ((p atom).bottomEdgeAtSlot 0)
      exact congrArg Prod.fst serial
    · rfl
  have atoms : List.ofFn schedule.atomAt = [atom] := by
    calc
      _ = List.ofFn (fun index : Fin 1 => schedule.atomAt (Fin.cast one.symm index)) :=
        List.ofFn_congr one schedule.atomAt
      _ = _ := by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rfl
  have raw := schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
    hpath p epsilon (definition73BottomEndPhaseRestriction state.1) state rfl contact
  rw [schedule.definition73RawBottomBoundaryKernel_apply, atoms, List.map_singleton] at raw
  simp only [definition73ForwardKernelComposition, List.foldl_cons, List.foldl_nil,
    Kernel.comp_id] at raw
  change (p atom).definition73RawAtomStateKernel epsilon
    (definition73BottomSeed (bottomChart.symm
      (fixedChart (definition73RestrictFixedPhase d M state.1)))) = _
  rw [boundary]
  exact raw

end PrivateCarriers

/-- Genuine whole-{2} geometry supplies one ALL-fixed native kernel with
joint source, exact regular-boundary mass, and measurable-test bounds. -/
theorem q1217_actual_two_native_boundary_mass
    (data : MoleculeData) (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData data wf {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData data wf {component}).incidence.PieceIsTwo
      Finset.univ Finset.univ) :
    let target := componentRestrictionData data wf {component}
    ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          (∀ state : Definition73AllEdgeRealAssociatedVariables d target.incidence,
            (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) →
              source (definition73RestrictFixedPhase d target.incidence state.1) =
                Measure.dirac state) ∧
          ∀ (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
            Measurable Q → ∀ B : ℝ, (∀ state, |Q state| ≤ B) →
              ∀ fixed, Integrable Q (source fixed) ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂source fixed| ≤ B := by
  let target := componentRestrictionData data wf {component}
  let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    wf {component}).linePathWellFormed
  obtain ⟨originalAtom, atoms, atOriginal⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = originalAtom := by
    have member : other ∈ (Finset.univ : Finset target.incidence.Atom) := Finset.mem_univ other
    rw [atoms] at member
    exact Finset.mem_singleton.mp member
  have one : target.incidence.atomCount = 1 := by
    have cardinal : Fintype.card target.incidence.Atom = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨originalAtom, onlyAtom⟩
    simpa only [Identity.card] using cardinal
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have atAtom : target.incidence.PieceIsTwoAt Finset.univ Finset.univ atom := by
    rw [onlyAtom atom]
    exact atOriginal
  rcases ActualElementaryFixedSideExhaustion.canonical_singleton_fixed_sides_exhaustive
      data wf component schedule one atAtom with top | bottom | mixed
  · obtain ⟨p, fixed_shape, facts⟩ :=
      ActualSameSideComponentJointNorm.exists_top_family_joint_law_and_sharp_norm
        data wf component schedule one top
    refine ⟨p, ?_⟩
    intro d hd epsilon he
    let chart := OriginalTwoTopFixedPairVolume.fixedTopChart target atom atom p fixed_shape d
    let source := (retainedFixedTopKernel (d := d) schedule hpath p epsilon).comap
      chart chart.measurable
    refine ⟨source, ?_, (facts d epsilon).2.1 hd he, ?_, ?_⟩
    · letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule hpath p epsilon
      dsimp only [source]
      infer_instance
    · intro state contact
      change retainedFixedTopKernel schedule hpath p epsilon
        (chart (definition73RestrictFixedPhase d target.incidence state.1)) = _
      rw [ActualTwoFixedTopSource.retainedFixedTopKernel_eq_backwardRegularStateKernel
        schedule hpath p (fun edge => (top edge.1).mpr edge.2)]
      exact q1217_actual_backward_state_fixed_point schedule hpath p he state contact
    · intro Q hQ B bound fixed
      exact ActualTwoFixedTopEvaluation.integrable_and_abs_integral_le
        schedule hpath p one top epsilon (chart fixed) Q hQ B bound
  · obtain ⟨p, fixed_shape, facts⟩ :=
      ActualSameSideComponentJointNorm.exists_bottom_family_joint_law_and_sharp_norm
        data wf component schedule one bottom
    refine ⟨p, ?_⟩
    intro d _hd epsilon _he
    let chart := OutgoingOriginalFixedBottomVolume.fixedBottomChart target atom atom p fixed_shape d
    let source := (retainedFixedBottomKernel (d := d) schedule p epsilon).comap
      chart chart.measurable
    refine ⟨source, ?_, (facts d epsilon).2.1, ?_, ?_⟩
    · letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule p epsilon
      dsimp only [source]
      infer_instance
    · intro state contact
      exact bottom_mass schedule hpath p (fun edge => (bottom edge.1).mpr edge.2)
        epsilon state contact
    · intro Q hQ B bound fixed
      exact ActualTwoFixedBottomEvaluation.integrable_and_abs_integral_le
        schedule p one bottom epsilon (chart fixed) hpath Q hQ B bound
  · obtain ⟨upper, lower, _kind, upperAtom, lowerAtom, upperSide, lowerSide,
      upperFixed, lowerFixed⟩ := mixed
    obtain ⟨p, bottom_shape, fixed_shape, kind, _upperRead, _lowerRead, facts⟩ :=
      ActualMixedComponentSharpNorm.exists_family_joint_law_and_sharp_norm
        data wf component schedule one atAtom upper lower upperAtom lowerAtom
        upperSide lowerSide upperFixed lowerFixed
    refine ⟨p, ?_⟩
    intro d _hd epsilon _he
    refine ⟨mixedFixedKernel (d := d) schedule hpath p one bottom_shape fixed_shape epsilon,
      ?_, ?_, ?_, ?_⟩
    · letI := (p atom).isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
      unfold mixedFixedKernel
      infer_instance
    · convert (facts d epsilon).1 using 1; congr!
    · intro state contact
      exact mixed_mass schedule hpath p one bottom_shape fixed_shape kind epsilon state contact
    · intro Q hQ B bound fixed
      exact ActualOneAtomMixedOFixedEvaluation.integrable_and_abs_integral_le
        schedule hpath p one bottom_shape fixed_shape kind epsilon fixed Q hQ B bound

end

end Boltzmann.HardSphere
