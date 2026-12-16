module

public import Boltzmann.Molecule.ActualMixedOSimplePairChart
public import Boltzmann.Molecule.Definition91ActualTwoFixedBottomSource

/-!
# The independently assembled target of the actual mixed O fiber


Remark 7.7 and the simple-pair convention in Definitions 8.2/8.11. Exchange
the original TOP0/BOTTOM0 decorations in the one-atom TOP0/BOTTOM1 mixed
shape. The target has precisely its two bottom ends fixed. Its source below
is the EXISTING retained-fixed-bottom kernel, using the same original ports,
atom schedule and signed clock, and the explicitly transported fixed tuple.

The target bottom seed equals the original mixed seed pointwise. Therefore
the independently assembled target kernel equals the original mixed fiber.
For O, the original star/time chart and target gluing consequently push the
original fiber to this target source. No target-law, support, positivity,
conditional uniqueness, general cut identity or physical Delta is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedOTargetKernel

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualOneAtomMixedOFixedSource
open ActualOneAtomMixedOFixedEvaluation RetainedFixedBottomDisintegration
open IsolatedOSimplePairOrientation IsolatedOSimplePairPhaseCharts
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}

private def exchangedPresentation (first second : M.Edge) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    (exchange M first second).Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomFirst
  bottomSecond := presentation.bottomSecond
  topFirst := presentation.topFirst
  topSecond := presentation.topSecond
  bottomFirst_mem := presentation.bottomFirst_mem
  bottomSecond_mem := presentation.bottomSecond_mem
  topFirst_mem := presentation.topFirst_mem
  topSecond_mem := presentation.topSecond_mem
  bottomFirst_ne_second := presentation.bottomFirst_ne_second
  topFirst_ne_second := presentation.topFirst_ne_second
  first_serial := presentation.first_serial
  second_serial := presentation.second_serial
  bottom_exhaustive := presentation.bottom_exhaustive
  top_exhaustive := presentation.top_exhaustive

private def exchangedSchedule {atom : M.Atom} {first second : M.Edge}
    (pair : M.SimplePairAt atom first second)
    (schedule : M.Definition73AtomLinearization) :
    (exchange M first second).Definition73AtomLinearization where
  atomAt := schedule.atomAt
  index_lt_of_precedes := by
    intro child parent precedes
    apply schedule.index_lt_of_precedes
    have parents : (exchange M first second).Parent = M.Parent := by
      funext upper lower
      exact propext (exchange_parent_iff pair upper lower)
    change Relation.TransGen (exchange M first second).Parent parent child at precedes
    change Relation.TransGen M.Parent parent child
    rwa [parents] at precedes

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (one : M.atomCount = 1)
  (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
  (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)

local notation "atom" => schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
local notation "p" => presentations (atom)
local notation "topZero" =>
  RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot (p) 0
local notation "bottomZero" =>
  RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot (p) 0
local notation "bottomOne" =>
  RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot (p) 1
local notation "Target" => exchange M (topZero) (bottomZero)
local notation "Fixed" => Definition73FixedPhaseConfiguration d M
local notation "Raw" => Definition73AllEdgeRealAssociatedVariables d M
local notation "fixedChart" => fixedPhaseChart d M (topZero) (bottomZero)
local notation "originalSeed" => (fun fixed : Fixed => definition73BottomSeed
  (MeasurableEquiv.symm (bottomPairChart d hpath (p) bottom_shape)
    (fixedPairChart d hpath (p) fixed_shape fixed)))

include hpath bottom_shape fixed_shape in
private theorem mixed_simplePair : M.SimplePairAt (atom) (topZero) (bottomZero) := by
  have bottomMember : M.IsBottomEnd (bottomZero) :=
    (bottom_shape _).mpr (Or.inl rfl)
  have topNotBottom : (topZero) ≠ (bottomZero) := by
    intro same
    apply (p).not_isBottomEnd_topEdgeAtSlot hpath 0
    rwa [same]
  have bottomDistinct : (bottomZero) ≠ (bottomOne) := by
    intro same
    have slots := (p).bottomEdgeAtSlot_injective hpath same
    exact (by decide : (0 : Fin 2) ≠ 1) slots
  have notFixed : (bottomZero) ∉ M.fixedEndEdges := by
    intro member
    rcases (fixed_shape _).mp member with same | same
    · exact topNotBottom same.symm
    · exact bottomDistinct same
  have notEmpty : M.edgeForm (bottomZero) ≠ .emptyEnd := by
    intro empty
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd empty (atom) .bottom
      ((p).bottomEdgeAtSlot_incidence 0)
  have endMember := ((M.isBottomEnd_iff _).mp bottomMember).1
  have free : M.edgeForm (bottomZero) = .nonemptyEnd .free := by
    rcases (M.mem_endEdges _).mp endMember with free | fixed | empty
    · exact free
    · exact (notFixed ((M.mem_fixedEndEdges _).mpr fixed)).elim
    · exact (notEmpty empty).elim
  refine ⟨(M.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inl rfl)), free, ?_⟩
  exact Or.inr ⟨(p).bottomEdgeAtSlot_incidence 0,
    (p).topEdgeAtSlot_incidence 0, (p).first_serial.2.2⟩

local notation "actualPair" =>
  mixed_simplePair schedule hpath presentations one bottom_shape fixed_shape
local notation "targetSchedule" => exchangedSchedule (actualPair) schedule
local notation "targetPresentations" =>
  (fun vertex : M.Atom => exchangedPresentation (topZero) (bottomZero) (presentations vertex))

include hpath fixed_shape in
private theorem swap_bottomOne :
    Equiv.swap (topZero) (bottomZero) (bottomOne) = (bottomOne) := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact (top_zero_ne_bottom_one hpath (p) fixed_shape).symm
  · intro same
    have slots := (p).bottomEdgeAtSlot_injective hpath same
    exact (by decide : (1 : Fin 2) ≠ 0) slots

include hpath bottom_shape fixed_shape in
/-- The exchanged fixed carrier is exactly the independently retained bottom
carrier, not a shape hypothesis imposed on a replacement source. -/
theorem target_fixed_iff_bottom (edge : M.Edge) :
    edge ∈ (Target).fixedEndEdges ↔ (Target).IsBottomEnd edge := by
  calc
    _ ↔ Equiv.swap (topZero) (bottomZero) edge ∈ M.fixedEndEdges := by
      exact ((Target).mem_fixedEndEdges edge).trans
        (M.mem_fixedEndEdges (Equiv.swap (topZero) (bottomZero) edge)).symm
    _ ↔ Equiv.swap (topZero) (bottomZero) edge = (topZero) ∨
        Equiv.swap (topZero) (bottomZero) edge = (bottomOne) := fixed_shape _
    _ ↔ edge = (bottomZero) ∨ edge = (bottomOne) := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_left,
        swap_bottomOne schedule hpath presentations one fixed_shape]
    _ ↔ M.IsBottomEnd edge := (bottom_shape edge).symm
    _ ↔ (Target).IsBottomEnd edge :=
      ((exchange_end_geometry (actualPair) edge).2.2 .bottom).symm

local notation "targetShape" =>
  target_fixed_iff_bottom schedule hpath presentations one bottom_shape fixed_shape
local notation "targetFixed" => (fun fixed : Fixed =>
  fun edge : FixedBottomEdge (Target) => (fixedChart) fixed
    (Subtype.mk (Subtype.val (Subtype.val edge)) (Subtype.property edge)))

/-- The independently defined native retained-bottom source at the transported
ORIGINAL mixed fixed tuple. All atom clocks and raw edge labels are unchanged. -/
def targetKernel (epsilon : ℝ) : Kernel Fixed Raw :=
  (retainedFixedBottomKernel (targetSchedule) (targetPresentations) epsilon).comap
    (targetFixed) (by
      apply Measurable.of_eval
      intro edge
      exact (measurable_pi_apply ⟨edge.1.1, edge.2⟩).comp (fixedChart).measurable)

private theorem target_bottomSeed_eq (fixed : Fixed) :
    definition73BottomSeed (fun edge : (Target).BottomEnd =>
      (targetFixed) fixed ⟨edge, (targetShape edge.1).mpr edge.2⟩) =
        (originalSeed) fixed := by
  let oldBottom := (bottomPairChart d hpath (p) bottom_shape).symm
    (fixedPairChart d hpath (p) fixed_shape fixed)
  have readers := (bottomPairChart d hpath (p) bottom_shape).apply_symm_apply
    (fixedPairChart d hpath (p) fixed_shape fixed)
  rw [bottomPairChart_apply, fixedPairChart_apply] at readers
  have first : oldBottom ⟨(bottomZero), (bottom_shape _).mpr (Or.inl rfl)⟩ =
      fixed ⟨(topZero), (fixed_shape _).mpr (Or.inl rfl)⟩ := congrArg Prod.fst readers
  have second : oldBottom ⟨(bottomOne), (bottom_shape _).mpr (Or.inr rfl)⟩ =
      fixed ⟨(bottomOne), (fixed_shape _).mpr (Or.inr rfl)⟩ := congrArg Prod.snd readers
  have chartRead (old : Definition73FixedEdge M)
      (new : Definition73FixedEdge (Target))
      (same : new.1 = Equiv.swap (topZero) (bottomZero) old.1) :
      (fixedChart) fixed new = fixed old := by
    have sameEdge : new = fixedEdgeEquiv M (topZero) (bottomZero) old :=
      Subtype.ext same
    rw [sameEdge]
    exact fixedPhaseChart_apply d M (topZero) (bottomZero) fixed old
  apply Prod.ext
  · funext edge
    by_cases member : M.IsBottomEnd edge
    · have targetMember : (Target).IsBottomEnd edge :=
        ((exchange_end_geometry (actualPair) edge).2.2 .bottom).mpr member
      simp only [definition73BottomSeed, dite_eq_left member, dite_eq_left targetMember]
      rcases (bottom_shape edge).mp member with atFirst | atSecond
      · subst edge
        exact (chartRead ⟨(topZero), (fixed_shape _).mpr (Or.inl rfl)⟩ _
          (Equiv.swap_apply_left _ _).symm).trans first.symm
      · subst edge
        exact (chartRead ⟨(bottomOne), (fixed_shape _).mpr (Or.inr rfl)⟩ _
          (swap_bottomOne schedule hpath presentations one fixed_shape).symm).trans second.symm
    · have targetNot : ¬ (Target).IsBottomEnd edge := fun h =>
        member (((exchange_end_geometry (actualPair) edge).2.2 .bottom).mp h)
      simp only [definition73BottomSeed, dite_eq_right member, dite_eq_right targetNot]
  · rfl

/-- Equality with a separately assembled retained-bottom kernel, at EVERY
original fixed tuple and every real epsilon; no conditional law is assumed. -/
theorem targetKernel_eq_mixedFixedKernel (epsilon : ℝ) (fixed : Fixed) :
    targetKernel schedule hpath presentations one bottom_shape fixed_shape epsilon fixed =
      mixedFixedKernel schedule hpath presentations one bottom_shape fixed_shape epsilon fixed := by
  change retainedFixedBottomKernel (targetSchedule) (targetPresentations) epsilon
    ((targetFixed) fixed) = _
  trans (definition73PhaseTimeRegularContactKernel d (M.atomKind (atom))
    (epsilon, (p).incomingPhasePair
      (definition73BottomSeed (M := Target) (fun edge : (Target).BottomEnd =>
        (targetFixed) fixed ⟨edge, (targetShape edge.1).mpr edge.2⟩)).1)).map
      (fun output => (p).updateAllEdgePhaseTimeState
        (definition73BottomSeed (M := Target) (fun edge : (Target).BottomEnd =>
          (targetFixed) fixed ⟨edge, (targetShape edge.1).mpr edge.2⟩)) output)
  · exact ActualTwoFixedBottomSource.retainedFixedBottomKernel_eq_local_map
      (targetSchedule) (targetPresentations) one (targetShape) epsilon ((targetFixed) fixed)
  change (definition73PhaseTimeRegularContactKernel d (M.atomKind (atom))
    (epsilon, (p).incomingPhasePair
      (definition73BottomSeed (M := Target) (fun edge : (Target).BottomEnd =>
        (targetFixed) fixed ⟨edge, (targetShape edge.1).mpr edge.2⟩)).1)).map
      (fun output => (p).updateAllEdgePhaseTimeState
        (definition73BottomSeed (M := Target) (fun edge : (Target).BottomEnd =>
          (targetFixed) fixed ⟨edge, (targetShape edge.1).mpr edge.2⟩)) output) = _
  rw [target_bottomSeed_eq schedule hpath presentations one bottom_shape fixed_shape fixed]
  rw [mixedFixedKernel, Kernel.comap_apply,
    (p).definition73RawAtomStateKernel_apply,
    (p).definition73RawAtomPhaseTimeKernel_apply]

/-- For the actual O source, exchange the star coordinates and retain the
signed clock, then glue the transported fixed tuple: the image is the
INDEPENDENT target retained-bottom source, with the SAME raw-state test space. -/
theorem map_mixed_starClockChart_eq_targetKernel
    (hO : M.atomKind (atom) = .O) (epsilon : ℝ) (fixed : Fixed) :
    let restrict : Raw → Definition73RealAssociatedVariables d M :=
      fun state => (definition73RestrictStarPhase d M state.1, state.2)
    let chart : Definition73RealAssociatedVariables d M ≃ᵐ
        Definition73RealAssociatedVariables d (Target) :=
      (starPhaseChart d M (topZero) (bottomZero)).prodCongr
        (MeasurableEquiv.refl (Definition73RealAtomTimes M))
    let glue : Definition73RealAssociatedVariables d (Target) → Raw :=
      fun input => (definition73GlueFixedPhase d (Target) ((fixedChart) fixed) input.1, input.2)
    (((mixedFixedKernel schedule hpath presentations one bottom_shape fixed_shape epsilon fixed).map
      restrict).map chart).map glue =
        targetKernel schedule hpath presentations one bottom_shape fixed_shape epsilon fixed := by
  rw [targetKernel_eq_mixedFixedKernel]
  exact ActualMixedOSimplePairChart.map_mixedFixedKernel_starClockChart_glue
    schedule hpath presentations one bottom_shape fixed_shape hO epsilon fixed

end

end Boltzmann.Molecule.ActualMixedOTargetKernel
