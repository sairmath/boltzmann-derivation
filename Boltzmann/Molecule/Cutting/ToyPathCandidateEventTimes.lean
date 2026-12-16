module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventLayers
public import Boltzmann.Molecule.Cutting.ToyPathCandidateParentStage
public import Boltzmann.Molecule.Cutting.ToyPolygonParticleEventOrder
public import Boltzmann.Molecule.Cutting.ToyPolygonEarlyTime
public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# Actual native event times preserve original layers and parent order

Any original atom-time map with the proved native pair-time evaluation has
strictly interior window values, the original shifted layer window, and
strict time order along every original parent edge. The assumptions concern
only its displayed actual evaluations. A common geometric perturbation
bound discharges the ordering and layer conclusions uniformly before the
time map is supplied; no upper-atom incidence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

/-- The actual original pair-time formulas imply the original layer-window
and parent-order requirements, with one perturbation bound independent of
the supplied atom-time map. These are proved clock facts, not a reduction
certificate or a new assumption of upper-atom existence. -/
theorem candidate_native_event_times_ordered
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
    let M := candidate parameters hL m hcap₁ hcap₂
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ eventTime : M.data.incidence.Atom → ℝ≥0,
        (∀ atom, (eventTime atom : ℝ) =
          match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
          | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2)
          | Sum.inr _ => tStar) →
        (∀ atom, 0 < eventTime atom ∧ (eventTime atom : ℝ) < 2 * tau) ∧
        (∀ atom, eventTime atom ∈ associatedLayerTimeWindow M.data tauNN
          (M.data.layers.atomLayer atom)) ∧
        (∀ {parent child}, M.data.incidence.Parent parent child →
          eventTime child < eventTime parent) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
  let M := candidate parameters hL m hcap₁ hcap₂
  let nativeTime := fun (u : ℝ) (index : Fin 4 × Fin (2 * m + 1)) =>
    toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
      (toyPolygonPairFirst m index.1 index.2) (toyPolygonPairSecond m index.1 index.2)
  obtain ⟨orderBound, horderBound, horder⟩ := toy_polygon_native_event_group_order m hm tau htau
  obtain ⟨htStar, htStarLayer, earlyBound, hearlyBound, hearly⟩ :=
    toy_polygon_fixed_early_time m hm tau htau
  change 0 < tStar at htStar
  change tStar < tau at htStarLayer
  refine ⟨min orderBound earlyBound, lt_min horderBound hearlyBound, ?_⟩
  intro u hu eventTime htime
  have huOrder : u ∈ Set.Icc 0 orderBound := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
  have huEarly : u ∈ Set.Icc 0 earlyBound := ⟨hu.1.le, hu.2.trans (min_le_right _ _)⟩
  obtain ⟨hlocation, hchronological⟩ := horder u huOrder
  have hnative (index : {index : Fin 4 × Fin (2 * m + 1) //
      index.2.val % 2 = index.1.val % 2}) :
      nativeTime u index.1 ∈ Set.Ioo 0 (2 * tau) ∧
        (nativeTime u index.1 < tau ↔ index.1.1.val < 2) ∧
        (tau < nativeTime u index.1 ↔ 2 ≤ index.1.1.val) :=
    hlocation index.1.1 index.1.2 index.2
  have hpositive : ∀ atom, 0 < eventTime atom ∧ (eventTime atom : ℝ) < 2 * tau := by
    intro atom
    have h := htime atom
    cases heq : candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
    | inl index =>
      rw [heq] at h
      change (0 : ℝ) < (eventTime atom : ℝ) ∧ (eventTime atom : ℝ) < 2 * tau
      rw [h]
      exact (hnative index).1
    | inr current =>
      rw [heq] at h
      change (0 : ℝ) < (eventTime atom : ℝ) ∧ (eventTime atom : ℝ) < 2 * tau
      rw [h]
      exact ⟨htStar, htStarLayer.trans (by linarith)⟩
  refine ⟨hpositive, ?_, ?_⟩
  · intro atom
    have h := htime atom
    have hlayer := candidateAtomEquivEventIndex_layer parameters hL m hcap₁ hcap₂ atom
    change (((((M.data.layers.atomLayer atom).val - 1 : ℕ) : ℝ≥0) * tauNN) ≤
      eventTime atom ∧ eventTime atom ≤
        (((((M.data.layers.atomLayer atom).val - 1 : ℕ) + 1 : ℕ) : ℝ≥0) * tauNN))
    cases heq : candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
    | inl index =>
      rw [heq] at h hlayer
      change (M.data.layers.atomLayer atom).val = index.1.1.val / 2 + 1 at hlayer
      by_cases hg : index.1.1.val < 2
      · have hvalue : (M.data.layers.atomLayer atom).val = 1 := by omega
        rw [hvalue]
        norm_num only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
        refine ⟨zero_le, ?_⟩
        change (eventTime atom : ℝ) ≤ tau
        rw [h]
        exact ((hnative index).2.1.mpr hg).le
      · have hbound := index.1.1.isLt
        have hvalue : (M.data.layers.atomLayer atom).val = 2 := by omega
        rw [hvalue]
        norm_num only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_one, one_mul, Nat.cast_ofNat]
        change tau ≤ (eventTime atom : ℝ) ∧ (eventTime atom : ℝ) ≤ 2 * tau
        rw [h]
        exact ⟨((hnative index).2.2.mpr (by omega)).le, (hnative index).1.2.le⟩
    | inr current =>
      rw [heq] at h hlayer
      change (M.data.layers.atomLayer atom).val = 1 at hlayer
      rw [hlayer]
      norm_num only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
      refine ⟨zero_le, ?_⟩
      change (eventTime atom : ℝ) ≤ tau
      rw [h]
      exact htStarLayer.le
  · intro parent child hparent
    have hstage := candidate_parent_event_stage_lt parameters hL m hcap₁ hcap₂ hparent
    have hp := htime parent
    have hc := htime child
    change (eventTime child : ℝ) < (eventTime parent : ℝ)
    cases hpIndex : candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ parent with
    | inl parentIndex =>
      rw [hpIndex] at hp hstage
      cases hcIndex : candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ child with
      | inl childIndex =>
        rw [hcIndex] at hc hstage
        rw [hc, hp]
        apply hchronological childIndex.1.1 parentIndex.1.1 childIndex.1.2 parentIndex.1.2
          childIndex.2 parentIndex.2
        change childIndex.1.1.val < parentIndex.1.1.val
        change childIndex.1.1.val + 1 < parentIndex.1.1.val + 1 at hstage
        exact Nat.lt_of_add_lt_add_right hstage
      | inr current =>
        rw [hcIndex] at hc
        rw [hc, hp]
        exact hearly u huEarly (toyPolygonPairFirst m parentIndex.1.1 parentIndex.1.2)
          (toyPolygonPairSecond m parentIndex.1.1 parentIndex.1.2)
          (toyPolygonPair_ne m parentIndex.1.1 parentIndex.1.2 parentIndex.2)
          (Set.Ioo_subset_Icc_self (hnative parentIndex).1)
    | inr current =>
      rw [hpIndex] at hstage
      cases hcIndex : candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ child with
      | inl childIndex => rw [hcIndex] at hstage; exact (Nat.not_lt_zero _ hstage).elim
      | inr other => rw [hcIndex] at hstage; exact (lt_irrefl (0 : ℕ) hstage).elim

end Boltzmann.Molecule.ToyPathSequence
