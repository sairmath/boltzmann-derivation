module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventLayers
public import Boltzmann.Molecule.Cutting.ToyPathCandidateParentStage
public import Boltzmann.Molecule.Cutting.ToyPolygonParticleEventOrder
public import Boltzmann.Molecule.Cutting.ToyPolygonEarlyTime
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# A parameter-independent strict native event domain

One perturbation bound depends only on the original polygon size and time
width. It is chosen before every candidate source parameter record and
before the actual atom-time tuple. The original static parent-stage theorem
and the actual geometric group order prove the original parent inequalities;
the literal layer identity proves the strict original Definition 7.3 windows.
No parameter-dependent existential bound is moved across a quantifier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open scoped NNReal

/-- A single geometric perturbation bound works for every original native
candidate parameter record and every atom-time tuple with the actual native
clock. The original strict time domain, whole-window interior and explicit
parent order are all conclusions, with eta preceding the source parameters. -/
theorem candidate_native_event_times_uniform_domain
    (m : ℕ) (hm : 2 ≤ m) (tau : PositiveLayerWidth) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / (tau.1 : ℝ)) * Real.sin (angle label)
    let tStar := ((tau.1 : ℝ) * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
        (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
        (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2),
      let M := candidate parameters hL m hcap₁ hcap₂
      ∀ eventTime : M.data.incidence.Atom → ℝ≥0,
        (∀ atom, (eventTime atom : ℝ) =
          match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
          | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2)
          | Sum.inr _ => tStar) →
        eventTime ∈ definition73AssociatedTimeDomain M.data.layers tau ∧
        (∀ atom, 0 < eventTime atom ∧ (eventTime atom : ℝ) < 2 * (tau.1 : ℝ)) ∧
        (∀ {parent child}, M.data.incidence.Parent parent child →
          eventTime child < eventTime parent) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / (tau.1 : ℝ)) * Real.sin (angle label)
  let tStar := ((tau.1 : ℝ) * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let nativeTime := fun (u : ℝ) (index : Fin 4 × Fin (2 * m + 1)) =>
    toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
      (toyPolygonPairFirst m index.1 index.2) (toyPolygonPairSecond m index.1 index.2)
  have htau : 0 < (tau.1 : ℝ) := tau.2
  obtain ⟨orderBound, horderBound, horder⟩ :=
    toy_polygon_native_event_group_order m hm (tau.1 : ℝ) htau
  obtain ⟨hstarPos, hstarLt, earlyBound, hearlyBound, hearly⟩ :=
    toy_polygon_fixed_early_time m hm (tau.1 : ℝ) htau
  change 0 < tStar at hstarPos
  change tStar < (tau.1 : ℝ) at hstarLt
  refine ⟨min orderBound earlyBound, lt_min horderBound hearlyBound, ?_⟩
  intro u hu parameters hL hcap₁ hcap₂ M eventTime htime
  have huOrder : u ∈ Set.Icc 0 orderBound := ⟨hu.1.le, hu.2.trans (min_le_left _ _)⟩
  have huEarly : u ∈ Set.Icc 0 earlyBound := ⟨hu.1.le, hu.2.trans (min_le_right _ _)⟩
  obtain ⟨hlocation, hchronological⟩ := horder u huOrder
  have hnative (index : {index : Fin 4 × Fin (2 * m + 1) //
      index.2.val % 2 = index.1.val % 2}) :
      nativeTime u index.1 ∈ Set.Ioo 0 (2 * (tau.1 : ℝ)) ∧
        (nativeTime u index.1 < (tau.1 : ℝ) ↔ index.1.1.val < 2) ∧
        ((tau.1 : ℝ) < nativeTime u index.1 ↔ 2 ≤ index.1.1.val) :=
    hlocation index.1.1 index.1.2 index.2
  have hpositive : ∀ atom, 0 < eventTime atom ∧ (eventTime atom : ℝ) < 2 * (tau.1 : ℝ) := by
    intro atom
    have h := htime atom
    cases heq : candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
    | inl index =>
      rw [heq] at h
      change (0 : ℝ) < (eventTime atom : ℝ) ∧ (eventTime atom : ℝ) < 2 * (tau.1 : ℝ)
      rw [h]
      exact (hnative index).1
    | inr current =>
      rw [heq] at h
      change (0 : ℝ) < (eventTime atom : ℝ) ∧ (eventTime atom : ℝ) < 2 * (tau.1 : ℝ)
      rw [h]
      exact ⟨hstarPos, hstarLt.trans (by linarith)⟩
  have hlayers : ∀ atom,
      (((M.data.layers.atomLayer atom).val : ℝ) - 1) * (tau.1 : ℝ) <
          (eventTime atom : ℝ) ∧
        (eventTime atom : ℝ) < ((M.data.layers.atomLayer atom).val : ℝ) * (tau.1 : ℝ) := by
    intro atom
    have h := htime atom
    have hlayer := candidateAtomEquivEventIndex_layer parameters hL m hcap₁ hcap₂ atom
    cases heq : candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
    | inl index =>
      rw [heq] at h hlayer
      change (M.data.layers.atomLayer atom).val = index.1.1.val / 2 + 1 at hlayer
      by_cases hg : index.1.1.val < 2
      · have hvalue : (M.data.layers.atomLayer atom).val = 1 := by omega
        rw [hvalue]
        norm_num only [Nat.cast_one, sub_self, zero_mul, one_mul]
        rw [h]
        exact ⟨(hnative index).1.1, (hnative index).2.1.mpr hg⟩
      · have hbound := index.1.1.isLt
        have hvalue : (M.data.layers.atomLayer atom).val = 2 := by omega
        rw [hvalue]
        norm_num only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
        rw [h]
        exact ⟨(hnative index).2.2.mpr (by omega), (hnative index).1.2⟩
    | inr current =>
      rw [heq] at h hlayer
      change (M.data.layers.atomLayer atom).val = 1 at hlayer
      rw [hlayer]
      norm_num only [Nat.cast_one, sub_self, zero_mul, one_mul]
      rw [h]
      exact ⟨hstarPos, hstarLt⟩
  have hparents : ∀ {parent child}, M.data.incidence.Parent parent child →
      eventTime child < eventTime parent := by
    intro parent child hparent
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
  exact ⟨⟨hlayers, fun _ _ h => hparents h⟩, hpositive, hparents⟩

end Boltzmann.Molecule.ToyPathSequence
