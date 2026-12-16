module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Tactic

/-!
# Local-to-global joint continuity for a genuine real action

This is an internal topology kernel for the actual real-time quotient
action. Its local input is a genuine jointly continuous time-state map
on a two-sided interval about zero times an open neighborhood of each
state. The physical matching-window theorem supplies this input later;
it is not a new assumption in a source hard-sphere theorem.

Continuous orbit maps and the exact additive action law first show that,
at a fixed state, continuity of a time slice is locally constant as a
predicate of time. The inverse small time uses the same genuine local
window and orbit continuity. Connectedness of the real line then gives
continuity of every fixed-time map from the zero-time identity. Finally,
rebasing an arbitrary time-state point into its actual zero-time window
proves joint continuity everywhere.

No continuity or homeomorphism property of the fixed-time maps is assumed.
The state space need not be Hausdorff, second countable, or locally compact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Filter Topology

private theorem continuousAt_realAction_slice_in_local_window
    {X : Type*} [TopologicalSpace X]
    (f : ℝ → X → X) {δ s : ℝ} {U : Set X} {x : X}
    (openU : IsOpen U) (member : x ∈ U) (time : s ∈ Ioo (-δ) δ)
    (joint : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo (-δ) δ ×ˢ U)) :
    ContinuousAt (f s) x := by
  have atPair : ContinuousAt (fun p : ℝ × X => f p.1 p.2) (s, x) :=
    joint.continuousAt ((isOpen_Ioo.prod openU).mem_nhds ⟨time, member⟩)
  exact atPair.comp (continuousAt_const.prodMk continuousAt_id)

private theorem eventually_iff_continuousAt_realAction_slice
    {X : Type*} [TopologicalSpace X]
    (f : ℝ → X → X)
    (add : ∀ s t : ℝ, ∀ x : X, f (s + t) x = f t (f s x))
    (orbits : ∀ x : X, Continuous (fun t : ℝ => f t x))
    (localJoint : ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧
      ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo (-δ) δ ×ˢ U))
    (x : X) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ContinuousAt (f t) x ↔ ContinuousAt (f s) x := by
  obtain ⟨δ, positive, U, openU, member, joint⟩ := localJoint (f t x)
  have zeroTime : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos positive, positive⟩
  have forwardClock : ContinuousAt (fun s : ℝ => s - t) t :=
    continuousAt_id.sub continuousAt_const
  have backwardClock : ContinuousAt (fun s : ℝ => t - s) t :=
    continuousAt_const.sub continuousAt_id
  have forwardNear : ∀ᶠ s in 𝓝 t, s - t ∈ Ioo (-δ) δ :=
    forwardClock.eventually_mem (by simpa only [sub_self] using isOpen_Ioo.mem_nhds zeroTime)
  have backwardNear : ∀ᶠ s in 𝓝 t, t - s ∈ Ioo (-δ) δ :=
    backwardClock.eventually_mem (by simpa only [sub_self] using isOpen_Ioo.mem_nhds zeroTime)
  have orbitNear : ∀ᶠ s in 𝓝 t, f s x ∈ U :=
    (orbits x).continuousAt.eventually_mem (openU.mem_nhds member)
  filter_upwards [forwardNear, backwardNear, orbitNear] with s forward backward orbitMember
  constructor
  · intro atTime
    have smallStep := continuousAt_realAction_slice_in_local_window f openU member forward joint
    have same : f (s - t) ∘ f t = f s := by
      funext y
      change f (s - t) (f t y) = f s y
      calc
        f (s - t) (f t y) = f (t + (s - t)) y := (add t (s - t) y).symm
        _ = f s y := congrArg (fun r : ℝ => f r y) (by ring)
    rw [← same]
    exact smallStep.comp atTime
  · intro atTime
    have smallStep :=
      continuousAt_realAction_slice_in_local_window f openU orbitMember backward joint
    have same : f (t - s) ∘ f s = f t := by
      funext y
      change f (t - s) (f s y) = f t y
      calc
        f (t - s) (f s y) = f (s + (t - s)) y := (add s (t - s) y).symm
        _ = f t y := congrArg (fun r : ℝ => f r y) (by ring)
    rw [← same]
    exact smallStep.comp atTime

private theorem continuousAt_realAction_slice_of_local_joint
    {X : Type*} [TopologicalSpace X]
    (f : ℝ → X → X)
    (zero : ∀ x : X, f 0 x = x)
    (add : ∀ s t : ℝ, ∀ x : X, f (s + t) x = f t (f s x))
    (orbits : ∀ x : X, Continuous (fun t : ℝ => f t x))
    (localJoint : ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧
      ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo (-δ) δ ×ˢ U))
    (x : X) (t : ℝ) : ContinuousAt (f t) x := by
  let S : Set ℝ := {s | ContinuousAt (f s) x}
  have stable := eventually_iff_continuousAt_realAction_slice f add orbits localJoint x
  have openS : IsOpen S := by
    apply isOpen_iff_eventually.mpr
    intro s member
    exact (stable s).mono fun _ nearby => nearby.mp member
  have openComplement : IsOpen Sᶜ := by
    apply isOpen_iff_eventually.mpr
    intro s member
    filter_upwards [stable s] with r nearby
    intro continuousSlice
    exact member (nearby.mpr continuousSlice)
  have zeroFunction : f 0 = id := funext zero
  have containsZero : (0 : ℝ) ∈ S := by
    change ContinuousAt (f 0) x
    rw [zeroFunction]
    exact continuousAt_id
  have allTimes : S = univ :=
    (show IsClopen S from ⟨isOpen_compl_iff.mp openComplement, openS⟩).eq_univ ⟨0, containsZero⟩
  have member : t ∈ S := allTimes.symm ▸ mem_univ t
  exact member

/-- A genuine additive real action with continuous orbits is jointly
continuous everywhere if its actual time-state map is jointly continuous
on a two-sided zero-time interval times an open neighborhood of each
state. Continuity of every fixed-time map is proved internally using
connectedness of the time line; it is not an input assumption.

The explicit local property is an internal interface for constructed
matching windows. A physical application must prove that property for
the actual action and carrier, rather than add it to the source theorem. -/
theorem continuous_realAction_of_local_joint
    {X : Type*} [TopologicalSpace X]
    (f : ℝ → X → X)
    (zero : ∀ x : X, f 0 x = x)
    (add : ∀ s t : ℝ, ∀ x : X, f (s + t) x = f t (f s x))
    (orbits : ∀ x : X, Continuous (fun t : ℝ => f t x))
    (localJoint : ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧
      ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo (-δ) δ ×ˢ U)) :
    Continuous (fun p : ℝ × X => f p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  obtain ⟨δ, positive, U, openU, member, joint⟩ := localJoint (f t x)
  have zeroTime : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos positive, positive⟩
  have outer : ContinuousAt (fun p : ℝ × X => f p.1 p.2) (t - t, f t x) := by
    simpa only [sub_self] using
      joint.continuousAt ((isOpen_Ioo.prod openU).mem_nhds ⟨zeroTime, member⟩)
  have fixedTime := continuousAt_realAction_slice_of_local_joint f zero add orbits localJoint x t
  have inner : ContinuousAt (fun p : ℝ × X => (p.1 - t, f t p.2)) (t, x) :=
    (continuousAt_fst.sub continuousAt_const).prodMk (fixedTime.comp continuousAt_snd)
  have same : (fun p : ℝ × X => f (p.1 - t) (f t p.2)) =
      (fun p : ℝ × X => f p.1 p.2) := by
    funext p
    calc
      f (p.1 - t) (f t p.2) = f (t + (p.1 - t)) p.2 := (add t (p.1 - t) p.2).symm
      _ = f p.1 p.2 := congrArg (fun r : ℝ => f r p.2) (by ring)
  rw [← same]
  exact outer.comp (f := fun p : ℝ × X => (p.1 - t, f t p.2))
    (g := fun p : ℝ × X => f p.1 p.2) inner

end Boltzmann.HardSphere
