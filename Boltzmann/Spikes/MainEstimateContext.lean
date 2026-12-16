module

public import Mathlib

/-!
# M0 spike: shared main-estimate context

The four main estimates must share all dependent data. This prototype tests
that ownership pattern only; it does not state Propositions 3.25 or 6.1-6.3.
-/

@[expose] public section

namespace Boltzmann.Spikes

structure MainEstimateContextPrototype (Object : Type*) where
  dimension : ℕ
  epsilon : ℝ
  terminalTime : ℝ
  layerCount : ℕ
  timeStep : ℝ
  amplitude : ℕ → ℝ
  moleculeCutoff : ℕ → ℕ
  velocityWeight : ℕ → ℝ
  gainExponent : ℕ → ℝ
  approximation : ℕ → Object
  connectedPart : Finset ℕ → Object
  primaryError : Object
  secondaryError : Object
  truncationError : Object

structure MainEstimateSpecificationsPrototype
    {Object : Type*} (ctx : MainEstimateContextPrototype Object) where
  proposition325 : Prop
  proposition61 : Prop
  proposition62 : Prop
  proposition63 : Prop

end Boltzmann.Spikes

