module

public import Mathlib

/-!
# M0 spike: almost-everywhere flow totalization

This generic structure tests the conull-set and totalized-flow interface. It is
not the final specification of paper Proposition 1.2 or an external axiom.
-/

@[expose] public section

namespace Boltzmann.Spikes

structure AEFlowPrototype (α : Type*) [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) where
  regular : Set α
  regular_ae : ∀ᵐ x ∂μ, x ∈ regular
  flow : ℝ → α → α
  measurable_flow : ∀ t, Measurable (flow t)
  measurePreserving_flow :
    ∀ t, MeasureTheory.MeasurePreserving (flow t) μ μ
  flow_zero : ∀ᵐ x ∂μ, flow 0 x = x
  flow_add : ∀ s t, ∀ᵐ x ∂μ, flow (s + t) x = flow s (flow t x)
  maps_regular : ∀ t, Set.MapsTo (flow t) regular regular

end Boltzmann.Spikes

