module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Measurable extra-source restriction of a partial equivalence

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188,
especially the fixed-branch changes of variables in (A.1)--(A.2).
This is the generic measure-theoretic restriction step already used in
`PhysicalOpenGapWordMeasurableRestriction`, with possibly different source
and target spaces and measures.

The actual `PartialEquiv.restr` keeps both maps unchanged. Its source is
the original source intersected with the additional gate, and its target
is the original target intersected with the inverse preimage of that gate.
Measurability and both restricted measure-preserving laws are derived
from measurable original data, the original forward law, and a measurable
gate. No arbitrary governing predicate is asserted measurable. No branch
partition, branch coverage, dynamics existence, or global flow law follows
from this module alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Measurable maps and exact domains for the actual extra-source
restriction; the gate need not be contained in the original source. -/
theorem measurableData_restr
    (branch : PartialEquiv α β)
    (data : Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target)
    (gate : Set α) (gateMeas : MeasurableSet gate) :
    Measurable (branch.restr gate) ∧ Measurable (branch.restr gate).symm ∧
      MeasurableSet (branch.restr gate).source ∧
      MeasurableSet (branch.restr gate).target := by
  exact ⟨data.1, data.2.1, data.2.2.1.inter gateMeas,
    data.2.2.2.inter (gateMeas.preimage data.2.1)⟩

/-- Both measure-preserving laws for the actual additional restriction.
The new forward law is obtained by restricting the original pushforward
identity. The new inverse law follows from that forward law and the
partial inverse identity only on the restricted source. -/
theorem measurePreserving_restr_both
    {μ : Measure α} {ν : Measure β}
    (branch : PartialEquiv α β)
    (data : Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target)
    (forward : MeasurePreserving branch (μ.restrict branch.source)
      (ν.restrict branch.target))
    (gate : Set α) (gateMeas : MeasurableSet gate) :
    MeasurePreserving (branch.restr gate)
        (μ.restrict (branch.restr gate).source)
        (ν.restrict (branch.restr gate).target) ∧
      MeasurePreserving (branch.restr gate).symm
        (ν.restrict (branch.restr gate).target)
        (μ.restrict (branch.restr gate).source) := by
  have restrictedData := measurableData_restr branch data gate gateMeas
  have restrictedForward : MeasurePreserving (branch.restr gate)
      (μ.restrict (branch.restr gate).source)
      (ν.restrict (branch.restr gate).target) := by
    have restricted := forward.restrict_preimage (gateMeas.preimage data.2.1)
    rw [Measure.restrict_restrict
        ((gateMeas.preimage data.2.1).preimage data.1),
      Measure.restrict_restrict (gateMeas.preimage data.2.1)] at restricted
    have sourceEq : branch ⁻¹' (branch.symm ⁻¹' gate) ∩ branch.source =
        branch.source ∩ gate := by
      rw [Set.inter_comm, branch.source_inter_preimage_inv_preimage]
    rw [sourceEq] at restricted
    change MeasurePreserving branch (μ.restrict (branch.source ∩ gate))
      (ν.restrict (branch.target ∩ branch.symm ⁻¹' gate))
    simpa only [Set.inter_comm] using restricted
  refine ⟨restrictedForward, restrictedData.2.1, ?_⟩
  rw [← restrictedForward.map_eq,
    Measure.map_map restrictedData.2.1 restrictedData.1]
  calc
    (μ.restrict (branch.restr gate).source).map
        ((branch.restr gate).symm ∘ (branch.restr gate)) =
        (μ.restrict (branch.restr gate).source).map id := by
      apply Measure.map_congr
      exact (ae_restrict_mem restrictedData.2.2.1).mono fun initial member =>
        (branch.restr gate).left_inv member
    _ = μ.restrict (branch.restr gate).source := Measure.map_id

end Boltzmann.Molecule
