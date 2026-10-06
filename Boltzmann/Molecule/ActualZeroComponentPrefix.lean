module

public import Boltzmann.Molecule.ActualZeroComponentPreservation
public import Boltzmann.Molecule.ActualPrefixClusterRank

/-!
# Zero-component fibers through the same actual refining prefix

Compose the one-step P12.9 Part 1(ii) law in the actual surgery order.
The endpoint is anchored to the SAME original occurring line and the
existing `ODeletionPrefix.exactLayerLineEquiv`; dependent physical-layer
casts are compared through their literal subtype values. The step's
positive connected/separated witnesses are extracted from the existing
`IsExactLayerRefining`, not supplied as extra success premises.

This proves source zero and preservation of the entire original line
fiber from target zero. It does not yet construct the zero-component
quotient injection, atom-bearing count or original root-line incidence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

private def c2623_lineCast {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second) :
    data.ExactLayerLine first ≃ data.ExactLayerLine second := by
  cases same
  exact Equiv.refl _

private theorem c2623_lineCast_val {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (line : data.ExactLayerLine first) :
    (c2623_lineCast same line).val = line.val := by
  cases same
  rfl

private theorem c2623_step_layer {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) :
    AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
      AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

private theorem c2623_step_line {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) (line : source.ExactLayerLine layer) :
    c2623_lineCast (c2623_step_layer first rest layer)
        (rest.exactLayerLineEquiv (AtomLayer.cast first.bounds_eq layer)
          (first.exactLayerLineEquiv layer line)) =
      (ODeletionPrefix.step first rest).exactLayerLineEquiv layer line := by
  apply Subtype.ext
  rw [c2623_lineCast_val, exactLayerLineEquiv_val,
    ODeletion.exactLayerLineEquiv_val, exactLayerLineEquiv_val]
  rfl

private theorem c2623_zero_cast (data : MoleculeData) (wf : data.WellFormed)
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (line : data.ExactLayerLine first) :
    (¬ ∃ cluster ∈ data.exactLayerClustersInComponent second
        (data.exactLayerComponentOfLine second (c2623_lineCast same line)),
      0 < data.exactLayerClusterRecollisionNumber wf second cluster) ↔
    (¬ ∃ cluster ∈ data.exactLayerClustersInComponent first
        (data.exactLayerComponentOfLine first line),
      0 < data.exactLayerClusterRecollisionNumber wf first cluster) := by
  cases same
  rfl

private theorem c2623_connected_cast (data : MoleculeData)
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (a b : data.ExactLayerLine first) :
    data.ExactSameLayerComponent second
        (c2623_lineCast same a) (c2623_lineCast same b) ↔
      data.ExactSameLayerComponent first a b := by
  cases same
  rfl

/-- A zero-positive-cluster terminal component of the SAME actual
layer-refining prefix comes from a zero-positive-cluster original owner
and retains its complete original occurring-line connectivity fiber.
Every per-step positivity and separation input is extracted from the
actual refining predicate; no forest/fullness/unaffectedness is assumed. -/
theorem exactLayer_zero_component_preserved
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds)
      (_refines : trace.IsExactLayerRefining layer)
      (a : source.ExactLayerLine layer),
      (¬ ∃ cluster ∈ target.exactLayerClustersInComponent
          (AtomLayer.cast trace.bounds_eq layer)
          (target.exactLayerComponentOfLine (AtomLayer.cast trace.bounds_eq layer)
            (trace.exactLayerLineEquiv layer a)),
        0 < target.exactLayerClusterRecollisionNumber trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq layer) cluster) →
      (¬ ∃ cluster ∈ source.exactLayerClustersInComponent layer
          (source.exactLayerComponentOfLine layer a),
        0 < source.exactLayerClusterRecollisionNumber trace.source_wellFormed
          layer cluster) ∧
      ∀ b : source.ExactLayerLine layer,
        source.ExactSameLayerComponent layer a b ↔
          target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
            (trace.exactLayerLineEquiv layer a) (trace.exactLayerLineEquiv layer b) := by
  induction trace with
  | done _ _ =>
      intro layer _ a targetZero
      exact ⟨targetZero, fun _ => Iff.rfl⟩
  | @step source middle target first rest ih =>
      intro layer refines a targetZero
      let nextLayer := AtomLayer.cast first.bounds_eq layer
      let nextA := first.exactLayerLineEquiv layer a
      have restZero :
          ¬ ∃ cluster ∈ target.exactLayerClustersInComponent
              (AtomLayer.cast rest.bounds_eq nextLayer)
              (target.exactLayerComponentOfLine (AtomLayer.cast rest.bounds_eq nextLayer)
                (rest.exactLayerLineEquiv nextLayer nextA)),
            0 < target.exactLayerClusterRecollisionNumber rest.target_wellFormed
              (AtomLayer.cast rest.bounds_eq nextLayer) cluster := by
        apply (c2623_zero_cast target rest.target_wellFormed
          (c2623_step_layer first rest layer)
          (rest.exactLayerLineEquiv nextLayer nextA)).mp
        rw [c2623_step_line first rest layer a]
        exact targetZero
      have remainder := ih nextLayer refines.2.2 nextA restZero
      obtain ⟨p, q, pPositive, qPositive, _, connected, separated⟩ := refines.2.1
      have initial := first.exactLayer_zero_component_preserved_of_separating
        layer refines.1 p q pPositive qPositive connected separated a remainder.1
      refine ⟨initial.1, ?_⟩
      intro b
      have restFiber := remainder.2 (first.exactLayerLineEquiv layer b)
      have castFiber := c2623_connected_cast target (c2623_step_layer first rest layer)
        (rest.exactLayerLineEquiv nextLayer nextA)
        (rest.exactLayerLineEquiv nextLayer (first.exactLayerLineEquiv layer b))
      rw [c2623_step_line first rest layer a,
        c2623_step_line first rest layer b] at castFiber
      exact (initial.2 b).trans (restFiber.trans castFiber.symm)

end

end Boltzmann.Molecule.ODeletionPrefix
