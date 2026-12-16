module

public import Boltzmann.Molecule.ActualZeroComponentPrefix
public import Boltzmann.Molecule.Section10.ExactStructuralConsequences

/-!
# An original root still meets the actual atom-bearing zero component

Proposition 12.9(6), proof Part 3: the original Section 10 root is
transported through the SAME actual refining prefix using the proved
zero-component line fiber. Actual target connectivity transfers atom
incidence to that root line, rather than merely recording its owner.

The original root is produced from exact regular/error membership. No
target-F qualification, supplied crossing root, source atom-survival law,
or global nonempty-component premise is assumed. The query is atom-bearing;
isolated empty-line components are retained but are not assigned atoms.
The final zero-thin index and multi-layer assembly remain later consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

private theorem c2625_hasAtom_iff_of_connected
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    {first second : data.ExactLayerLine layer}
    (connected : data.ExactSameLayerComponent layer first second) :
    (∃ atom : data.incidence.Atom,
      data.layers.atomLayer atom = layer ∧ data.incidence.AtomOnLine atom first.val) ↔
    (∃ atom : data.incidence.Atom,
      data.layers.atomLayer atom = layer ∧ data.incidence.AtomOnLine atom second.val) := by
  induction connected with
  | rel first second adjacent =>
      obtain ⟨atom, inLayer, firstOn, secondOn⟩ := adjacent
      exact ⟨fun _ => ⟨atom, inLayer, secondOn⟩,
        fun _ => ⟨atom, inLayer, firstOn⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

/-- The original Section 10 root meets the SAME actual atom-bearing
component whenever its original line fiber transports forward through the
given prefix. Root and target atom witnesses are produced, not supplied. -/
theorem exists_original_root_incident_of_componentFiber
    {parameters : MoleculeData.Definition320Parameters}
    (M : LabeledMolecule) {target : MoleculeData}
    (trace : ODeletionPrefix M.data target)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds)
    (anchor : M.data.ExactLayerLine layer)
    (hasAtom : ∃ atom : target.incidence.Atom,
      target.layers.atomLayer atom = AtomLayer.cast trace.bounds_eq layer ∧
      target.incidence.AtomOnLine atom
        (trace.exactLayerLineEquiv layer anchor).val)
    (forward : ∀ b : M.data.ExactLayerLine layer,
      M.data.ExactSameLayerComponent layer anchor b →
        target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer anchor) (trace.exactLayerLineEquiv layer b)) :
    ∃ root : M.data.ExactLayerLine layer,
      root.val ∈ M.data.layers.linesCrossingAt layer ∧
      (∃ atom : target.incidence.Atom,
        target.layers.atomLayer atom = AtomLayer.cast trace.bounds_eq layer ∧
        target.incidence.AtomOnLine atom (trace.lineEquiv root.val)) ∧
      target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
        (trace.exactLayerLineEquiv layer anchor)
        (trace.exactLayerLineEquiv layer root) := by
  obtain ⟨root, crosses, owner⟩ :=
    MoleculeData.section10_component_root_of_exactF_or_error member layer
      (M.data.exactLayerComponentOfLine layer anchor)
  have oldPath : M.data.ExactSameLayerComponent layer anchor root :=
    (M.data.exactLayerComponentOfLine_eq_iff layer anchor root).mp owner.symm
  have actualPath := forward root oldPath
  have incident := (c2625_hasAtom_iff_of_connected target
    (AtomLayer.cast trace.bounds_eq layer) actualPath).mp hasAtom
  refine ⟨root, crosses, ?_, actualPath⟩
  simpa only [exactLayerLineEquiv_val] using incident

/-- An atom-bearing actual zero component meets the SAME transported
original crossing-root line, with a genuine target layer atom on that line.
Original exact-F/error membership produces the root internally. -/
theorem exists_original_root_incident_of_zero_component
    {parameters : MoleculeData.Definition320Parameters}
    (M : LabeledMolecule) {target : MoleculeData}
    (trace : ODeletionPrefix M.data target)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds)
    (refines : trace.IsExactLayerRefining layer)
    (anchor : M.data.ExactLayerLine layer)
    (hasAtom : ∃ atom : target.incidence.Atom,
      target.layers.atomLayer atom = AtomLayer.cast trace.bounds_eq layer ∧
      target.incidence.AtomOnLine atom
        (trace.exactLayerLineEquiv layer anchor).val)
    (zero : ¬ ∃ cluster ∈ target.exactLayerClustersInComponent
        (AtomLayer.cast trace.bounds_eq layer)
        (target.exactLayerComponentOfLine (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer anchor)),
      0 < target.exactLayerClusterRecollisionNumber trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer) cluster) :
    ∃ root : M.data.ExactLayerLine layer,
      root.val ∈ M.data.layers.linesCrossingAt layer ∧
      (∃ atom : target.incidence.Atom,
        target.layers.atomLayer atom = AtomLayer.cast trace.bounds_eq layer ∧
        target.incidence.AtomOnLine atom (trace.lineEquiv root.val)) ∧
      target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
        (trace.exactLayerLineEquiv layer anchor)
        (trace.exactLayerLineEquiv layer root) := by
  exact trace.exists_original_root_incident_of_componentFiber M member layer anchor hasAtom
    (fun b connected =>
      ((trace.exactLayer_zero_component_preserved layer refines anchor zero).2 b).mp connected)

end Boltzmann.Molecule.ODeletionPrefix
