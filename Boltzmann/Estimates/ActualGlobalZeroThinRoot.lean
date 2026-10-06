module

public import Boltzmann.Estimates.ActualZeroThinRoot
public import Boltzmann.Estimates.ActualGlobalZeroThinCount
public import Boltzmann.Estimates.ActualCompletedZeroPreservation

/-!
# Original crossing roots of the SAME global zero-thin atom classes

Proposition 12.9(6), proof Part 3, on the SAME actual final molecule,
completed prefix and chosen index family returned by the global zero-count
producer. Its completed zero-fiber law discharges the weaker forward-fiber
input extracted from the existing single-layer root proofs.

The literal selected-fiber graph isomorphism transports the queried raw
component to the actual cut and transports the produced root atom back.
A cardinal equality is not used to infer component or incidence equality.
All earlier conclusions and original hypotheses remain unchanged. There is
no second target/index, target-F assumption, root oracle, or empty-line atom.
Clause (7)'s per-layer line-exception bound remains a separate consumer.

This draft requires the two narrowly proposed C2663 old-source refactors
and the C2660 global zero-count module under their intended production paths.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ActualLayerThinFiberTransport
open Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section

private def c2663_componentEquiv (M N : RawIncidence)
    (hM : M.BondOrientationWellFormed) (hN : N.BondOrientationWellFormed)
    (A : Finset M.Atom) (B : Finset N.Atom)
    (iso : FiniteUndirectedMultigraphIso
      (M.inducedBondMultigraph hM A) (N.inducedBondMultigraph hN B)) :
    M.BondComponent A ≃ N.BondComponent B :=
  (M.inducedBondMultigraphComponentEquiv hM A).symm.trans
    (iso.componentEquiv.trans (N.inducedBondMultigraphComponentEquiv hN B))

private theorem c2663_componentEquiv_atom (M N : RawIncidence)
    (hM : M.BondOrientationWellFormed) (hN : N.BondOrientationWellFormed)
    (A : Finset M.Atom) (B : Finset N.Atom)
    (iso : FiniteUndirectedMultigraphIso
      (M.inducedBondMultigraph hM A) (N.inducedBondMultigraph hN B))
    (atom : M.AtomIn A) :
    c2663_componentEquiv M N hM hN A B iso (M.atomBondComponent A atom) =
      N.atomBondComponent B (iso.vertexEquiv atom) := by
  exact congrArg (N.inducedBondMultigraphComponentEquiv hN B)
    (iso.componentEquiv_componentOf atom)

private theorem c2663_vertex_inverse_val (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (index : (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ) (k : ℕ)
    (atom : (data.layerCutMoleculeData wf layer).incidence.AtomIn
      (Finset.univ.filter fun atom => index atom = k)) :
    ((layerCutThinFiberBondGraphIso data wf layer index k).vertexEquiv.symm atom).val =
      ((data.layerCutAtomEquivIdentity layer).symm atom.val).val := by
  rfl

private theorem c2663_raw_zero_root
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layers : List (AtomLayer M.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (layer : AtomLayer M.data.layers.bounds)
    (index : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom → ℕ)
    (zeroCriterion : ∀ atom, index atom = 0 ↔
      ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
          (AtomLayer.cast trace.bounds_eq layer)
          ((layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).symm
            ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
              (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
              atom)),
        0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
          (AtomLayer.cast trace.bounds_eq layer) cluster)
    (component : N.data.incidence.BondComponent
      (namedThinFiber N.data N.wellFormed (AtomLayer.cast trace.bounds_eq layer) index 0)) :
    ∃ root : M.data.ExactLayerLine layer,
      root.val ∈ M.data.layers.linesCrossingAt layer ∧
      ∃ atom : N.data.incidence.AtomIn
          (namedThinFiber N.data N.wellFormed (AtomLayer.cast trace.bounds_eq layer) index 0),
        N.data.incidence.atomBondComponent
            (namedThinFiber N.data N.wellFormed (AtomLayer.cast trace.bounds_eq layer) index 0)
            atom = component ∧
        N.data.incidence.AtomOnLine atom.val (trace.lineEquiv root.val) := by
  classical
  let finalLayer := AtomLayer.cast trace.bounds_eq layer
  let cut := N.layerCut finalLayer
  let rawSet := namedThinFiber N.data N.wellFormed finalLayer index 0
  let cutSet : Finset cut.data.incidence.Atom := Finset.univ.filter fun atom => index atom = 0
  let iso := layerCutThinFiberBondGraphIso N.data N.wellFormed finalLayer index 0
  let equiv := c2663_componentEquiv N.data.incidence cut.data.incidence
    N.wellFormed.bondOrientation cut.wellFormed.bondOrientation rawSet cutSet iso
  obtain ⟨root, crosses, atom, owner, namedOn⟩ :=
    actual_zeroThin_component_meets_original_root_of_zeroFiber M N trace member layer
      (fun a targetZero b connected =>
        ((trace.exactLayer_zero_component_preserved_of_completed
          layers completed layer a targetZero).2 b).mp connected)
      index zeroCriterion (equiv component)
  let rawAtom : N.data.incidence.AtomIn rawSet := iso.vertexEquiv.symm atom
  have read := c2663_componentEquiv_atom N.data.incidence cut.data.incidence
    N.wellFormed.bondOrientation cut.wellFormed.bondOrientation rawSet cutSet iso rawAtom
  have mapped : equiv (N.data.incidence.atomBondComponent rawSet rawAtom) =
      cut.data.incidence.atomBondComponent cutSet atom := by
    change equiv (N.data.incidence.atomBondComponent rawSet rawAtom) =
      cut.data.incidence.atomBondComponent cutSet (iso.vertexEquiv rawAtom) at read
    simpa only [rawAtom, Equiv.apply_symm_apply] using read
  have rawOwner : N.data.incidence.atomBondComponent rawSet rawAtom = component :=
    equiv.injective (mapped.trans owner)
  have rawValue : rawAtom.val =
      ((N.data.layerCutAtomEquivIdentity finalLayer).symm atom.val).val :=
    c2663_vertex_inverse_val N.data N.wellFormed finalLayer index 0 atom
  have cutOn : (N.data.layerCutRawIncidence N.wellFormed finalLayer
      (N.data.layerCutInitialLinkCount finalLayer)).AtomOnLine atom.val
        (N.data.layerCutLineEquivIdentity finalLayer
          (trace.exactLayerLineEquiv layer root)) := namedOn
  have rawOn := (N.data.layerCutRawIncidence_atomOnLine_naming_iff N.wellFormed finalLayer
    (N.data.layerCutInitialLinkCount finalLayer)
    ((N.data.layerCutAtomEquivIdentity finalLayer).symm atom.val)
    (trace.exactLayerLineEquiv layer root)).mp
      (by simpa only [Equiv.apply_symm_apply] using cutOn)
  refine ⟨root, crosses, rawAtom, rawOwner, ?_⟩
  rw [rawValue]
  simpa only [ODeletionPrefix.exactLayerLineEquiv_val] using rawOn

/-- The original full regular source yields the SAME actual global
refinement as the zero-count producer, with an original crossing root
incident to a real atom of each exact queried raw zero-thin class. -/
theorem exists_actualGlobalThinRefinement_zeroCount_root_of_exactF
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl
        (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList ∧
      N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤ (∑ layer : AtomLayer M.data.layers.bounds,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
          (M.data.layers.atomsAt layer)) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
        (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
        let view := actualGlobalThinRefinement N.data N.wellFormed indices
        view.deleted = ∅ ∧
        (∀ atom, view.index atom ≤ parameters.recollisionCap + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.recollisionCap + 2)).biUnion
            (fun k => view.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (view.atomsAtThin zeta) (view.atomsAtThin xi)) ∧
        (∀ zeta : ThinLayer N.data.layers.bounds,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation (view.atomsAtThin zeta)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
          (view.thinLayer second).Le (view.thinLayer first)) ∧
        (∀ query : AtomLayer N.data.layers.bounds,
          ∀ atom : (N.layerCut query).data.incidence.Atom, indices query atom = 0 ↔
            ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent query
                ((layerCutDefinition57ComponentEquiv N query).symm
                  ((N.layerCut query).data.incidence.moleculeComponentOfAtom
                    (N.layerCut query).wellFormed.atomsHaveTwoBottomPorts atom)),
              0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed query cluster) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          N.data.incidence.bondComponentNumber
              (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          ∀ component : N.data.incidence.BondComponent
              (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩),
            ∃ root : M.data.ExactLayerLine layer,
              root.val ∈ M.data.layers.linesCrossingAt layer ∧
              ∃ atom : N.data.incidence.AtomIn
                  (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩),
                N.data.incidence.atomBondComponent
                    (view.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) atom = component ∧
                N.data.incidence.AtomOnLine atom.val (trace.lineEquiv root.val)) := by
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, deleted,
    indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion, zeroCount⟩ :=
    exists_actualGlobalThinRefinement_zeroCount_of_exactF M member full
  refine ⟨N, trace, completed, targetFull, count, labels, indices, deleted,
    indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion, zeroCount, ?_⟩
  intro layer
  rw [actualGlobalThinRefinement_atomsAtThin_eq N.data N.wellFormed indices
    ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩]
  exact c2663_raw_zero_root M N trace (Or.inl member)
      (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList completed layer
      (indices (AtomLayer.cast trace.bounds_eq layer))
      (zeroCriterion (AtomLayer.cast trace.bounds_eq layer))

end

end Boltzmann.HardSphere
