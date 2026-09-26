import Boltzmann.Estimates.ActualFinalThinLocal
import Boltzmann.Molecule.ActualLayerThinFiberTransport

/-!
# One global thin index on the SAME actual final molecule

Definition12.8 and Proposition12.9(3)--(5), printed137--139. Enumerate the
ORIGINAL physical AtomLayers once, use the actual finite-layer constructor
once, and name its final local cut indices on the SAME resulting raw atoms.
The pure Refinement view has deleted=empty because the O-deletions have
already taken place in the actual prefix. It is not an ambient source erasure.

Exact named-fiber transport proves global forest and ORIGINAL queried-layer
positive component bounds. Actual parent-layer monotonicity and the SAME
local parent relation prove lexicographic order. The SAME local index family's
proved zero/positive-exact-cluster criterion is retained on the actual cuts.
No complete Refinement WellFormed, criterion, forest/count/order certificate
or new target is assumed. Raw zero/root/line-exception and error top-layer laws remain
separate. Atom-free lines remain in the actual molecules, without fake atoms.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ActualLayerThinFiberTransport
open scoped BigOperators

noncomputable section

/-- Pure thin-layer naming on an ALREADY constructed actual molecule.
Each atom reads the index of its own actual temporal cut through the exact
atom name. No further deletion or molecule is constructed. -/
def actualGlobalThinRefinement (data : MoleculeData) (wf : data.WellFormed)
    (indices : ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ) :
    data.layers.Refinement where
  deleted := ∅
  index := fun atom => indices (data.layers.atomLayer atom)
    (data.layerCutAtomEquivIdentity (data.layers.atomLayer atom)
      ⟨atom, (data.layers.mem_atomsAt _ atom).mpr rfl⟩)

private theorem c2658_index_at (data : MoleculeData) (wf : data.WellFormed)
    (indices : ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    (actualGlobalThinRefinement data wf indices).index atom.1 =
      indices layer (data.layerCutAtomEquivIdentity layer atom) := by
  rcases atom with ⟨atom, member⟩
  have same : data.layers.atomLayer atom = layer :=
    (data.layers.mem_atomsAt layer atom).mp member
  subst layer
  rfl

/-- The global raw thin atom set is exactly the inverse-named fiber of
the SAME actual temporal cut's supplied index, including empty fibers. -/
theorem actualGlobalThinRefinement_atomsAtThin_eq (data : MoleculeData)
    (wf : data.WellFormed)
    (indices : ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (zeta : ThinLayer data.layers.bounds) :
    (actualGlobalThinRefinement data wf indices).atomsAtThin zeta =
      namedThinFiber data wf zeta.layer (indices zeta.layer) zeta.index := by
  classical
  ext atom
  rw [LayerData.Refinement.mem_atomsAtThin]
  constructor
  · rintro ⟨_, same⟩
    have layerEq : data.layers.atomLayer atom = zeta.layer :=
      congrArg ThinLayer.layer same
    let selected : data.incidence.AtomIn (data.layers.atomsAt zeta.layer) :=
      ⟨atom, (data.layers.mem_atomsAt zeta.layer atom).mpr layerEq⟩
    apply (mem_namedThinFiber_iff data wf zeta.layer (indices zeta.layer)
      zeta.index selected).mpr
    have indexEq : (actualGlobalThinRefinement data wf indices).index atom = zeta.index :=
      congrArg ThinLayer.index same
    rw [c2658_index_at data wf indices zeta.layer selected] at indexEq
    exact indexEq
  · intro member
    have inLayer : atom ∈ data.layers.atomsAt zeta.layer := by
      obtain ⟨target, _, same⟩ := Finset.mem_image.mp member
      rw [← same]
      exact ((data.layerCutAtomEquivIdentity zeta.layer).symm target).2
    let selected : data.incidence.AtomIn (data.layers.atomsAt zeta.layer) := ⟨atom, inLayer⟩
    have indexEq := (mem_namedThinFiber_iff data wf zeta.layer (indices zeta.layer)
      zeta.index selected).mp member
    refine ⟨Finset.notMem_empty _, ?_⟩
    apply (ThinLayer.ext_iff' _ _).mpr
    exact ⟨congrArg Subtype.val ((data.layers.mem_atomsAt zeta.layer atom).mp inLayer),
      (c2658_index_at data wf indices zeta.layer selected).trans indexEq⟩

private theorem c2658_parent_order (data : MoleculeData) (wf : data.WellFormed)
    (indices : ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData wf layer).incidence.Atom → ℕ)
    (ordered : ∀ layer, ∀ first second : (data.layerCutMoleculeData wf layer).incidence.Atom,
      (data.layerCutMoleculeData wf layer).incidence.Parent first second →
        ¬ indices layer first < indices layer second)
    {first second : data.incidence.Atom} (parent : data.incidence.Parent first second) :
    ((actualGlobalThinRefinement data wf indices).thinLayer second).Le
      ((actualGlobalThinRefinement data wf indices).thinLayer first) := by
  have monotone := wf.parentLayersMonotone parent
  by_cases same : (data.layers.atomLayer second).1 = (data.layers.atomLayer first).1
  · let layer := data.layers.atomLayer first
    let firstAtom : data.incidence.AtomIn (data.layers.atomsAt layer) :=
      ⟨first, (data.layers.mem_atomsAt layer first).mpr rfl⟩
    let secondAtom : data.incidence.AtomIn (data.layers.atomsAt layer) :=
      ⟨second, (data.layers.mem_atomsAt layer second).mpr (Subtype.ext same)⟩
    have namedParent := (data.layerCutRaw_parent_naming_iff wf layer firstAtom secondAtom).mpr parent
    have noUp := ordered layer _ _ namedParent
    have rawOrder : (actualGlobalThinRefinement data wf indices).index second ≤
        (actualGlobalThinRefinement data wf indices).index first := by
      rw [c2658_index_at data wf indices layer secondAtom,
        c2658_index_at data wf indices layer firstAtom]
      exact Nat.le_of_not_gt noUp
    exact Or.inr ⟨same, rawOrder⟩
  · apply Or.inl
    change (data.layers.atomLayer second).1 < (data.layers.atomLayer first).1
    omega

/-- Refine ALL original physical layers ONCE, then construct one global
thin index on the SAME actual final N. Its literal raw fibers form bounded
forest partitions, satisfy the ORIGINAL per-layer positive-component bound,
and have the paper's parent-compatible lexicographic ordering. The original
integer sum-rho budget, completed blocks, fullness and labels are retained.
The SAME cut-index family's actual zero/positive-cluster criterion is retained.
No global index/forest/count/order or complete Refinement.WellFormed is supplied. -/
theorem exists_actualGlobalThinRefinement_of_exactF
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
              0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed query cluster) := by
  classical
  let layers := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList
  have nodup : layers.Nodup := Finset.nodup_toList _
  obtain ⟨N, trace, completed, targetFull, count, labels, localLaws⟩ :=
    exists_actualFiniteLayerRefinement_thinLocal_of_exactF M member full layers nodup
  have total : (trace.stepCount : ℤ) ≤ ∑ layer : AtomLayer M.data.layers.bounds,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer) := by
    simpa only [layers, Finset.sum_map_toList] using count
  have allLocal (query : AtomLayer N.data.layers.bounds) :
      ∃ index : (N.data.layerCutMoleculeData N.wellFormed query).incidence.Atom → ℕ,
        (∀ atom, index atom ≤ parameters.recollisionCap + 1) ∧
        ((Finset.range (parameters.recollisionCap + 2)).biUnion
          (fun k => Finset.univ.filter fun atom => index atom = k) = Finset.univ) ∧
        (∀ k k' : ℕ, k ≠ k' →
          Disjoint (Finset.univ.filter fun atom => index atom = k)
            (Finset.univ.filter fun atom => index atom = k')) ∧
        (∀ k : ℕ, (N.data.layerCutMoleculeData N.wellFormed query).incidence.IsForestIn
          (N.data.layerCutMoleculeData_wellFormed N.wellFormed query).bondOrientation
          (Finset.univ.filter fun atom => index atom = k)) ∧
        (∀ k : ℕ, 1 ≤ k →
          ((N.data.layerCutMoleculeData N.wellFormed query).incidence.bondComponentNumber
            (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq.symm query))) ∧
        (∀ first second : (N.data.layerCutMoleculeData N.wellFormed query).incidence.Atom,
          (N.data.layerCutMoleculeData N.wellFormed query).incidence.Parent first second →
            ¬ index first < index second) ∧
        (∀ atom : (N.layerCut query).data.incidence.Atom, index atom = 0 ↔
          ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent query
              ((layerCutDefinition57ComponentEquiv N query).symm
                ((N.layerCut query).data.incidence.moleculeComponentOfAtom
                  (N.layerCut query).wellFormed.atomsHaveTwoBottomPorts atom)),
            0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed query cluster) := by
    let original := AtomLayer.cast trace.bounds_eq.symm query
    have present : original ∈ layers := Finset.mem_toList.mpr (Finset.mem_univ _)
    have same : AtomLayer.cast trace.bounds_eq original = query := by
      apply Subtype.ext
      simp only [original, AtomLayer.val_cast]
    have laws := localLaws original present
    dsimp only at laws
    rw [same] at laws
    exact laws
  choose indices properties using allLocal
  let view := actualGlobalThinRefinement N.data N.wellFormed indices
  have indexBound (atom : N.data.incidence.Atom) :
      view.index atom ≤ parameters.recollisionCap + 1 :=
    (properties (N.data.layers.atomLayer atom)).1 _
  have fibers (zeta : ThinLayer N.data.layers.bounds) :
      view.atomsAtThin zeta =
        namedThinFiber N.data N.wellFormed zeta.layer (indices zeta.layer) zeta.index :=
    actualGlobalThinRefinement_atomsAtThin_eq N.data N.wellFormed indices zeta
  refine ⟨N, trace, completed, targetFull, total, labels, indices, rfl,
    indexBound, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro layer
    ext atom
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨k, _, member⟩
      have same := (view.mem_atomsAtThin ⟨layer, k⟩ atom).mp member
      exact (N.data.layers.mem_atomsAt layer atom).mpr (congrArg ThinLayer.layer same.2)
    · intro member
      refine ⟨view.index atom, Finset.mem_range.mpr (by have := indexBound atom; omega), ?_⟩
      apply (view.mem_atomsAtThin ⟨layer, view.index atom⟩ atom).mpr
      refine ⟨Finset.notMem_empty _, ?_⟩
      apply (ThinLayer.ext_iff' _ _).mpr
      exact ⟨congrArg Subtype.val ((N.data.layers.mem_atomsAt layer atom).mp member), rfl⟩
  · intro zeta xi distinct
    apply Finset.disjoint_left.mpr
    intro atom first second
    exact distinct (((view.mem_atomsAtThin zeta atom).mp first).2.symm.trans
      ((view.mem_atomsAtThin xi atom).mp second).2)
  · intro zeta
    rw [fibers zeta]
    exact (layerCutThinFiber_isForestIn_iff N.data N.wellFormed zeta.layer
      (indices zeta.layer) zeta.index).mpr ((properties zeta.layer).2.2.2.1 zeta.index)
  · intro layer k positive
    rw [fibers, layerCutThinFiber_bondComponentNumber_eq]
    have bound := (properties (AtomLayer.cast trace.bounds_eq layer)).2.2.2.2.1 k positive
    have back : AtomLayer.cast trace.bounds_eq.symm (AtomLayer.cast trace.bounds_eq layer) =
        layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    simpa only [back] using bound
  · intro first second parent
    exact c2658_parent_order N.data N.wellFormed indices
      (fun layer => (properties layer).2.2.2.2.2.1) parent
  · intro query
    exact (properties query).2.2.2.2.2.2

end

end Boltzmann.HardSphere
