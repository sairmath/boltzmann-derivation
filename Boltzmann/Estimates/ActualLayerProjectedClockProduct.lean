module

public import Boltzmann.Molecule.ActualPartitionProjectedClockVolume
public import Boltzmann.Molecule.LayerCutAtomComponents

/-!
# Actual temporal-layer projected clock product

Locked arXiv:2408.07818v3, printed93--94, Proposition9.8 proof part4.
The physical layer atom sets form an actual disjoint partition. Every
original projection witness restricts to each layer block, so the proved
finite-block inequality bounds its volume by the product of block volumes.
No independence or equality of the original cross-layer constraints is
assumed.

Each block projection is then transported to the actual temporal cut
molecule by its literal atom naming. The omitted set is exactly the
pullback of the SAME original omitted labels. The physical layer number
and real layer width are unchanged. Conversely a full native clock is
extended only outside the selected layer; omitted clocks in that layer
remain existential witnesses, not fixed values. The coordinate change
is a scalar-one finite product Lebesgue equivalence.

All original AtomLayer indices remain in the product. An empty atom layer
has a zero-coordinate projected domain of volume one, independently of
its retained empty particle lines. No forest, recollision, source-kernel,
clock-volume estimate, or general Proposition9.8 closure is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerProjectedClockProduct

open Classical MeasureTheory Set
open ActualPartitionProjectedClockVolume
open scoped ENNReal BigOperators

noncomputable section

private def namedOmitted
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (omitted : Finset data.incidence.Atom) :
    Finset (data.layerCutMoleculeData h layer).incidence.Atom :=
  Finset.univ.filter fun atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ omitted

private def retainedNaming
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (omitted : Finset data.incidence.Atom) :
    ↥(data.layers.atomsAt layer \ omitted) ≃
      ↥((Finset.univ : Finset (data.layerCutMoleculeData h layer).incidence.Atom) \
        namedOmitted data h layer omitted) where
  toFun atom :=
    ⟨data.layerCutAtomEquivIdentity layer
        ⟨atom.1, (Finset.mem_sdiff.mp atom.2).1⟩, by
      simpa only [Finset.mem_sdiff, Finset.mem_univ, namedOmitted,
        Finset.mem_filter, Equiv.symm_apply_apply, true_and] using
        (Finset.mem_sdiff.mp atom.2).2⟩
  invFun atom :=
    ⟨((data.layerCutAtomEquivIdentity layer).symm atom.1).1, by
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact ((data.layerCutAtomEquivIdentity layer).symm atom.1).2
      · simpa only [namedOmitted, Finset.mem_filter, Finset.mem_univ, true_and] using
          (Finset.mem_sdiff.mp atom.2).2⟩
  left_inv atom := by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
  right_inv atom := by
    apply Subtype.ext
    exact (data.layerCutAtomEquivIdentity layer).apply_symm_apply _

/-- Exact native volume transport, retaining the original physical layer,
real width, and the literal original omitted labels. -/
theorem volume_projectedBlockClockDomain_eq_layerCut
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (tau : PositiveLayerWidth)
    (omitted : Finset data.incidence.Atom) :
    volume (projectedBlockClockDomain data.layers tau (data.layers.atomsAt layer) omitted) =
      volume (ActualProjectedClockDomain.projectedDomain
        (data.layerCutMoleculeData h layer).layers tau
        ((Finset.univ : Finset (data.layerCutMoleculeData h layer).incidence.Atom).filter
          fun atom => ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ omitted)) := by
  let N := (data.layerCutMoleculeData h layer).incidence
  let block := data.layers.atomsAt layer
  let e := data.layerCutAtomEquivIdentity layer
  let removed := namedOmitted data h layer omitted
  let kept := (Finset.univ : Finset N.Atom) \ removed
  let f := retainedNaming data h layer omitted
  let chart : (↥kept → ℝ) ≃ᵐ (↥(block \ omitted) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : ↥kept => ℝ) f).symm
  have chartApply (times : ↥kept → ℝ) (atom : ↥(block \ omitted)) :
      chart times atom = times (f atom) := rfl
  have preserving : MeasurePreserving chart volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : ↥kept => ℝ) f).symm
  have preimage :
      chart ⁻¹' projectedBlockClockDomain data.layers tau block omitted =
        ActualProjectedClockDomain.projectedDomain
          (data.layerCutMoleculeData h layer).layers tau removed := by
    ext retained
    constructor
    · rintro ⟨times, member, equal⟩
      let named : Definition73RealAtomTimes N := fun atom => times (e.symm atom).1
      refine ⟨named, ⟨?_, ?_⟩, ?_⟩
      · intro atom
        have window := member.1 (e.symm atom).1 (e.symm atom).2
        have physical := (data.layers.mem_atomsAt layer (e.symm atom).1).mp (e.symm atom).2
        change (((layer.1 : ℝ) - 1) * (tau.1 : ℝ) < times (e.symm atom).1 ∧
          times (e.symm atom).1 < (layer.1 : ℝ) * (tau.1 : ℝ))
        simpa only [physical] using window
      · intro parent child relation
        exact member.2 (e.symm parent).1 (e.symm parent).2
          (e.symm child).1 (e.symm child).2
          (data.layerCutRawIncidence_parent_decode h layer
            (data.layerCutInitialLinkCount layer) parent child relation)
      · funext atom
        have read := congrFun equal (f.symm atom)
        rw [chartApply, f.apply_symm_apply] at read
        exact read
    · rintro ⟨times, member, equal⟩
      let original : Definition73RealAtomTimes data.incidence := fun atom =>
        if inside : atom ∈ block then times (e ⟨atom, inside⟩) else 0
      have originalApply (atom : ↥block) :
          original atom.1 = times (e atom) := by
        simp only [original, dite_eq_left atom.2]
        rfl
      refine ⟨original, ⟨?_, ?_⟩, ?_⟩
      · intro atom inside
        rw [originalApply ⟨atom, inside⟩]
        have window := member.1 (e ⟨atom, inside⟩)
        change (((layer.1 : ℝ) - 1) * (tau.1 : ℝ) < times (e ⟨atom, inside⟩) ∧
          times (e ⟨atom, inside⟩) < (layer.1 : ℝ) * (tau.1 : ℝ)) at window
        simpa only [(data.layers.mem_atomsAt layer atom).mp inside] using window
      · intro parent parentMember child childMember relation
        rw [originalApply ⟨parent, parentMember⟩, originalApply ⟨child, childMember⟩]
        exact member.2 _ _
          ((data.layerCutRaw_parent_naming_iff h layer
            ⟨parent, parentMember⟩ ⟨child, childMember⟩).mpr relation)
      · funext atom
        change original atom.1 = chart retained atom
        rw [originalApply ⟨atom.1, (Finset.mem_sdiff.mp atom.2).1⟩, chartApply]
        exact congrFun equal (f atom)
  calc
    _ = volume (chart ⁻¹' projectedBlockClockDomain data.layers tau block omitted) :=
      (preserving.measure_preimage
        (isOpen_projectedBlockClockDomain data.layers tau block omitted).measurableSet.nullMeasurableSet).symm
    _ = _ := congrArg volume preimage

/-- Empty physical layers contribute the zero-coordinate Lebesgue factor
one; their particle-line and edge carriers need not be empty. -/
theorem volume_projected_layerCut_eq_one_of_empty
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (emptyLayer : data.layers.atomsAt layer = ∅)
    (tau : PositiveLayerWidth) (omitted : Finset data.incidence.Atom) :
    volume (ActualProjectedClockDomain.projectedDomain
      (data.layerCutMoleculeData h layer).layers tau
      ((Finset.univ : Finset (data.layerCutMoleculeData h layer).incidence.Atom).filter
        fun atom => ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ omitted)) = 1 := by
  let N := (data.layerCutMoleculeData h layer).incidence
  let removed := namedOmitted data h layer omitted
  letI : IsEmpty N.Atom := ⟨fun atom => by
    have member := ((data.layerCutAtomEquivIdentity layer).symm atom).2
    exact (Finset.eq_empty_iff_forall_notMem.mp emptyLayer) _ member⟩
  have whole : ActualProjectedClockDomain.projectedDomain
      (data.layerCutMoleculeData h layer).layers tau removed = Set.univ := by
    apply Set.eq_univ_of_forall
    intro retained
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_⟩
    · intro atom
      exact isEmptyElim atom
    · intro parent
      exact isEmptyElim parent
    · exact funext fun atom => isEmptyElim atom.1
  change volume (ActualProjectedClockDomain.projectedDomain
    (data.layerCutMoleculeData h layer).layers tau removed) = 1
  calc
    _ = volume (Set.univ : Set (↥((Finset.univ : Finset N.Atom) \ removed) → ℝ)) :=
      congrArg volume whole
    _ = 1 := Measure.pi_empty_univ (fun _ : ↥((Finset.univ : Finset N.Atom) \ removed) =>
      (volume : Measure ℝ))

/-- The actual original projected clock volume is bounded by the product
over ALL original physical layers of their native projected clock volumes.
The only omitted labels on each layer are the exact original pullback. -/
theorem volume_projectedDomain_le_layerCut_product
    (data : MoleculeData) (h : data.WellFormed)
    (tau : PositiveLayerWidth) (omitted : Finset data.incidence.Atom) :
    volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
      ∏ layer : AtomLayer data.layers.bounds,
        volume (ActualProjectedClockDomain.projectedDomain
          (data.layerCutMoleculeData h layer).layers tau
          ((Finset.univ : Finset (data.layerCutMoleculeData h layer).incidence.Atom).filter
            fun atom => ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ omitted)) := by
  have partition : (Finset.univ : Finset (AtomLayer data.layers.bounds)).biUnion
      data.layers.atomsAt = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    exact Finset.mem_biUnion.mpr ⟨data.layers.atomLayer atom, Finset.mem_univ _,
      (data.layers.mem_atomsAt _ atom).mpr rfl⟩
  have disjoint : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (AtomLayer data.layers.bounds))) data.layers.atomsAt := by
    intro first _ second _ different
    apply Finset.disjoint_left.mpr
    intro atom firstMember secondMember
    exact different (((data.layers.mem_atomsAt first atom).mp firstMember).symm.trans
      ((data.layers.mem_atomsAt second atom).mp secondMember))
  calc
    _ ≤ ∏ layer : AtomLayer data.layers.bounds,
        volume (projectedBlockClockDomain data.layers tau (data.layers.atomsAt layer) omitted) :=
      volume_projectedDomain_le_block_product data.layers tau Finset.univ
        data.layers.atomsAt partition disjoint omitted
    _ = _ := by
      apply Finset.prod_congr rfl
      intro layer _
      exact volume_projectedBlockClockDomain_eq_layerCut data h layer tau omitted

end

end Boltzmann.Molecule.ActualLayerProjectedClockProduct
