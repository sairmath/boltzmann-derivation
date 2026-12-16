module

public import Boltzmann.Molecule.Cutting.ToyLayerChainRootWitness
public import Boltzmann.Molecule.Cutting.ToyLayerEntryPaths
public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycleGraph
public import Boltzmann.Molecule.Cutting.ToyLayerEntryCycleOutside

/-!
# Actual top-prefix cycle and root alternatives in the finite chain fixture

The main root meets a cycle closed by the original side-0 bond. Deleting
that bond leaves its endpoints connected along the original spine line.
The two isolated top roots meet each other at their original lower atom.

These are pointwise statements for the existing finite diagnostic family.
They do not prove Proposition 10.4 for general molecules or assert a physical
trajectory or good-support realization of this family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

private theorem selected_top_mem (n : ℕ) (atom : (raw n).Atom) :
    atom ∈ (layers n).toySelectedAtoms bounds.bottom bounds.top := by
  apply (layers n).mem_toySelectedAtoms _ _ _ |>.mpr
  exact ⟨((layers n).atomLayer atom).lower_le, ((layers n).atomLayer atom).le_upper⟩

private theorem selected_bottom_eq (n : ℕ) :
    (layers n).toySelectedAtoms bounds.bottom bounds.bottom =
      (layers n).atomsAt bounds.bottom := by
  ext atom
  rw [LayerData.mem_toySelectedAtoms, LayerData.mem_atomsAt]
  constructor
  · intro h
    exact Subtype.ext (le_antisymm h.2 h.1)
  · intro h
    rw [h]
    exact ⟨le_rfl, le_rfl⟩

/-- The original spine root meets the actual component containing the
cycle closed by side-0, whose edge identity is `2*n+2`. The component rank
comes from the surviving original spine path after deleting that exact edge. -/
theorem main_root_top_cycle_component (n : ℕ) (hn : 2 ≤ n) :
    ∃ component : ((raw n).inducedBondMultigraph (orientation n)
      ((layers n).toySelectedAtoms bounds.bottom bounds.top)).Component,
      (layers n).LineMeetsToyComponent (orientation n)
        ((layers n).toySelectedAtoms bounds.bottom bounds.top) component
        ⟨⟨0, by dsimp [raw]; omega⟩⟩ ∧
      0 < (((raw n).inducedBondMultigraph (orientation n)
        ((layers n).toySelectedAtoms bounds.bottom bounds.top)).componentSubgraph
          component).circuitRank := by
  classical
  have hnpos : 0 < n := by omega
  let A := (layers n).toySelectedAtoms bounds.bottom bounds.top
  let G := (raw n).inducedBondMultigraph (orientation n) A
  let root : (raw n).Line := ⟨⟨0, by dsimp [raw]; omega⟩⟩
  let side0 := crossSide n ⟨0, hnpos⟩
  let removed : (raw n).BondIn (orientation n) A :=
    ⟨side0, ((raw n).mem_bondsWithin (orientation n) A side0).mpr
      ⟨selected_top_mem n _, selected_top_mem n _⟩⟩
  let parent : (raw n).AtomIn A :=
    ⟨(orientation n).parentAtom side0, selected_top_mem n _⟩
  let child : (raw n).AtomIn A :=
    ⟨(orientation n).childAtom side0, selected_top_mem n _⟩
  have via : (raw n).ParentVia side0.1
      ⟨⟨n, by dsimp [raw]; omega⟩⟩ ⟨⟨0, by dsimp [raw]; omega⟩⟩ := by
    simpa only [side0, crossSide, Nat.mul_zero, Nat.add_zero] using
      side_parentVia n (i := 0) hnpos
  have hp : ((orientation n).parentAtom side0).val.val = n := by
    exact congrArg (fun atom : (raw n).Atom => atom.val.val)
      ((orientation n).eq_parentAtom_of_parentVia via).symm
  have hc : ((orientation n).childAtom side0).val.val = 0 := by
    exact congrArg (fun atom : (raw n).Atom => atom.val.val)
      ((orientation n).eq_childAtom_of_parentVia via).symm
  have hparent : (raw n).AtomOnLine parent.1 root :=
    atom_on_spine n _ (by dsimp only [parent]; omega)
  have hchild : (raw n).AtomOnLine child.1 root :=
    atom_on_spine n _ (by dsimp only [child]; omega)
  have hsideOwner : ((raw n).lineOfEdge side0.1).val.val = 1 := by
    have hlow : ¬ 2 * n + 2 ≤ 2 * n := by omega
    have hhigh : 2 * n + 2 < 5 * n + 1 := by omega
    have hsub : 2 * n + 2 - (2 * n + 1) = 1 := by omega
    simp [side0, crossSide, raw, hlow, hhigh, hsub]
  have hkept : ∀ bond : (raw n).BondIn (orientation n) A,
      (raw n).lineOfEdge bond.1.1 = root → bond ∈ Finset.univ.erase removed := by
    intro bond howner
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hvalue := congrArg (fun line : (raw n).Line => line.val.val) howner
    rw [heq] at hvalue
    change ((raw n).lineOfEdge side0.1).val.val = 0 at hvalue
    omega
  have hpath : (G.edgeSubgraph (Finset.univ.erase removed)).SameComponent parent child :=
    (layers n).toy_sameLine_kept_connected_of_layer_convex
      (layerWellFormed n) (linePathWellFormed n hnpos) (orientation n) A
      (fun _ _ middle _ _ _ _ => selected_top_mem n middle)
      root (Finset.univ.erase removed) hkept parent child hparent hchild
  exact ⟨G.componentOf parent, ⟨parent, rfl, hparent⟩,
    G.toy_component_circuitRank_pos_of_erase_connected removed parent child rfl hpath⟩

private theorem line_cycle_of_component_pos {M : RawIncidence} (data : LayerData M)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {component : (M.inducedBondMultigraph orientation A).Component} {line : M.Line}
    (hmeets : data.LineMeetsToyComponent orientation A component line)
    (hpos : 0 < ((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank) :
    M.LineConnectedToCycleWithin orientation A line := by
  obtain ⟨anchor, hanchor, hline⟩ := hmeets
  refine ⟨anchor, hline, ?_⟩
  let D := M.connectedComponentAtomsAt A anchor
  change 0 < M.recollisionNumber orientation D
  by_contra hnot
  have hzero : M.recollisionNumber orientation D = 0 :=
    le_antisymm (le_of_not_gt hnot) (M.recollisionNumber_nonneg orientation D)
  have hforest : (M.inducedBondMultigraph orientation D).IsForest := by
    apply (M.inducedBondMultigraph orientation D).circuitRank_eq_zero_iff_isForest.mp
    rw [M.inducedBondMultigraph_circuitRank_eq_recollisionNumber, hzero]
  have hcomponentForest := M.toy_component_forest_of_atoms_in_forest orientation A D
    hforest component (by
      intro atom hatom
      apply (M.mem_connectedComponentAtomsAt A anchor atom.1).mpr
      exact ⟨atom.2, (M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mp
        (((M.inducedBondMultigraph orientation A).componentOf_eq_iff _ _).mp
          (hanchor.trans hatom.symm))⟩)
  have hcomponentZero :=
    ((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank_eq_zero_iff_isForest.mpr
      hcomponentForest
  omega

/-- The main original top root satisfies the existing Definition 3.19
cycle-connection predicate on the exact closed prefix `[1,2]`. -/
theorem main_root_top_cycle (n : ℕ) (hn : 2 ≤ n) :
    (raw n).LineConnectedToCycleWithin (orientation n)
      ((layers n).toySelectedAtoms bounds.bottom bounds.top)
      ⟨⟨0, by dsimp [raw]; omega⟩⟩ := by
  obtain ⟨component, hmeets, hpos⟩ := main_root_top_cycle_component n hn
  exact line_cycle_of_component_pos (layers n) (orientation n) _ hmeets hpos

/-- Every actual root of every physical layer in this finite fixture either
meets a different root of that same layer through its closed lower prefix,
or meets a cycle there. The isolated roots use their common original atom;
the main top root uses its original side-0/spine cycle. -/
theorem root_prefix_alternative (n : ℕ) (hn : 2 ≤ n)
    (layer : AtomLayer bounds) (line : (raw n).Line)
    (hroot : line ∈ (layers n).linesCrossingAt layer) :
    (∃ other ∈ (layers n).linesCrossingAt layer, other ≠ line ∧
      (raw n).LinesConnectedVia ((layers n).toySelectedAtoms bounds.bottom layer) line other) ∨
    (raw n).LineConnectedToCycleWithin (orientation n)
      ((layers n).toySelectedAtoms bounds.bottom layer) line := by
  have hnpos : 0 < n := by omega
  rcases layer_cases layer with rfl | rfl
  · obtain ⟨other, hne, atom, hatom, hline, hother⟩ := bottom_connection n hnpos line
    left
    refine ⟨other, ?_, hne, ?_⟩
    · rw [cross_bottom]
      exact Finset.mem_univ _
    · rw [selected_bottom_eq]
      exact ⟨atom, atom, hatom, hatom, hline, hother, Relation.EqvGen.refl _⟩
  · rcases (cross_top_iff n line).mp hroot with hzero | hlarge
    · have heq : line = ⟨⟨0, by dsimp [raw]; omega⟩⟩ :=
        Identity.equivFin.injective (Fin.ext hzero)
      exact Or.inr (heq.symm ▸ main_root_top_cycle n hn)
    · let j := line.val.val - (n + 1)
      have hj : j < 2 := by
        have hlt := line.val.isLt
        change line.val.val < n + 3 at hlt
        dsimp only [j]
        omega
      have heq : line = ⟨⟨n + 1 + j, by dsimp [raw]; omega⟩⟩ := by
        apply Identity.equivFin.injective
        apply Fin.ext
        change line.val.val = n + 1 + j
        dsimp only [j]
        omega
      rw [heq]
      let other : (raw n).Line := ⟨⟨n + 1 + (1 - j), by dsimp [raw]; omega⟩⟩
      have hotherRoot : other ∈ (layers n).linesCrossingAt bounds.top :=
        (cross_top_iff n other).mpr (Or.inr (by dsimp only [other]; omega))
      have hne : other ≠ ⟨⟨n + 1 + j, by dsimp [raw]; omega⟩⟩ := by
        intro he
        have hv := congrArg (fun line : (raw n).Line => line.val.val) he
        dsimp only [other] at hv
        omega
      exact Or.inl ⟨other, hotherRoot, hne,
        ⟨⟨⟨2 * n, by dsimp [raw]; omega⟩⟩, ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩,
          selected_top_mem n _, selected_top_mem n _, bad_on_bad n hj,
          bad_on_bad n (by omega : 1 - j < 2), Relation.EqvGen.refl _⟩⟩

end
end Boltzmann.Molecule.ToyLayerChainFixture
