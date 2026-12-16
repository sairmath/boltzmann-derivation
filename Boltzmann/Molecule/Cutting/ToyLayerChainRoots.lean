module

public import Boltzmann.Molecule.Cutting.ToyLayerChainFixture
public import Boltzmann.Molecule.Definition320

/-!
# Exact original root clauses for the layer-route diagnostic family

These are the existing Definition 3.20 clauses on the original atom, edge,
and line carriers. They add neither an atom to a through-root line nor a
geometric phase-space certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

abbrev moleculeData (n : ℕ) : MoleculeData where
  incidence := raw n
  layers := layers n
  links := ⟨fun link => Fin.elim0 link.val⟩

theorem wellFormed (n : ℕ) (hn : 0 < n) : (moleculeData n).WellFormed :=
  ⟨linePathWellFormed n hn, twoTop n, twoBottom n, parentAcyclic n,
    layerWellFormed n, ⟨fun first => Fin.elim0 first.val,
      fun link => Fin.elim0 link.val, fun link => Fin.elim0 link.val⟩⟩

theorem atom_on_spine (n : ℕ) (atom : (raw n).Atom) (ha : atom.val.val < 2 * n) :
    (raw n).AtomOnLine atom ⟨⟨0, by dsimp [raw]; omega⟩⟩ := by
  refine ⟨⟨⟨4 * atom.val.val, by dsimp [raw]; omega⟩⟩, ?_, ?_⟩
  · apply Identity.equivFin.injective
    apply Fin.ext
    simp [raw]
  · simp only [raw]
    split_ifs <;> simp_all <;> omega

theorem lower_on_side (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).AtomOnLine ⟨⟨i, by dsimp [raw]; omega⟩⟩
      ⟨⟨i + 1, by dsimp [raw]; omega⟩⟩ := by
  obtain ⟨p, hpa, _, hpe⟩ := (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mp (side_lower_bottom_at n hi)
  refine ⟨p, hpa, ?_⟩
  rw [hpe]
  simp only [raw]
  split_ifs <;> simp_all <;> omega

theorem upper_on_side (n : ℕ) {i : ℕ} (hi : i < n) :
    (raw n).AtomOnLine ⟨⟨n + i, by dsimp [raw]; omega⟩⟩
      ⟨⟨i + 1, by dsimp [raw]; omega⟩⟩ := by
  obtain ⟨p, hpa, _, hpe⟩ := (raw n).edgeAtAtomOnSide_iff _ _ _ |>.mp (side_upper_top_at n hi)
  refine ⟨p, hpa, ?_⟩
  rw [hpe]
  simp only [raw]
  split_ifs <;> simp_all <;> omega

theorem bad_on_bad (n : ℕ) {j : ℕ} (hj : j < 2) :
    (raw n).AtomOnLine ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩
      ⟨⟨n + 1 + j, by dsimp [raw]; omega⟩⟩ := by
  refine ⟨⟨⟨8 * n + j, by dsimp [raw]; omega⟩⟩, ?_, ?_⟩
  · apply Identity.equivFin.injective
    apply Fin.ext
    change (8 * n + j) / 4 = 2 * n
    omega
  · dsimp only [raw]
    split_ifs <;> simp_all <;> omega

theorem cross_bottom (n : ℕ) : (layers n).linesCrossingAt bounds.bottom = Finset.univ := by
  ext line
  simp only [LayerData.mem_linesCrossingAt, Finset.mem_univ, iff_true]
  constructor
  · exact le_rfl
  · change (if _ then FinishLayer.physical bounds.top else .rootSentinel).StrictlyAfter bounds.bottom
    split_ifs <;> trivial

theorem cross_top_iff (n : ℕ) (line : (raw n).Line) :
    line ∈ (layers n).linesCrossingAt bounds.top ↔ line.val.val = 0 ∨ n < line.val.val := by
  simp only [LayerData.mem_linesCrossingAt, LayerData.LineCrossesAt, layers]
  change 1 ≤ 2 ∧ (if _ then FinishLayer.physical bounds.top else .rootSentinel).StrictlyAfter bounds.top ↔ _
  split_ifs with hs
  · change (1 ≤ 2 ∧ 2 < 2) ↔ line.val.val = 0 ∨ n < line.val.val
    constructor
    · rintro ⟨_, h⟩
      omega
    · intro h
      omega
  · change (1 ≤ 2 ∧ True) ↔ line.val.val = 0 ∨ n < line.val.val
    constructor
    · intro _
      omega
    · intro _
      exact ⟨by omega, trivial⟩

theorem regular_lower_mem (n : ℕ) {i : ℕ} (hi : i < n) :
    (⟨⟨i, by dsimp [raw]; omega⟩⟩ : (raw n).Atom) ∈ (layers n).atomsAt bounds.bottom := by
  rw [LayerData.mem_atomsAt]
  dsimp only [layers]
  rw [ite_eq_left (.inl hi)]

theorem regular_upper_mem (n : ℕ) {i : ℕ} (hi : i < n) :
    (⟨⟨n + i, by dsimp [raw]; omega⟩⟩ : (raw n).Atom) ∈ (layers n).atomsAt bounds.top := by
  rw [LayerData.mem_atomsAt]
  dsimp only [layers]
  rw [ite_eq_right (by omega)]

theorem bad_mem (n : ℕ) :
    (⟨⟨2 * n, by dsimp [raw]; omega⟩⟩ : (raw n).Atom) ∈ (layers n).atomsAt bounds.bottom := by
  rw [LayerData.mem_atomsAt]
  simp [layers]

theorem bottom_connection (n : ℕ) (hn : 0 < n) (line : (raw n).Line) :
    ∃ other : (raw n).Line, other ≠ line ∧ ∃ atom ∈ (layers n).atomsAt bounds.bottom,
      (raw n).AtomOnLine atom line ∧ (raw n).AtomOnLine atom other := by
  by_cases hzero : line.val.val = 0
  · have heq : line = ⟨⟨0, by dsimp [raw]; omega⟩⟩ := Identity.equivFin.injective (Fin.ext hzero)
    rw [heq]
    refine ⟨⟨⟨1, by dsimp [raw]; omega⟩⟩, by simp, _, regular_lower_mem n hn, atom_on_spine n _ (by dsimp; omega), ?_⟩
    exact lower_on_side n hn
  · by_cases hside : line.val.val ≤ n
    · let i := line.val.val - 1
      have hi : i < n := by dsimp [i]; omega
      have heq : line = ⟨⟨i + 1, by dsimp [raw]; omega⟩⟩ := by
        apply Identity.equivFin.injective
        apply Fin.ext
        change line.val.val = i + 1
        dsimp [i]
        omega
      rw [heq]
      refine ⟨⟨⟨0, by dsimp [raw]; omega⟩⟩, by simp, _, regular_lower_mem n hi,
        lower_on_side n hi, atom_on_spine n _ (by dsimp; omega)⟩
    · let j := line.val.val - (n + 1)
      have hj : j < 2 := by have h := line.val.isLt; change line.val.val < n + 3 at h; dsimp [j]; omega
      have heq : line = ⟨⟨n + 1 + j, by dsimp [raw]; omega⟩⟩ := by
        apply Identity.equivFin.injective
        apply Fin.ext
        change line.val.val = n + 1 + j
        dsimp [j]
        omega
      rw [heq]
      refine ⟨⟨⟨n + 1 + (1 - j), by dsimp [raw]; omega⟩⟩, ?_, _, bad_mem n,
        bad_on_bad n hj, bad_on_bad n (by omega)⟩
      intro he
      have hv := congrArg (fun l : (raw n).Line => l.val.val) he
      dsimp at hv
      omega

theorem layer_cases (layer : AtomLayer bounds) : layer = bounds.bottom ∨ layer = bounds.top := by
  have hlo := layer.lower_le
  have hhi := layer.le_upper
  change 1 ≤ layer.val at hlo
  change layer.val ≤ 2 at hhi
  have hv : layer.val = 1 ∨ layer.val = 2 := by omega
  exact hv.imp Subtype.ext Subtype.ext

theorem root_crosses (n : ℕ) (line : (raw n).Line)
    (hline : line.val.val = 0 ∨ n < line.val.val) (layer : AtomLayer bounds) :
    line ∈ (layers n).linesCrossingAt layer := by
  rcases layer_cases layer with rfl | rfl
  · rw [cross_bottom]
    exact Finset.mem_univ _
  · exact (cross_top_iff n line).mpr hline

theorem clauseB (n : ℕ) (hn : 0 < n) (layer : AtomLayer bounds) :
    (moleculeData n).Definition320ClauseBAt (wellFormed n hn) layer := by
  constructor
  · intro line _
    by_cases hc : line ∈ (layers n).linesCrossingAt layer
    · exact .inr hc
    · have ht : layer = bounds.top := by
        rcases layer_cases layer with hb | ht
        · rw [hb, cross_bottom] at hc
          exact False.elim (hc (Finset.mem_univ _))
        · exact ht
      subst layer
      have hside : 1 ≤ line.val.val ∧ line.val.val ≤ n := by
        rw [cross_top_iff] at hc
        omega
      let i := line.val.val - 1
      have hi : i < n := by dsimp [i]; omega
      have heq : line = ⟨⟨i + 1, by dsimp [raw]; omega⟩⟩ := by
        apply Identity.equivFin.injective
        apply Fin.ext
        change line.val.val = i + 1
        dsimp [i]
        omega
      left
      refine ⟨⟨⟨0, by dsimp [raw]; omega⟩⟩, root_crosses n _ (.inl rfl) _,
        _, _, regular_upper_mem n hi, regular_upper_mem n hi, ?_,
        atom_on_spine n _ (by dsimp; omega), Relation.EqvGen.refl _⟩
      rw [heq]
      exact upper_on_side n hi
  · intro component
    let atom := Quotient.out component
    by_cases ha : atom.1.val.val < 2 * n
    · exact ⟨⟨⟨0, by dsimp [raw]; omega⟩⟩, root_crosses n _ (.inl rfl) _, atom.1,
        ⟨atom.2, Quotient.out_eq component⟩, atom_on_spine n _ ha⟩
    · have heq : atom.1 = (⟨⟨2 * n, by dsimp [raw]; omega⟩⟩ : (raw n).Atom) := by
        apply Identity.equivFin.injective
        apply Fin.ext
        have hb := atom.1.val.isLt
        change atom.1.val.val < 2 * n + 1 at hb
        change atom.1.val.val = 2 * n
        omega
      refine ⟨⟨⟨n + 1 + 0, by dsimp [raw]; omega⟩⟩, root_crosses n _ (.inr (by dsimp; omega)) _,
        atom.1, ⟨atom.2, Quotient.out_eq component⟩, ?_⟩
      rw [heq]
      exact bad_on_bad n (by omega)

theorem clauseD (n : ℕ) (hn : 0 < n) (layer : AtomLayer bounds) :
    (moleculeData n).Definition320ClauseDAt (wellFormed n hn) layer := by
  unfold MoleculeData.Definition320ClauseDAt
  split_ifs with hb
  · intro line _
    obtain ⟨other, hne, atom, ha, hl, ho⟩ := bottom_connection n hn line
    exact .inl ⟨other, (cross_bottom n).symm ▸ Finset.mem_univ _, hne,
      atom, atom, ha, ha, hl, ho, Relation.EqvGen.refl _⟩
  · refine ⟨bounds.bottom, ?_, ?_⟩
    · rcases layer_cases layer with ht | ht
      · exact False.elim (hb ht)
      · rw [ht]
        rfl
    · intro line _
      exact .inr (.inr ((cross_bottom n).symm ▸ Finset.mem_univ _))

theorem connection_atoms (n : ℕ) :
    (layers n).toyConnectionAtoms bounds.bottom bounds.top = (layers n).atomsAt bounds.bottom := by
  ext atom
  simp only [LayerData.mem_toyConnectionAtoms, LayerData.mem_atomsAt, layers]
  split_ifs
  · simp [bounds, LayerBounds.bottom, LayerBounds.top]
  · simp only [bounds, LayerBounds.bottom, LayerBounds.top]
    constructor
    · omega
    · intro heq
      have hv := congrArg (fun l : AtomLayer bounds => l.val) heq
      change 2 = 1 at hv
      omega

theorem connected_crossings (n : ℕ) (hn : 0 < n) :
    (layers n).toyConnectedCrossings (orientation n)
      ((layers n).toyConnectionAtoms bounds.bottom bounds.top)
      ((layers n).linesCrossingAt bounds.bottom) = Finset.univ := by
  ext line
  simp only [LayerData.mem_toyConnectedCrossings, Finset.mem_univ, iff_true]
  refine ⟨(cross_bottom n).symm ▸ Finset.mem_univ _, ?_⟩
  obtain ⟨other, hne, atom, ha, hl, ho⟩ := bottom_connection n hn line
  rw [connection_atoms]
  let component := ((raw n).inducedBondMultigraph (orientation n)
    ((layers n).atomsAt bounds.bottom)).componentOf ⟨atom, ha⟩
  exact ⟨component, ⟨⟨atom, ha⟩, rfl, hl⟩, .inl
    ⟨other, (cross_bottom n).symm ▸ Finset.mem_univ _, hne, ⟨atom, ha⟩, rfl, ho⟩⟩

theorem connection_count (n : ℕ) (hn : 0 < n) :
    (layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top bounds.bottom = n + 3 := by
  rw [LayerData.toyConnectionCount, connected_crossings n hn, Finset.card_univ]
  exact Identity.card

theorem crossing_count_bottom (n : ℕ) :
    (layers n).toyCrossingCount bounds.bottom = n + 3 := by
  rw [LayerData.toyCrossingCount, cross_bottom, Finset.card_univ]
  exact Identity.card

theorem cross_top (n : ℕ) : (layers n).linesCrossingAt bounds.top =
    {⟨⟨0, by dsimp [raw]; omega⟩⟩, ⟨⟨n + 1, by dsimp [raw]; omega⟩⟩,
      ⟨⟨n + 2, by dsimp [raw]; omega⟩⟩} := by
  ext line
  rcases line with ⟨⟨l, hl⟩⟩
  change l < n + 3 at hl
  simp only [cross_top_iff, Finset.mem_insert, Finset.mem_singleton,
    Identity.mk.injEq, Fin.mk.injEq]
  omega

theorem crossing_count_top (n : ℕ) : (layers n).toyCrossingCount bounds.top = 3 := by
  rw [LayerData.toyCrossingCount, cross_top]
  simp [Identity.mk.injEq, Fin.mk.injEq]

theorem middle_empty (n : ℕ) :
    (layers n).toyMiddleAtoms bounds.bottom bounds.top = ∅ := by
  ext atom
  simp only [LayerData.mem_toyMiddleAtoms, Finset.notMem_empty, iff_false, layers]
  split_ifs <;> simp [bounds, LayerBounds.bottom, LayerBounds.top]

theorem no_exceptional (n : ℕ) :
    (layers n).toyExceptionalComponents (orientation n)
      ((layers n).toyMiddleAtoms bounds.bottom bounds.top)
      ((layers n).linesCrossingAt bounds.bottom) = ∅ := by
  rw [middle_empty]
  apply Finset.eq_empty_of_forall_notMem
  intro component _
  exact Finset.notMem_empty _ (Quotient.out component).2

end
end Boltzmann.Molecule.ToyLayerChainFixture
