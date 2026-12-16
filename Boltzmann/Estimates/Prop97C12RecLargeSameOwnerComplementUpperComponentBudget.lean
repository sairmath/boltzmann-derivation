module

public import Boltzmann.Estimates.Prop97ActualRecLargeTailComponentBudget
public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerComplementGeometry

@[expose] public section

/- SOURCE-only fragment. The accepted public inventory exporter is its sole
additional declaration dependency; no Lean validation is claimed here.
The custom-context readbacks below are literal constructor equalities, supplied
by the completion fragment with rfl. They are not inventory or U-budget inputs. -/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section

/-- The actual whole-survivor inventory pays the same custom context whose
bottom inventory is empty and whose strictly upper fields are unchanged. -/
private theorem same_owner_complement_upper_inventory_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L parameters.recollisionCap K indices) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let region := q1213_actual_survivors_ascent_region N.data N.wellFormed R
      parameters.recollisionCap actual.empty actual.ordered
    let standard := q1213ActualAscentContext N.data R parameters.recollisionCap R.survivors
      N.data.layers.bounds.bottom N.data.layers.bounds.top 0 actual.cap region
    ∀ (custom : N.data.incidence.ascContext),
      custom.lo = (AtomLayer.cast trace.bounds_eq one).val →
      custom.hi = N.data.layers.bounds.top.val →
      (∀ k, custom.posThin k =
        if k = (AtomLayer.cast trace.bounds_eq one).val then ∅ else standard.posThin k) →
      (∀ k, custom.lineExc k =
        if k = (AtomLayer.cast trace.bounds_eq one).val then ∅ else standard.lineExc k) →
      (∑ k ∈ Finset.Icc custom.lo custom.hi,
        ((custom.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (custom.posThin k))) ≤
        2 * trace.stepCount + 2 * ((parameters.recollisionCap + 1) *
          (∑ layer : AtomLayer N.data.layers.bounds,
            if one.val < layer.val then
              layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0)) := by
  classical
  intro R region standard custom lo_read hi_read pos_read line_read
  have standardPaid := q97_actual_recLarge_upper_ascent_inventory (parameters := parameters) M N clauseB forests
    trace one L K indices actual R.survivors N.data.layers.bounds.bottom
      N.data.layers.bounds.top 0 region
  change (∑ k ∈ Finset.Icc standard.lo standard.hi,
    ((standard.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (standard.posThin k))) ≤ _
    at standardPaid
  have interval_subset : Finset.Icc custom.lo custom.hi ⊆
      Finset.Icc standard.lo standard.hi := by
    intro k member
    have bounds := Finset.mem_Icc.mp member
    rw [lo_read, hi_read] at bounds
    apply Finset.mem_Icc.mpr
    change N.data.layers.bounds.bottom.val ≤ k ∧ k ≤ N.data.layers.bounds.top.val
    exact ⟨(AtomLayer.lower_le (AtomLayer.cast trace.bounds_eq one)).trans bounds.1, bounds.2⟩
  have layerwise : ∀ k ∈ Finset.Icc custom.lo custom.hi,
      (custom.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (custom.posThin k) ≤
      (standard.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (standard.posThin k) := by
    intro k _
    by_cases bottom : k = (AtomLayer.cast trace.bounds_eq one).val
    · simpa only [pos_read k, line_read k, ite_eq_left bottom, Finset.card_empty,
        N.data.incidence.lemma127_bondComponentNumber_empty, Nat.mul_zero, Nat.zero_add] using
        (Nat.zero_le ((standard.lineExc k).card +
          2 * N.data.incidence.bondComponentNumber (standard.posThin k)))
    · simpa only [pos_read k, line_read k, ite_eq_right bottom] using
        (le_rfl : (standard.lineExc k).card +
          2 * N.data.incidence.bondComponentNumber (standard.posThin k) ≤
          (standard.lineExc k).card +
            2 * N.data.incidence.bondComponentNumber (standard.posThin k))
  calc
    (∑ k ∈ Finset.Icc custom.lo custom.hi,
      ((custom.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (custom.posThin k))) ≤
        ∑ k ∈ Finset.Icc custom.lo custom.hi,
          ((standard.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (standard.posThin k)) :=
      Finset.sum_le_sum layerwise
    _ ≤ ∑ k ∈ Finset.Icc standard.lo standard.hi,
        ((standard.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (standard.posThin k)) :=
      Finset.sum_le_sum_of_subset_of_nonneg interval_subset (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := standardPaid

end
end Boltzmann.HardSphere

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section

private theorem same_owner_source_ascent_clauses
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    (source : InitialGainMolecule) (member : QualifiedMember parameters family source) :
    (∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer) ∧
      (∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
        source.molecule.wellFormed layer) := by
  have bounded := member.1
  cases family with
  | regular => exact ⟨bounded.2.2.2.2.1, bounded.2.2.2.2.2.1.1⟩
  | error => exact ⟨bounded.1.2.2.2.2.2.1, bounded.1.2.2.2.2.2.2.1.1⟩

private def same_owner_layer_equiv {M N : MoleculeData} (trace : ODeletionPrefix M N) :
    AtomLayer M.layers.bounds ≃ AtomLayer N.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem same_owner_original_upper_rank
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (one : AtomLayer M.data.layers.bounds) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      if one.val < layer.val then
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0) =
      ∑ layer ∈ (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).filter
        (fun layer => one.val < layer.val),
          layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer := by
  classical
  calc
    _ = ∑ layer : AtomLayer M.data.layers.bounds,
        if one.val < layer.val then
          layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer else 0 := by
      symm
      apply Fintype.sum_equiv (same_owner_layer_equiv trace)
      intro layer
      simp only [same_owner_layer_equiv, Equiv.coe_fn_mk, AtomLayer.val_cast]
      by_cases above : one.val < layer.val
      · simp only [ite_eq_left above]
        exact (q1213_actual_prefix_layer_recollisions_eq M N trace layer (forests layer)).symm
      · simp only [ite_eq_right above]
    _ = _ := by simp only [Finset.sum_filter]

/-- The same budget from the source facts it reads: Clause B and the cluster
forests of every layer. -/
theorem c12_recLarge_same_owner_complement_upper_component_budget_of_facts
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      L parameters.recollisionCap K indices) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds :=
      ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot bot
    let Y := M.p1211MarkedUnion A X
    let D := R.atomsThinIio bot
    let U := (Finset.univ \ Y) \ D
    M.bondComponentNumber U ≤
      source.molecule.data.layers.rootLineNumber + 2 * trace.stepCount +
        2 * ((parameters.recollisionCap + 1) *
          ∑ layer ∈ (Finset.univ : Finset
            (AtomLayer source.molecule.data.layers.bounds)).filter
              (fun layer => one.val < layer.val),
            layerSelectionLayerRecollisions source.molecule.data.layers
              source.molecule.wellFormed.bondOrientation layer) := by
  classical
  intro M R bot X A Y D U
  let t : AtomLayer N.data.layers.bounds := AtomLayer.cast trace.bounds_eq one
  let B : Finset M.Atom := A \ Y
  have geometry := c12_recLarge_same_owner_complement_geometry_of_clauseB
    source N trace one (clauseB one) L K indices actual
  obtain ⟨_physical, _zeroAt, _lower, upper, _markedSubset, _markedClosed,
    _complementClosed, roots, _convex, uniqueness⟩ := geometry
  change U = N.data.layers.atomsIoi t.val ∪ B at upper
  change M.b1213Remark105 U at uniqueness

  let region := q1213_actual_survivors_ascent_region N.data N.wellFormed R
    parameters.recollisionCap actual.empty actual.ordered
  let Cstd := q1213ActualAscentContext N.data R parameters.recollisionCap
    R.survivors N.data.layers.bounds.bottom N.data.layers.bounds.top 0
    actual.cap region

  -- Read a physical layer from an existing standard-ascent atom membership.
  -- This is a field reader, not a new Clause Six/Seven or inventory proof.
  have standardLayer (k : ℕ) (low : Cstd.lo ≤ k) (high : k ≤ Cstd.hi)
      (atom : M.Atom) (occurs : atom ∈ Cstd.zeroThin k ∨ atom ∈ Cstd.posThin k) :
      (N.data.layers.atomLayer atom).val = k := by
    have value := ascLayerOf_val N.data.layers.bounds.bottom
      (ascMemIcc N.data.layers.bounds.bottom N.data.layers.bounds.top low high)
    have floor : pabFloorIndex N.data.layers.bounds.bottom.val 0 k = 0 := by
      simp only [pabFloorIndex, ite_self]
    have fiberLayer (index : ℕ)
        (thin : atom ∈ R.atomsAtThin
          ⟨ascLayerOf N.data.layers N.data.layers.bounds.bottom k, index⟩) :
        (N.data.layers.atomLayer atom).val = k := by
      have thinEq := ((R.mem_atomsAtThin
        ⟨ascLayerOf N.data.layers N.data.layers.bounds.bottom k, index⟩ atom).mp thin).2
      exact (congrArg (fun q : ThinLayer N.data.layers.bounds => q.layer.val) thinEq).trans value
    rcases occurs with zero | positive
    · change atom ∈ (if pabFloorIndex N.data.layers.bounds.bottom.val 0 k = 0 then
        q1213RootedZeroAtoms N.data R
          (ascLayerOf N.data.layers N.data.layers.bounds.bottom k) else ∅) at zero
      rw [ite_eq_left floor] at zero
      exact fiberLayer 0 (q1213_rooted_zero_atoms_subset N.data R _ zero)
    · change atom ∈
        ((Finset.Icc (max (pabFloorIndex N.data.layers.bounds.bottom.val 0 k) 1)
          (parameters.recollisionCap + 1)).biUnion fun index =>
            R.atomsAtThin ⟨ascLayerOf N.data.layers N.data.layers.bounds.bottom k, index⟩) ∪
        (if pabFloorIndex N.data.layers.bounds.bottom.val 0 k = 0 then
          q1213UnrootedZeroAtoms N.data R
            (ascLayerOf N.data.layers N.data.layers.bounds.bottom k) else ∅) at positive
      rcases Finset.mem_union.mp positive with positive | unrooted
      · obtain ⟨index, _range, thin⟩ := Finset.mem_biUnion.mp positive
        exact fiberLayer index thin
      · rw [ite_eq_left floor] at unrooted
        exact fiberLayer 0 (q1213_unrooted_zero_atoms_subset N.data R _ unrooted)

  have aboveStandard {k : ℕ} (above : t.val ≤ k) : Cstd.lo ≤ k :=
    (AtomLayer.lower_le t).trans above
  have bottomSubset : B ⊆ U := by
    intro atom inBottom
    rw [upper]
    exact Finset.mem_union.mpr (Or.inr inBottom)
  have upperSubset (k : ℕ) (strict : t.val < k) (high : k ≤ Cstd.hi)
      (atom : M.Atom) (occurs : atom ∈ Cstd.zeroThin k ∨ atom ∈ Cstd.posThin k) :
      atom ∈ U := by
    have value := standardLayer k (aboveStandard (le_of_lt strict)) high atom occurs
    rw [upper]
    apply Finset.mem_union.mpr
    apply Or.inl
    apply (N.data.layers.mem_atomsIoi t.val atom).mpr
    rw [value]
    exact strict

  have bottomLayer : ascLayerOf N.data.layers N.data.layers.bounds.bottom t.val = t :=
    Subtype.ext (ascLayerOf_val N.data.layers.bounds.bottom t.property)
  have bottomSix : ∀ component : M.BondComponent B,
      ∃ line ∈ Cstd.rline t.val,
        M.LineIntersectsAtomSet (M.componentOfClass B component) line := by
    intro component
    obtain ⟨root, _originalCrossing, currentCrossing, atom, sameComponent, onLine⟩ :=
      roots component
    refine ⟨trace.lineEquiv root.val, ?_, atom.val, ?_, onLine⟩
    · change trace.lineEquiv root.val ∈ N.data.layers.linesCrossingAt
        (ascLayerOf N.data.layers N.data.layers.bounds.bottom t.val)
      rw [bottomLayer]
      exact currentCrossing
    · rw [← sameComponent]
      exact M.b1213mem_componentOfClass_self B atom

  -- The SAME standard physical-layer fields are retained strictly above t.
  -- In particular this is not a claim that U is a standard full thin interval.
  let C : M.ascContext :=
    { ground := U
      lo := t.val
      hi := Cstd.hi
      lo_le_hi := AtomLayer.le_upper t
      rline := Cstd.rline
      occurs := fun k => if k = t.val then Cstd.rline k else Cstd.occurs k
      zeroThin := fun k => if k = t.val then B else Cstd.zeroThin k
      posThin := fun k => if k = t.val then ∅ else Cstd.posThin k
      lineExc := fun k => if k = t.val then ∅ else Cstd.lineExc k
      remark105 := uniqueness
      zeroThin_subset := by
        intro k above high
        by_cases bottom : k = t.val
        · rw [ite_eq_left bottom]
          exact bottomSubset
        · rw [ite_eq_right bottom]
          intro atom occurs
          have strict : t.val < k := by omega
          exact upperSubset k strict high atom (Or.inl occurs)
      posThin_subset := by
        intro k above high
        by_cases bottom : k = t.val
        · rw [ite_eq_left bottom]
          exact Finset.empty_subset _
        · rw [ite_eq_right bottom]
          intro atom occurs
          have strict : t.val < k := by omega
          exact upperSubset k strict high atom (Or.inr occurs)
      ground_cover := by
        intro atom inGround
        rw [upper] at inGround
        rcases Finset.mem_union.mp inGround with inUpper | inBottom
        · have survivor : atom ∈ R.survivors := by
            apply (R.mem_survivors atom).mpr
            rw [actual.empty]
            exact Finset.notMem_empty _
          obtain ⟨k, low, high, occurs⟩ := Cstd.ground_cover atom survivor
          have value := standardLayer k low high atom occurs
          have strict : t.val < k := by
            rw [← value]
            exact (N.data.layers.mem_atomsIoi t.val atom).mp inUpper
          refine ⟨k, le_of_lt strict, high, ?_⟩
          simpa only [ite_eq_right (ne_of_gt strict)] using occurs
        · refine ⟨t.val, le_rfl, AtomLayer.le_upper t, Or.inl ?_⟩
          rw [ite_eq_left (rfl : t.val = t.val)]
          exact inBottom
      rline_subset_occurs := by
        intro k above high
        have next : k + 1 ≠ t.val := by omega
        simpa only [ite_eq_right next] using
          Cstd.rline_subset_occurs k (aboveStandard above) high
      clauseSix := by
        intro k above high
        by_cases bottom : k = t.val
        · subst k
          rw [ite_eq_left (rfl : t.val = t.val)]
          exact bottomSix
        · rw [ite_eq_right bottom]
          exact Cstd.clauseSix k (aboveStandard above) high
      clauseSeven := by
        intro k above high line occurs notExceptional
        by_cases bottom : k = t.val
        · rw [ite_eq_left bottom] at occurs
          exact Or.inr (Or.inr occurs)
        · rw [ite_eq_right bottom] at occurs notExceptional
          simpa only [ite_eq_right bottom] using
            Cstd.clauseSeven k (aboveStandard above) high line occurs notExceptional }

  have charged := same_owner_complement_upper_inventory_le (parameters := parameters)
    source.molecule N clauseB forests trace one L K indices actual C
      rfl rfl (fun _ => rfl) (fun _ => rfl)
  have bound := (ascComponentNumber_le C).trans (Nat.add_le_add_left charged _)
  have top : C.rline C.hi = N.data.layers.rootLines := by
    change N.data.layers.linesCrossingAt
      (ascLayerOf N.data.layers N.data.layers.bounds.bottom N.data.layers.bounds.top.val) = _
    have same : ascLayerOf N.data.layers N.data.layers.bounds.bottom
        N.data.layers.bounds.top.val = N.data.layers.bounds.top :=
      Subtype.ext (ascLayerOf_val N.data.layers.bounds.bottom N.data.layers.bounds.top.property)
    rw [same, N.data.layers.linesCrossingAt_top_eq_rootLines]
  change N.data.incidence.bondComponentNumber U ≤ _ at bound
  rw [top, q1213_actual_prefix_root_count trace,
    same_owner_original_upper_rank source.molecule N trace forests one] at bound
  simpa only [LayerData.rootLineNumber, Nat.add_assoc] using bound

theorem c12_recLarge_same_owner_complement_upper_component_budget
    {parameters : MoleculeData.Definition320Parameters}
    {family : Family}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (member : QualifiedMember parameters family source)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      L parameters.recollisionCap K indices) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds :=
      ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot bot
    let Y := M.p1211MarkedUnion A X
    let D := R.atomsThinIio bot
    let U := (Finset.univ \ Y) \ D
    M.bondComponentNumber U ≤
      source.molecule.data.layers.rootLineNumber + 2 * trace.stepCount +
        2 * ((parameters.recollisionCap + 1) *
          ∑ layer ∈ (Finset.univ : Finset
            (AtomLayer source.molecule.data.layers.bounds)).filter
              (fun layer => one.val < layer.val),
            layerSelectionLayerRecollisions source.molecule.data.layers
              source.molecule.wellFormed.bondOrientation layer) := by
  obtain ⟨clauseB, forests⟩ := same_owner_source_ascent_clauses source member
  exact c12_recLarge_same_owner_complement_upper_component_budget_of_facts
    source N trace clauseB forests one L K indices actual

end
end Boltzmann.HardSphere.Proposition97Qualified
