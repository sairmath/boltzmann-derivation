module

public import Boltzmann.Estimates.Prop1213OriginalHalfDensity
public import Boltzmann.Estimates.Prop1217OriginalFirstLayerGeometry
public import Boltzmann.Molecule.Cutting.Prop1213SelectedLineCapture

/-!
# Retain actual selected lines in both genuine absent-lower branches

In the first physical layer keep all selected H0 lines: none meets the
strict lower region. Otherwise remove exactly the original connected
exceptions at the lowest thin layer. The actual smallness stopping rule
then supplies half-density, and the retained lines meet only the literal
original Y below the chosen upper layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The actual retained set for the two original absent stopping cases. -/
noncomputable def q1217HalfNoneRetained (upper : q1213OriginalHalfUpper M R gamma K) :
    Finset M.data.incidence.Line :=
  if upper.layerOne.val = 1 then upper.lineSet
  else upper.lineSet \ q1213HalfConnectedLines upper (layerSelectionLowestThin M.data.layers.bounds)

/-- The exact original stopping reason, not an extra small-stop premise,
gives at least rhoThird/2 retained selected lines in either absent branch. -/
theorem q1217_half_none_retained_count {upper : q1213OriginalHalfUpper M R gamma K}
    (sel : q1213OriginalHalfLower upper) (absent : sel.zetaD = none) (five : 2 * K.cFive⁻¹ ≤ 1) :
    (sel.rhoThird : ℝ) / 2 ≤ ((q1217HalfNoneRetained upper).card : ℝ) := by
  have rho : sel.rhoThird = upper.rhoSecond := by
    simp only [q1213OriginalHalfLower.rhoThird, absent]
  rw [rho]
  by_cases first : upper.layerOne.val = 1
  · rw [q1217HalfNoneRetained, ite_eq_left first]
    change (upper.lineSet.card : ℝ) / 2 ≤ (upper.lineSet.card : ℝ)
    have nonnegative : (0 : ℝ) ≤ (upper.lineSet.card : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [q1217HalfNoneRetained, ite_eq_right first]
    have small := ((sel.stopping.mp absent).resolve_left first)
    have subset : q1213HalfConnectedLines upper (layerSelectionLowestThin M.data.layers.bounds) ⊆
        upper.lineSet := Finset.filter_subset _ _
    have count := Finset.card_sdiff_add_card_eq_card subset
    have castCount :
        ((upper.lineSet \ q1213HalfConnectedLines upper (layerSelectionLowestThin M.data.layers.bounds)).card : ℝ) +
          (q1213HalfVStar upper (layerSelectionLowestThin M.data.layers.bounds) : ℝ) =
            (upper.rhoSecond : ℝ) := by exact_mod_cast count
    have scaled := mul_le_mul_of_nonneg_right five (Nat.cast_nonneg upper.rhoSecond : (0 : ℝ) ≤ _)
    linarith only [small, castCount, scaled]

private theorem lowest_region (upper : q1213OriginalHalfUpper M R gamma K) :
    q1213HalfLowerRegion R (layerSelectionLowestThin M.data.layers.bounds) upper.zetaU =
      R.atomsThinIio upper.zetaU := by
  apply Finset.filter_true_of_mem
  intro atom _
  exact layerSelectionLowestThin_le _ _

/-- Every retained line is captured by the unchanged original Y at all
its actual strict-lower atoms. The true first-layer case is proved from
its H0 geometry, without asserting that the whole lower region is empty. -/
theorem q1217_half_none_retained_captured (lower : M.data.layers.bounds.ellLo = 1)
    (upper : q1213OriginalHalfUpper M R gamma K) (p : M.data.incidence.Line)
    (chosen : p ∈ q1217HalfNoneRetained upper) (a : M.data.incidence.Atom)
    (inMiddle : a ∈ R.atomsThinIio upper.zetaU) (onLine : M.data.incidence.AtomOnLine a p) :
    a ∈ proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M upper.boundary)
      upper.lineSet none upper.zetaU := by
  by_cases first : upper.layerOne.val = 1
  · have boundary : upper.boundary = none := by
      apply q1213_boundary_index_injective _ lower
      have adjacent := upper.adjacent
      change q1213BoundaryIndex upper.boundary = 0
      omega
    rw [q1217HalfNoneRetained, ite_eq_left first] at chosen
    change p ∈ q1213BoundaryLineSet M R upper.boundary upper.layerOne upper.thinIndex at chosen
    rw [boundary] at chosen
    exact False.elim (q1217_original_first_selected_no_lower M R lower upper.layerOne first
      upper.thinIndex p chosen ⟨a, inMiddle, onLine⟩)
  · rw [q1217HalfNoneRetained, ite_eq_right first] at chosen
    obtain ⟨selectedLine, absent⟩ := Finset.mem_sdiff.mp chosen
    have noCycle : ¬ M.data.incidence.LineConnectedToCycleWithin M.wellFormed.bondOrientation
        (R.atomsThinIio upper.zetaU) p := by
      intro cycle
      apply absent
      apply Finset.mem_filter.mpr
      refine ⟨selectedLine, Or.inl ?_⟩
      rw [lowest_region]
      exact cycle
    have noOther : ∀ q ∈ q1213BoundaryLines M upper.boundary, q ≠ p →
        ¬ M.data.incidence.LinesConnectedVia (R.atomsThinIio upper.zetaU) p q := by
      intro q crossing different joined
      apply absent
      apply Finset.mem_filter.mpr
      refine ⟨selectedLine, Or.inr ⟨q, crossing, different, ?_⟩⟩
      rw [lowest_region]
      exact joined
    let middle := R.atomsThinIio upper.zetaU
    let c := M.data.incidence.atomBondComponent middle ⟨a, inMiddle⟩
    let component := M.data.incidence.componentOfClass middle c
    have aComp : a ∈ component := (M.data.incidence.mem_componentOfClass middle c a).mpr ⟨inMiddle, rfl⟩
    have selected : proposition1213IsYComponent M.wellFormed.bondOrientation
        (q1213BoundaryLines M upper.boundary) upper.lineSet component := by
      constructor
      · refine ⟨p, selectedLine, ?_⟩
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨Finset.mem_filter.mpr
          ⟨(q1213_boundary_lineSet_subset M R upper.boundary upper.layerOne upper.thinIndex).1 selectedLine,
            ⟨a, aComp, onLine⟩⟩, ?_⟩
        intro q qMember
        obtain ⟨crossing, b, bComp, bLine⟩ := Finset.mem_filter.mp qMember
        by_contra different
        obtain ⟨bMiddle, bClass⟩ := (M.data.incidence.mem_componentOfClass middle c b).mp bComp
        exact noOther q crossing different ⟨a, b, inMiddle, bMiddle, onLine, bLine,
          (M.data.incidence.bondComponentMk_eq_iff middle _ _).mp bClass.symm⟩
      · intro cycle
        apply noCycle
        refine ⟨⟨a, inMiddle⟩, onLine, ?_⟩
        have same : M.data.incidence.connectedComponentAtomsAt middle ⟨a, inMiddle⟩ = component := by
          ext b
          rw [M.data.incidence.mem_connectedComponentAtomsAt, M.data.incidence.mem_componentOfClass]
          constructor
          · rintro ⟨inside, connected⟩
            exact ⟨inside, (M.data.incidence.bondComponentMk_eq_iff middle _ _).mpr
              (Relation.EqvGen.symm _ _ connected)⟩
          · rintro ⟨inside, connected⟩
            exact ⟨inside, Relation.EqvGen.symm _ _
              ((M.data.incidence.bondComponentMk_eq_iff middle _ _).mp connected)⟩
        rw [same]
        exact cycle
    rw [proposition1213Y, Finset.mem_biUnion]
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, selected⟩, aComp⟩

end Boltzmann.HardSphere
