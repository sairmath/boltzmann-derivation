module

public import Boltzmann.Molecule.Cutting.Prop1213SelectedLineCapture

/-!
# Actual selected lines in the absent-lower case

Use the literal Definition 12.12 connected-line set at the lowest thin
layer as the exceptional set. Its cardinal is exactly vStar. Every other
selected line meets only the original Definition 12.13 Y in the strict
lower region. Under the printed smallness stopping test these actual
chosen lines have the printed half-density bound. No exception set,
capture property or final line count is supplied as a witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The actual strict lower region is the printed interval from the
lowest thin layer to zetaZero; the original index cap is sufficient. -/
theorem q1217_none_middle_interval
    (upper : Definition1212Upper data hbond R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) :
    R.atomsThinIio upper.zetaU =
      R.atomsThinIcc (layerSelectionLowestThin data.bounds) upper.zetaZero := by
  ext a
  rw [R.mem_atomsThinIio, R.mem_atomsThinIcc]
  constructor
  · rintro ⟨alive, below⟩
    exact ⟨alive, layerSelectionLowestThin_le _ _,
      layerSelection_le_zetaZero_of_lt upper.layerBelow_succ
        (Nat.lt_succ_of_le (cap a)) below⟩
  · rintro ⟨alive, _, below⟩
    exact ⟨alive, ThinLayer.lt_of_le_of_lt below upper.zetaZero_lt⟩

/-- Remove exactly the original connected-to-cycle/other-line exceptions.
Every remaining selected line is captured by the original Y, at every
one of its atoms in the absent-lower middle region. -/
theorem q1217_none_selected_line_captured
    (sel : Definition1212Upper data hbond R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1)
    (p : M.Line)
    (chosen : p ∈ sel.lineSet \ c1215ConnectedSet sel (layerSelectionLowestThin data.bounds))
    (a : M.Atom) (aMiddle : a ∈ R.atomsThinIio sel.zetaU) (aLine : M.AtomOnLine a p) :
    a ∈ proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow)
      sel.lineSet none sel.zetaU := by
  obtain ⟨pSelected, absent⟩ := Finset.mem_sdiff.mp chosen
  have interval := q1217_none_middle_interval sel cap
  have noCycle : ¬ M.LineConnectedToCycleWithin hbond (R.atomsThinIio sel.zetaU) p := by
    intro cycle
    exact absent ((c1215mem_connectedSet sel _ p).mpr ⟨pSelected, Or.inl (interval ▸ cycle)⟩)
  have noOther : ∀ q ∈ data.linesCrossingAt sel.layerBelow, q ≠ p →
      ¬ M.LinesConnectedVia (R.atomsThinIio sel.zetaU) p q := by
    intro q qCross different joined
    exact absent ((c1215mem_connectedSet sel _ p).mpr
      ⟨pSelected, Or.inr ⟨q, qCross, different, interval ▸ joined⟩⟩)
  let middle := R.atomsThinIio sel.zetaU
  let c := M.atomBondComponent middle ⟨a, aMiddle⟩
  let component := M.componentOfClass middle c
  have aComp : a ∈ component := (M.mem_componentOfClass middle c a).mpr ⟨aMiddle, rfl⟩
  have selected : proposition1213IsYComponent hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet component := by
    constructor
    · refine ⟨p, pSelected, ?_⟩
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_filter.mpr ⟨definition1212LineSet_subset data R sel.layerBelow sel.layerOne sel.thinIndex pSelected,
        ⟨a, aComp, aLine⟩⟩, ?_⟩
      intro q qMember
      obtain ⟨qCross, b, bComp, bLine⟩ := Finset.mem_filter.mp qMember
      by_contra different
      obtain ⟨bMiddle, bClass⟩ := (M.mem_componentOfClass middle c b).mp bComp
      exact noOther q qCross different ⟨a, b, aMiddle, bMiddle, aLine, bLine,
        (M.bondComponentMk_eq_iff middle _ _).mp bClass.symm⟩
    · intro cycle
      apply noCycle
      refine ⟨⟨a, aMiddle⟩, aLine, ?_⟩
      have eq : M.connectedComponentAtomsAt middle ⟨a, aMiddle⟩ = component := by
        ext b
        rw [M.mem_connectedComponentAtomsAt, M.mem_componentOfClass]
        constructor
        · rintro ⟨inside, same⟩
          exact ⟨inside, (M.bondComponentMk_eq_iff middle _ _).mpr (Relation.EqvGen.symm _ _ same)⟩
        · rintro ⟨inside, same⟩
          exact ⟨inside, Relation.EqvGen.symm _ _ ((M.bondComponentMk_eq_iff middle _ _).mp same)⟩
      rw [eq]
      exact cycle
  rw [proposition1213Y, Finset.mem_biUnion]
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, selected⟩, aComp⟩

/-- The actual exceptional and retained line counts add to the original
rhoThird. The exceptional count is the original vStar, exactly. -/
theorem q1217_none_selected_line_count
    (sel : Definition1212 data hbond R gamma K) (absent : sel.zetaD = none) :
    (sel.upper.lineSet \ c1215ConnectedSet sel.upper (layerSelectionLowestThin data.bounds)).card +
      sel.upper.vStar (layerSelectionLowestThin data.bounds) = sel.rhoThird := by
  have total : sel.upper.lineSet.card = sel.rhoThird := by
    unfold Definition1212.rhoThird
    rw [absent]
    rfl
  rw [← c1215card_connectedSet]
  exact (Finset.card_sdiff_add_card_eq_card
    (c1215connectedSet_subset sel.upper (layerSelectionLowestThin data.bounds))).trans
      total

/-- The printed smallness stop gives at least rhoThird/2 actual retained
lines. This is a count of the literal set above, not a selection oracle. -/
theorem q1217_none_selected_line_half_density
    (sel : Definition1212 data hbond R gamma K) (absent : sel.zetaD = none)
    (small : (sel.upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) ≤
      K.cFive⁻¹ * (sel.upper.rhoSecond : ℝ))
    (constant : 2 * K.cFive⁻¹ ≤ 1) :
    (sel.rhoThird : ℝ) / 2 ≤
      ((sel.upper.lineSet \ c1215ConnectedSet sel.upper (layerSelectionLowestThin data.bounds)).card : ℝ) := by
  have count : ((sel.upper.lineSet \ c1215ConnectedSet sel.upper (layerSelectionLowestThin data.bounds)).card : ℝ) +
      (sel.upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) = (sel.rhoThird : ℝ) := by
    exact_mod_cast q1217_none_selected_line_count sel absent
  have rho : sel.rhoThird = sel.upper.rhoSecond := by
    unfold Definition1212.rhoThird
    rw [absent]
  rw [← rho] at small
  have scaled := mul_le_mul_of_nonneg_right constant (Nat.cast_nonneg sel.rhoThird : (0 : ℝ) ≤ _)
  linarith

end Boltzmann.HardSphere
