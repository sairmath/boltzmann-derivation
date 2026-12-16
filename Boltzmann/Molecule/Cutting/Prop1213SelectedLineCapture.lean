module

public import Boltzmann.Molecule.Cutting.Prop1213YComponents

/-!
# The original S2 and S3 lines are captured by the actual Y

The original index bound realizes the strict middle as a closed interval
starting at its lowest admissible thin layer. S2 excludes both connections
to another crossing line and connections to a cycle in that higher
interval. A middle component met by S2 therefore satisfies exactly the
original Definition 12.13 selection predicate and is contained in Y.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

private theorem middle_interval
    (sel : Definition1212Upper data hbond R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) (lower : ThinLayer data.bounds) :
    R.atomsThinIoo lower sel.zetaU = ∅ ∨
      ∃ eta ∈ c1215AboveSet data.bounds gamma lower sel.zetaZero,
        R.atomsThinIoo lower sel.zetaU = R.atomsThinIcc eta sel.zetaZero := by
  let candidates := c1215AboveSet data.bounds gamma lower sel.zetaZero
  have admissible {a : M.Atom} (lo : lower.Lt (R.thinLayer a))
      (hi : (R.thinLayer a).Lt sel.zetaU) : R.thinLayer a ∈ candidates := by
    have bounded : (R.thinLayer a).index < gamma + 2 := Nat.lt_succ_of_le (cap a)
    exact (c1215mem_aboveSet _ _ _ _ _).mpr ⟨bounded, lo,
      layerSelection_le_zetaZero_of_lt sel.layerBelow_succ bounded hi⟩
  by_cases nonempty : candidates.Nonempty
  · obtain ⟨eta, selected, minimal⟩ := Finset.exists_min_image candidates
      (fun x => layerSelectionThinCount data.bounds gamma x) nonempty
    have info := (c1215mem_aboveSet _ _ _ _ eta).mp selected
    refine Or.inr ⟨eta, selected, ?_⟩
    ext a
    rw [R.mem_atomsThinIoo, R.mem_atomsThinIcc]
    constructor
    · rintro ⟨alive, lo, hi⟩
      have member := admissible lo hi
      refine ⟨alive, ?_, ((c1215mem_aboveSet _ _ _ _ _).mp member).2.2⟩
      by_contra absent
      have less : (R.thinLayer a).Lt eta := by
        by_contra notLess
        exact absent ((ThinLayer.not_lt_iff_le _ _).mp notLess)
      exact (not_lt_of_ge (minimal _ member))
        (layerSelectionThinCount_lt data.bounds gamma less info.1)
    · rintro ⟨alive, lo, hi⟩
      exact ⟨alive, ThinLayer.lt_of_lt_of_le info.2.1 lo,
        ThinLayer.lt_of_le_of_lt hi sel.zetaZero_lt⟩
  · refine Or.inl (Finset.eq_empty_of_forall_notMem ?_)
    intro a member
    have info := (R.mem_atomsThinIoo lower sel.zetaU a).mp member
    exact nonempty ⟨R.thinLayer a, admissible info.2.1 info.2.2⟩

/-- Every strict-middle atom on an original S2 line belongs to the actual
Definition 12.13 Y. Only the original thin-index cap is needed to read the
higher interval in the S2 definition. -/
theorem q1213_actual_Y_captures_S2
    (sel : Definition1212Upper data hbond R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) (lower : ThinLayer data.bounds) :
    tc15YCapturesLine M R lower sel.zetaU
      (proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU)
      (c1215S2 sel lower) := by
  intro p pS2 a aMiddle aLine
  rcases middle_interval sel cap lower with empty | ⟨eta, etaAbove, interval⟩
  · rw [empty] at aMiddle
    exact False.elim (Finset.notMem_empty a aMiddle)
  have pSelected := c1215S2_subset_lineSet sel lower pS2
  have absent := ((c1215mem_S2 sel lower p).mp pS2).2 eta etaAbove
  have noCycle : ¬ M.LineConnectedToCycleWithin hbond (R.atomsThinIoo lower sel.zetaU) p := by
    intro cycle
    apply absent
    apply (c1215mem_connectedSet sel eta p).mpr
    exact ⟨pSelected, Or.inl (interval ▸ cycle)⟩
  have noOther : ∀ q ∈ data.linesCrossingAt sel.layerBelow, q ≠ p →
      ¬ M.LinesConnectedVia (R.atomsThinIoo lower sel.zetaU) p q := by
    intro q qCross different joined
    apply absent
    apply (c1215mem_connectedSet sel eta p).mpr
    exact ⟨pSelected, Or.inr ⟨q, qCross, different, interval ▸ joined⟩⟩
  let middle := R.atomsThinIoo lower sel.zetaU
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

/-- The original S3 used for Proposition 12.15's density is captured by
actual Y, since S3 is the defining subset of S2. -/
theorem q1213_actual_Y_captures_S3
    (sel : Definition1212Upper data hbond R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) (lower : ThinLayer data.bounds) :
    tc15YCapturesLine M R lower sel.zetaU
      (proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU)
      (c1215S3 sel lower) := by
  intro p selected
  exact q1213_actual_Y_captures_S2 sel cap lower p (c1215S3_subset_S2 sel lower selected)

end Boltzmann.Molecule.RawIncidence
