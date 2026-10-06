module

public import Boltzmann.Estimates.Prop1213OriginalHalfYGeometry

/-!
# Original half-selector Y has its actual unique upper attachments

The original Y singleton-line predicate, its proved physical location,
and the original line-path order identify any two upper bonds in one
Y component. The resulting Y-plus-upper forest holds on the unchanged
source, for either lower interval and every original boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Footnote 15's unique Y-to-upper attachment follows from the actual
Definition 12.12 selection and Definition 12.13 component union. -/
theorem q1213_half_Y_unique_upper_attachment
    (lowest : M.data.layers.bounds.ellLo = 1)
    (ordered : ∀ a b : M.data.incidence.Atom, M.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : q1213OriginalHalfUpper M R gamma K)
    (lower : Option (ThinLayer M.data.layers.bounds)) :
    M.data.incidence.ForestUnionUniqueAttachment M.wellFormed.bondOrientation
      (proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary) sel.lineSet lower sel.zetaU)
      (R.atomsAtThin sel.zetaU) := by
  let Y := proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary) sel.lineSet lower sel.zetaU
  have yLow {a : M.data.incidence.Atom} (inside : a ∈ Y) : (R.thinLayer a).Lt sel.zetaU := by
    have inMiddle := proposition1213Y_subset R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
      sel.lineSet lower sel.zetaU inside
    cases lower with
    | none => exact ((R.mem_atomsThinIio sel.zetaU a).mp inMiddle).2
    | some lower => exact ((R.mem_atomsThinIoo lower sel.zetaU a).mp inMiddle).2.2
  have apart : Disjoint Y (R.atomsAtThin sel.zetaU) := by
    apply Finset.disjoint_left.mpr
    intro a aY aUpper
    have lt := yLow aY
    rw [((R.mem_atomsAtThin sel.zetaU a).mp aUpper).2] at lt
    exact ThinLayer.lt_irrefl sel.zetaU lt
  have ends (e : M.data.incidence.BondEdge) (crossing : e ∈ M.data.incidence.forestUnionCrossing M.wellFormed.bondOrientation Y (R.atomsAtThin sel.zetaU)) :
      M.wellFormed.bondOrientation.parentAtom e ∈ R.atomsAtThin sel.zetaU ∧ M.wellFormed.bondOrientation.childAtom e ∈ Y := by
    rcases (M.data.incidence.forestUnion_mem_crossing_iff M.wellFormed.bondOrientation apart e).mp crossing with ⟨parentY, childUpper⟩ | oriented
    · have le := ordered _ _ ⟨e.val, M.wellFormed.bondOrientation.parentVia_endpoints e⟩
      rw [((R.mem_atomsAtThin sel.zetaU _).mp childUpper).2] at le
      exact False.elim (ThinLayer.lt_irrefl sel.zetaU (ThinLayer.lt_of_le_of_lt le (yLow parentY)))
    · exact oriented
  intro e eCross f fCross he hf same
  obtain ⟨eUpper, eY⟩ := ends e eCross
  obtain ⟨fUpper, fY⟩ := ends f fCross
  have eBond : e ∈ M.data.incidence.udBondsBetween M.wellFormed.bondOrientation Y (R.atomsAtThin sel.zetaU) :=
    (M.data.incidence.ud_mem_udBondsBetween M.wellFormed.bondOrientation _ _ e).mpr (Or.inr ⟨eUpper, eY⟩)
  have fBond : f ∈ M.data.incidence.udBondsBetween M.wellFormed.bondOrientation Y (R.atomsAtThin sel.zetaU) :=
    (M.data.incidence.ud_mem_udBondsBetween M.wellFormed.bondOrientation _ _ f).mpr (Or.inr ⟨fUpper, fY⟩)
  have eLine := q1213_half_Y_upper_bond_crossing_line lowest sel lower e eBond
  have fLine := q1213_half_Y_upper_bond_crossing_line lowest sel lower f fBond
  have eSide := M.data.incidence.forestUnion_sideAtom_of_not_mem M.wellFormed.bondOrientation Y (Finset.disjoint_right.mp apart eUpper)
  have fSide := M.data.incidence.forestUnion_sideAtom_of_not_mem M.wellFormed.bondOrientation Y (Finset.disjoint_right.mp apart fUpper)
  change M.data.incidence.SameBondComponentWithin Y ⟨M.data.incidence.forestUnionSideAtom M.wellFormed.bondOrientation Y e, he⟩
    ⟨M.data.incidence.forestUnionSideAtom M.wellFormed.bondOrientation Y f, hf⟩ at same
  have connected : M.data.incidence.SameBondComponentWithin Y ⟨M.wellFormed.bondOrientation.childAtom e, eY⟩ ⟨M.wellFormed.bondOrientation.childAtom f, fY⟩ := by
    simpa only [eSide, fSide] using same
  have unique := q1213_actual_Y_meets_unique_line R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
    sel.lineSet (q1213BoundaryLines M sel.boundary) (Finset.Subset.refl _) lower sel.zetaU
  have sameLine := unique ⟨M.wellFormed.bondOrientation.childAtom e, eY⟩ (M.data.incidence.lineOfEdge e.val) (M.data.incidence.lineOfEdge f.val) eLine fLine
    ⟨M.wellFormed.bondOrientation.childAtom e, M.data.incidence.anchor_mem_connectedComponentAtomsAt Y _,
      (M.data.incidence.parentVia_atomsOnLine (M.wellFormed.bondOrientation.parentVia_endpoints e)).2⟩
    ⟨M.wellFormed.bondOrientation.childAtom f, (M.data.incidence.mem_connectedComponentAtomsAt Y _ _).mpr ⟨fY, connected⟩,
      (M.data.incidence.parentVia_atomsOnLine (M.wellFormed.bondOrientation.parentVia_endpoints f)).2⟩
  apply q1213_thin_boundary_bond_line_injective R M.wellFormed.linePathWellFormed M.wellFormed.bondOrientation ordered sel.zetaU e f _ (yLow eY) _ (yLow fY) sameLine
  · rw [((R.mem_atomsAtThin sel.zetaU _).mp eUpper).2]
    exact ThinLayer.le_refl _
  · rw [((R.mem_atomsAtThin sel.zetaU _).mp fUpper).2]
    exact ThinLayer.le_refl _


/-- The literal Y and actual upper fiber form a forest from the source
upper-fiber forest. This applies to both absent and present lower choices
and to H0, with no replacement Y or attachment hypothesis. -/
theorem q1213_half_Y_upper_forest (lowest : M.data.layers.bounds.ellLo = 1)
    (ordered : ∀ a b : M.data.incidence.Atom, M.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : q1213OriginalHalfUpper M R gamma K) (lower : Option (ThinLayer M.data.layers.bounds))
    (forestUpper : M.data.incidence.IsForestIn M.wellFormed.bondOrientation (R.atomsAtThin sel.zetaU)) :
    M.data.incidence.IsForestIn M.wellFormed.bondOrientation
      (proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
        sel.lineSet lower sel.zetaU ∪ R.atomsAtThin sel.zetaU) := by
  let Y := proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
    sel.lineSet lower sel.zetaU
  have apart : Disjoint Y (R.atomsAtThin sel.zetaU) := by
    apply Finset.disjoint_left.mpr
    intro a inY inUpper
    have inMiddle := proposition1213Y_subset R M.wellFormed.bondOrientation
      (q1213BoundaryLines M sel.boundary) sel.lineSet lower sel.zetaU inY
    have strict : (R.thinLayer a).Lt sel.zetaU := by
      cases lower with
      | none => exact ((R.mem_atomsThinIio sel.zetaU a).mp inMiddle).2
      | some lower => exact ((R.mem_atomsThinIoo lower sel.zetaU a).mp inMiddle).2.2
    have same := ((R.mem_atomsAtThin sel.zetaU a).mp inUpper).2
    exact ThinLayer.lt_irrefl _ (same ▸ strict)
  exact M.data.incidence.forestUnion_isForestIn M.wellFormed.bondOrientation apart
    (q1213_actual_Y_isForest R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
      sel.lineSet lower sel.zetaU) forestUpper (q1213_half_Y_unique_upper_attachment lowest ordered sel lower)

end Boltzmann.HardSphere
