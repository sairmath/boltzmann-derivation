module

public import Boltzmann.Molecule.Cutting.Prop1213YPhysicalBoundary
public import Boltzmann.Molecule.Cutting.Prop1213ThinBoundaryBonds

/-!
# Original selected Y has a unique upper attachment per component

The actual Y lies below the selected physical upper layer. Every bond
joining Y to the upper thin layer therefore belongs to the original
crossing set. The actual Y-component singleton-line predicate identifies
the lines of two such bonds in one component. Original line-path order
then identifies the bonds themselves. This is the printed footnote 15
uniqueness, without a source unique-attachment input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Footnote 15's unique Y-to-upper attachment follows from the actual
Definition 12.12 selection and Definition 12.13 component union. -/
theorem q1213_actual_Y_unique_upper_attachment
    (path : M.LinePathWellFormed) (span : data.AtomsWithinLifespans)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : Definition1212Upper data hbond R gamma K)
    (lower : Option (ThinLayer data.bounds)) :
    M.ForestUnionUniqueAttachment hbond
      (proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet lower sel.zetaU)
      (R.atomsAtThin sel.zetaU) := by
  let Y := proposition1213Y R hbond (data.linesCrossingAt sel.layerBelow) sel.lineSet lower sel.zetaU
  have yLow {a : M.Atom} (inside : a ∈ Y) : (R.thinLayer a).Lt sel.zetaU := by
    have inMiddle := proposition1213Y_subset R hbond (data.linesCrossingAt sel.layerBelow)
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
  have ends (e : M.BondEdge) (crossing : e ∈ M.forestUnionCrossing hbond Y (R.atomsAtThin sel.zetaU)) :
      hbond.parentAtom e ∈ R.atomsAtThin sel.zetaU ∧ hbond.childAtom e ∈ Y := by
    rcases (M.forestUnion_mem_crossing_iff hbond apart e).mp crossing with ⟨parentY, childUpper⟩ | oriented
    · have le := ordered _ _ ⟨e.val, hbond.parentVia_endpoints e⟩
      rw [((R.mem_atomsAtThin sel.zetaU _).mp childUpper).2] at le
      exact False.elim (ThinLayer.lt_irrefl sel.zetaU (ThinLayer.lt_of_le_of_lt le (yLow parentY)))
    · exact oriented
  intro e eCross f fCross he hf same
  obtain ⟨eUpper, eY⟩ := ends e eCross
  obtain ⟨fUpper, fY⟩ := ends f fCross
  have eBond : e ∈ M.udBondsBetween hbond Y (R.atomsAtThin sel.zetaU) :=
    (M.ud_mem_udBondsBetween hbond _ _ e).mpr (Or.inr ⟨eUpper, eY⟩)
  have fBond : f ∈ M.udBondsBetween hbond Y (R.atomsAtThin sel.zetaU) :=
    (M.ud_mem_udBondsBetween hbond _ _ f).mpr (Or.inr ⟨fUpper, fY⟩)
  have eLine := q1213_actual_Y_upper_bond_crossing_line span sel lower e eBond
  have fLine := q1213_actual_Y_upper_bond_crossing_line span sel lower f fBond
  have eSide := M.forestUnion_sideAtom_of_not_mem hbond Y (Finset.disjoint_right.mp apart eUpper)
  have fSide := M.forestUnion_sideAtom_of_not_mem hbond Y (Finset.disjoint_right.mp apart fUpper)
  change M.SameBondComponentWithin Y ⟨M.forestUnionSideAtom hbond Y e, he⟩
    ⟨M.forestUnionSideAtom hbond Y f, hf⟩ at same
  have connected : M.SameBondComponentWithin Y ⟨hbond.childAtom e, eY⟩ ⟨hbond.childAtom f, fY⟩ := by
    simpa only [eSide, fSide] using same
  have unique := q1213_actual_Y_meets_unique_line R hbond (data.linesCrossingAt sel.layerBelow)
    sel.lineSet (data.linesCrossingAt sel.layerBelow) (Finset.Subset.refl _) lower sel.zetaU
  have sameLine := unique ⟨hbond.childAtom e, eY⟩ (M.lineOfEdge e.val) (M.lineOfEdge f.val) eLine fLine
    ⟨hbond.childAtom e, M.anchor_mem_connectedComponentAtomsAt Y _,
      (M.parentVia_atomsOnLine (hbond.parentVia_endpoints e)).2⟩
    ⟨hbond.childAtom f, (M.mem_connectedComponentAtomsAt Y _ _).mpr ⟨fY, connected⟩,
      (M.parentVia_atomsOnLine (hbond.parentVia_endpoints f)).2⟩
  apply q1213_thin_boundary_bond_line_injective R path hbond ordered sel.zetaU e f _ (yLow eY) _ (yLow fY) sameLine
  · rw [((R.mem_atomsAtThin sel.zetaU _).mp eUpper).2]
    exact ThinLayer.le_refl _
  · rw [((R.mem_atomsAtThin sel.zetaU _).mp fUpper).2]
    exact ThinLayer.le_refl _

end Boltzmann.Molecule.RawIncidence
