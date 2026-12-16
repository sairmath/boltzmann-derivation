module

public import Boltzmann.Estimates.Prop1213ActualSelectionBudgets
public import Boltzmann.Estimates.Prop1213OriginalPhysicalCrossing

/-!
# Complete physical components and their exact rank count

Keep atom-free occurring-line components in the physical component carrier.
The actual temporal cut identifies its complete components and supplies the
line/collision rank identity. Original Clause (1b) bounds these complete
components by crossing lines, including isolated empty lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

private def lineComponentEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).Component ≃
      data.incidence.MoleculeComponent where
  toFun := Quotient.lift (data.incidence.moleculeComponentOfLine wf.lineEndWellFormed)
    fun u v same => (data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
      wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts u v).mp same
  invFun := data.incidence.lineCollisionComponentOfMoleculeComponent wf.atomsHaveTwoBottomPorts
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro line
    exact ((data.incidence.componentOf_eq_lineCollisionComponent_iff wf.linePathWellFormed
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      (data.incidence.moleculeComponentOfLine wf.lineEndWellFormed line) line).mpr rfl).symm
  right_inv component := by
    change data.incidence.moleculeComponentOfLine wf.lineEndWellFormed
      (data.incidence.lineOfEdge (Quotient.out component)) = component
    exact (data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      wf.linePathWellFormed _ (Quotient.out component) rfl).symm.trans (Quotient.out_eq component)

/-- The physical rank identity counts ALL exact complete components,
including those represented only by an occurring empty line. -/
theorem q1213_physical_recollision_complete_count
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :
    M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) =
      ((M.data.layers.atomsAt layer).card : ℤ) - (M.data.layers.linesOccurringAt layer).card +
        Nat.card (M.data.ExactLayerComponent layer) := by
  classical
  let cut := M.layerCut layer
  have atomCount : (M.data.layers.atomsAt layer).card = Fintype.card cut.data.incidence.Atom := by
    calc
      _ = Nat.card (M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card cut.data.incidence.Atom := Nat.card_congr (M.data.layerCutAtomEquivIdentity layer)
      _ = _ := Nat.card_eq_fintype_card
  have lineCount : (M.data.layers.linesOccurringAt layer).card = Fintype.card cut.data.incidence.Line := by
    calc
      _ = Nat.card (M.data.ExactLayerLine layer) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card cut.data.incidence.Line := Nat.card_congr (M.data.layerCutLineEquivIdentity layer)
      _ = _ := Nat.card_eq_fintype_card
  have componentCount := Nat.card_congr
    ((layerCutDefinition57ComponentEquiv M layer).trans (lineComponentEquiv cut.data cut.wellFormed).symm)
  have rank := cut.data.incidence.circuitRank_atomBond_eq_lineCollision_of_linePath
    cut.wellFormed.linePathWellFormed cut.wellFormed.atomsHaveTwoTopPorts cut.wellFormed.atomsHaveTwoBottomPorts
  have physicalRank := (ActualLayerRawRecollisionTransport.layerCut_atomBond_circuitRank_eq_original_recollisionNumber
    M.data M.wellFormed layer).symm.trans rank
  simp only [Nat.card_eq_fintype_card] at componentCount
  change M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) =
    (Fintype.card cut.data.incidence.Atom : ℤ) - Fintype.card cut.data.incidence.Line +
      Fintype.card (cut.data.incidence.lineCollisionGraph cut.wellFormed.atomsHaveTwoBottomPorts).Component at physicalRank
  rw [← atomCount, ← lineCount, ← componentCount] at physicalRank
  simpa only [Nat.card_eq_fintype_card] using physicalRank

private def wholeAtomIso (data : MoleculeData) (wf : data.WellFormed) :
    FiniteUndirectedMultigraphIso (data.incidence.atomBondMultigraph wf.bondOrientation)
      (data.incidence.inducedBondMultigraph wf.bondOrientation Finset.univ) := by
  classical
  exact
    { vertexEquiv :=
        { toFun := fun atom => ⟨atom, Finset.mem_univ atom⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      edgeEquiv :=
        { toFun := fun bond => ⟨bond, (data.incidence.mem_bondsWithin wf.bondOrientation Finset.univ bond).mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      endpoints_map := fun _ => rfl }

/-- Physical atom components inject into the complete component inventory.
The excess consists of the actual cut's empty-line components. -/
theorem q1213_physical_atom_components_le_complete
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :
    M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer) ≤
      Nat.card (M.data.ExactLayerComponent layer) := by
  classical
  let cut := M.layerCut layer
  have whole : cut.data.layers.atomsAt (M.data.layerCutSoleLayer layer) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    exact (cut.data.layers.mem_atomsAt _ atom).mpr rfl
  have physicalCount := Nat.card_congr (M.data.layerCutLayerComponentEquiv M.wellFormed layer)
  change Nat.card (M.data.incidence.BondComponent (M.data.layers.atomsAt layer)) =
    Nat.card (cut.data.incidence.BondComponent (cut.data.layers.atomsAt (M.data.layerCutSoleLayer layer))) at physicalCount
  rw [whole] at physicalCount
  have wholeCount := Nat.card_congr ((wholeAtomIso cut.data cut.wellFormed).componentEquiv.trans
    (cut.data.incidence.inducedBondMultigraphComponentEquiv cut.wellFormed.bondOrientation Finset.univ))
  have completeCount := Nat.card_congr
    ((layerCutDefinition57ComponentEquiv M layer).trans (lineComponentEquiv cut.data cut.wellFormed).symm)
  have corrected := cut.data.incidence.card_lineCollisionComponent_eq_bondComponent_add_empty
    cut.wellFormed.linePathWellFormed cut.wellFormed.atomsHaveTwoTopPorts cut.wellFormed.atomsHaveTwoBottomPorts
  rw [M.data.incidence.b1213BondComponentNumber_eq _, physicalCount, ← wholeCount, completeCount]
  simp only [Nat.card_eq_fintype_card]
  omega

/-- The ORIGINAL exact source clause provides a crossing root in each
complete line component, including the atom-free reflexive case. -/
theorem q1213_original_complete_component_count
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤ (M.data.layers.linesCrossingAt layer).card := by
  classical
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_exactF M member layer)
  let owner : {line // line ∈ M.data.layers.linesCrossingAt layer} → M.data.ExactLayerComponent layer :=
    fun line => M.data.exactLayerComponentOfLine layer
      ⟨line.1, M.data.layers.linesCrossingAt_subset_linesOccurringAt layer line.2⟩
  have onto : Function.Surjective owner := by
    intro component
    obtain ⟨line, crossing, same⟩ := roots component
    exact ⟨⟨line.1, (M.data.layers.mem_linesCrossingAt layer line.1).mpr crossing⟩, same⟩
  have bound := Nat.card_le_card_of_surjective owner onto
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

end
end Boltzmann.HardSphere
