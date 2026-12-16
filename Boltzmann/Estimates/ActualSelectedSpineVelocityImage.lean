module

public import Boltzmann.Molecule.ActualSelectedSpineTerminalMap
public import Boltzmann.Estimates.ActualSelectedVelocityImage
public import Boltzmann.Molecule.ActualTerminalAllEdgeOrigin
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# One actual selected-spine velocity image from original input bounds

Specialize the existing velocity-image factory to the literal selected
terminals of the O Mask. Normal-three shape and O kind come from their
actual owner map. Original regular contact, transported to each genuine
factory presentation, supplies the O copies; the C case is impossible.
The literal terminal all-edge reader supplies every bad-component cutoff
from the ORIGINAL all-edge velocity bound, including copied fixed values.

Geometry precedes all analytic inputs. The SAME measurable Y and original
radius product come from the existing image theorem, not a new cover.
Unselected elementary-or-empty coverage remains an explicit hypothesis.
No angular parameter/F identification, Y-support assumption, fixed-normal
AE transfer, arbitrary C selection or full P9.9 completion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineVelocityImage

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNativeFreeSpine
open ActualSelectedFreeSpineAngular ActualSelectedSpineTerminalMap
open ActualTerminalStarOrigin ActualCutTreeRegularContact ActualTerminalLocalLaws
open ActualTerminalAllEdgeOrigin
open scoped ENNReal BigOperators

noncomputable section

/-- The existing measurable image for the actual selected O terminals,
with selected equations and terminal cutoffs DERIVED from literal original
contact and velocity bounds. No terminal/source matching is supplied. -/
theorem exists_actual_selected_spine_velocity_image
    {data : MoleculeData} {wellFormed : data.WellFormed}
    {tree : CutTree data wellFormed} {spine : FreeSpine tree} (mask : Mask spine) :
    let selected := selectedTerminalComponents mask
    ∃ (atom : (t : ↥selected) → (terminalData tree t.1).incidence.Atom)
      (p : (t : ↥selected) →
        (terminalData tree t.1).incidence.Definition73AtomBranchPresentation (atom t))
      (side : ↥selected → Side)
      (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.1).incidence)
      (F : (t : ↥selected) → Definition73StarEdge (terminalData tree t.1).incidence)
      (R : (t : ↥selected) → Fin 2 → Definition73StarEdge (terminalData tree t.1).incidence),
      (∀ t : ↥selected, (terminalData tree t.1).incidence.atomCount = 1) ∧
      (∀ (t : ↥selected) (edge : (terminalData tree t.1).incidence.Edge),
        edge ∈ (terminalData tree t.1).incidence.fixedEndEdges ↔ edge = (H t).1) ∧
      (∀ t : ↥selected,
        (H t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0) ∧
        (F t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1) ∧
        ∀ j : Fin 2, (R t j).1 =
          (if side t = .bottom then (p t).topEdgeAtSlot j else (p t).bottomEdgeAtSlot j)) ∧
      (∀ t : ↥selected,
        (terminalData tree t.1).incidence.edgeForm (F t).1 = .nonemptyEnd .free ∧
        ∀ j : Fin 2, (terminalData tree t.1).incidence.edgeForm (R t j).1 = .nonemptyEnd .free) ∧
      Function.Injective (fun t : ↥selected => terminalStarSigmaEquiv tree ⟨t.1, F t⟩) ∧
      Function.Injective (fun z : ↥selected × Fin 2 =>
        terminalStarSigmaEquiv tree ⟨z.1.1, R z.1 z.2⟩) ∧
      Disjoint (Set.range (fun t : ↥selected => terminalStarSigmaEquiv tree ⟨t.1, F t⟩))
        (Set.range (fun z : ↥selected × Fin 2 =>
          terminalStarSigmaEquiv tree ⟨z.1.1, R z.1 z.2⟩)) ∧
      ∀ (d : ℕ) (omega : ↥selected → Velocity d), (∀ t, ‖omega t‖ = 1) →
        ∀ (Cv L : ℝ), 3 ≤ L → (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L →
          (∀ terminal : TerminalComponent tree, terminal ∉ selected →
            (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
              (terminalData tree terminal).incidence.atomCount = 0) →
          ∀ (X : ↥data.incidence.endEdges → ℝ), (∀ e, 1 ≤ X e) →
            let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
              (Fintype.equivFin (Fin d × ↥selected)).trans
                (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
            ∃ Y : Set (EuclideanSpace ℝ (Fin (d * selected.card))), MeasurableSet Y ∧
              volume Y ≤ ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
                  L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
                  ∏ e : ↥data.incidence.endEdges, X e ^ d) ∧
              ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
                (epsilon : ℝ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
                (input : Definition73RealAssociatedVariables d data.incidence),
                let velocity := fun (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) =>
                  ((terminalState tree d originalFixed input t.val).1 edge).2
                (∀ original : data.incidence.Atom,
                  (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
                    (presentations original).definition73RegularContactStateSet epsilon) →
                (∀ original : ↥data.incidence.endEdges,
                  ‖(definition73GlueFixedPhase d data.incidence originalFixed input.1 original.val).2‖ ≤
                    X original) →
                (∀ original : data.incidence.Edge,
                  ‖(definition73GlueFixedPhase d data.incidence originalFixed input.1 original).2‖ ≤
                    L ^ Cv) →
                WithLp.toLp 2 (fun i => velocity (outputName.symm i).2
                  (F (outputName.symm i).2).val (outputName.symm i).1) ∈ Y := by
  let selected := selectedTerminalComponents mask
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR,
    disjoint, images⟩ :=
    ActualSelectedVelocityImage.exists_actual_selected_velocity_image tree selected
      (selectedTerminalComponents_pieceIsThree mask)
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint, ?_⟩
  intro d omega unit Cv L large threshold shapes X radiusOne
  dsimp only
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    images d omega unit Cv L large threshold shapes X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro presentations epsilon originalFixed input regular endBound allEdgeBound
  have copies (t : ↥selected) :
      (p t).outgoingPhasePair (terminalState tree d originalFixed input t.val).1 =
        (p t).incomingPhasePair (terminalState tree d originalFixed input t.val).1 := by
    have contact := terminal_regularContact_of_original tree d presentations epsilon
      originalFixed input regular t.val (atom t)
    rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      (terminalWellFormed tree t.val).linePathWellFormed
      (terminalPresentations tree presentations t.val (atom t)) (p t) epsilon] at contact
    simpa only [selectedTerminalAtom_isO mask t (atom t), definition73SerialOutput]
      using contact.2.2
  apply includes presentations epsilon originalFixed input regular
  · intro t isC
    have impossible : AtomKind.O = .C :=
      (selectedTerminalAtom_isO mask t (atom t)).symm.trans isC
    cases impossible
  · intro t _isO
    exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) (copies t),
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) (copies t)⟩
  · exact endBound
  · intro terminal _outside edge
    rw [terminalState_phase_eq_original tree terminal edge d originalFixed input]
    exact allEdgeBound (terminalOriginalEdge tree terminal edge)

end

end Boltzmann.Molecule.ActualSelectedSpineVelocityImage
