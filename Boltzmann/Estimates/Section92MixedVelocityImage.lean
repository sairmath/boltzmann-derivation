module

public import Boltzmann.Estimates.ActualOverlapVelocityImage
public import Boltzmann.Molecule.ActualTerminalAllEdgeOrigin
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# P9.9 on the genuine mixed C/O source

One Y is chosen before original presentations, diameter, fixed values and
source states, with the printed original-end radius product. Selected C
scattering and O copies are derived from the original regular contact,
transported to the factory's genuine presentations. The selected angular
fiber uses the literal contact-normal reader, rather than an assumed
scattering or velocity-image conclusion. Nonselected terminal velocity
bounds include every copied fixed coordinate and use the original input.

This permits general actual cut trees, including fixed subtrees. Elementary
coverage remains a combinatorial input from P9.7. The joint normal-three
reordering (9.66) and the integral volume bound (9.75) are not asserted by
this source-locus theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92MixedVelocityImage

open Classical MeasureTheory Set Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualCutTreeRegularContact ActualTerminalLocalLaws
open ActualTerminalAllEdgeOrigin
open scoped ENNReal BigOperators

noncomputable section

/-- One measurable velocity image for a general mixed C/O cut tree.
The selected angular fiber is specified by its literal contact-normal
reading. All C scattering and O copies then follow from original contact;
every nonselected terminal bound follows from original all-edge cutoffs. -/
theorem exists_actual_mixed_selected_velocity_image
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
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
                (∀ t : ↥selected,
                  definition73ContactNormal epsilon
                    ((terminalState tree d originalFixed input t.val).2 (atom t),
                      (p t).incomingPhasePair
                        (terminalState tree d originalFixed input t.val).1) = omega t) →
                (∀ original : ↥data.incidence.endEdges,
                  ‖(definition73GlueFixedPhase d data.incidence originalFixed input.1 original.val).2‖ ≤
                    X original) →
                (∀ original : data.incidence.Edge,
                  ‖(definition73GlueFixedPhase d data.incidence originalFixed input.1 original).2‖ ≤
                    L ^ Cv) →
                WithLp.toLp 2 (fun i => velocity (outputName.symm i).2
                  (F (outputName.symm i).2).val (outputName.symm i).1) ∈ Y := by
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR,
    disjoint, images⟩ :=
    ActualOverlapVelocityImage.exists_overlap_selected_velocity_image tree selected three
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint, ?_⟩
  intro d omega unit Cv L large threshold shapes X radiusOne
  dsimp only
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    images d omega unit Cv L large threshold shapes X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro presentations epsilon originalFixed input regular normalEq endBound allEdgeBound
  have selectedContact (t : ↥selected) :
      terminalState tree d originalFixed input t.val ∈
        (p t).definition73RegularContactStateSet epsilon := by
    have contact := terminal_regularContact_of_original tree d presentations epsilon
      originalFixed input regular t.val (atom t)
    rwa [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      (terminalWellFormed tree t.val).linePathWellFormed
      (terminalPresentations tree presentations t.val (atom t)) (p t) epsilon] at contact
  apply includes presentations originalFixed input
  · intro original kind
    simpa only [kind, definition73SerialOutput] using (regular original).2.2
  · intro t kind
    have output := (selectedContact t).2.2
    have first := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) output
    have second := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) output
    have equations := And.intro first second
    simp only [kind, definition73SerialOutput] at equations
    rw [normalEq t] at equations
    exact equations
  · intro t kind
    have output := (selectedContact t).2.2
    have first := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) output
    have second := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) output
    have equations := And.intro first second
    simp only [kind, definition73SerialOutput] at equations
    exact equations
  · exact endBound
  · intro terminal _outside edge
    rw [terminalState_phase_eq_original tree terminal edge d originalFixed input]
    exact allEdgeBound (terminalOriginalEdge tree terminal edge)

/-- The same image and radii on the actual original scheduled source.
The source supplies its own contact AE; no AE statement is transferred to
an angular or independent terminal measure. -/
theorem exists_scheduled_mixed_selected_velocity_image
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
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
                (epsilon : ℝ) (schedule : data.incidence.Definition73AtomLinearization),
                ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
                    (d := d) presentations epsilon,
                  let originalFixed := definition73RestrictFixedPhase d data.incidence state.1
                  let input : Definition73RealAssociatedVariables d data.incidence :=
                    (definition73RestrictStarPhase d data.incidence state.1, state.2)
                  let velocity := fun (t : ↥selected)
                    (edge : (terminalData tree t.val).incidence.Edge) =>
                    ((terminalState tree d originalFixed input t.val).1 edge).2
                (∀ t : ↥selected,
                  definition73ContactNormal epsilon
                    ((terminalState tree d originalFixed input t.val).2 (atom t),
                      (p t).incomingPhasePair
                        (terminalState tree d originalFixed input t.val).1) = omega t) →
                (∀ original : ↥data.incidence.endEdges,
                  ‖(state.1 original.val).2‖ ≤
                    X original) →
                (∀ original : data.incidence.Edge,
                  ‖(state.1 original).2‖ ≤
                    L ^ Cv) →
                WithLp.toLp 2 (fun i => velocity (outputName.symm i).2
                  (F (outputName.symm i).2).val (outputName.symm i).1) ∈ Y := by
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR,
    disjoint, images⟩ :=
    exists_actual_mixed_selected_velocity_image tree selected three
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint, ?_⟩
  intro d omega unit Cv L large threshold shapes X radiusOne
  dsimp only
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    images d omega unit Cv L large threshold shapes X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro presentations epsilon schedule
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    wellFormed.linePathWellFormed presentations epsilon] with state regular
  intro normalEq endBound allEdgeBound
  have reconstructed : definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1) = state.1 := by
    exact congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence
        (definition73RestrictFixedPhase d data.incidence state.1)).apply_symm_apply
          ⟨state.1, fun _ => rfl⟩)
  apply includes presentations epsilon
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
  · intro atom
    simpa only [reconstructed] using regular atom
  · exact normalEq
  · simpa only [reconstructed] using endBound
  · simpa only [reconstructed] using allEdgeBound

end

end Boltzmann.Estimates.Section92MixedVelocityImage
