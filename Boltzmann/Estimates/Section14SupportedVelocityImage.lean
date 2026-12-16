module

public import Boltzmann.Estimates.ActualSelectedVelocityImage
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalShapes

/-!
# P9.9 on the same supported Section 14 tally input

Choose the actual Three terminals outside the reserved gain terminals of
one complete allowed tally. The existing P9.9 factory supplies its SAME
slots, source contraction and measurable velocity image. Original q
contact and velocity support provide all native copy equations and bad
terminal velocity bounds. Original end radii, exact logarithmic loss and
empty components remain. Only the selected collision normals are fixed.
Consumer: the actual localized qCase estimate in (14.28), P6.1/Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14SupportedVelocityImage
open Classical MeasureTheory HardSphere RawIncidence
open RawIncidence.Definition73AtomBranchPresentation
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalStarOrigin ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws
open scoped BigOperators ENNReal
noncomputable section

/-- The existing P9.9 volume bound applies to the literal supported input
of the actual tally, without native shape, copy or velocity premises. -/
theorem exists_tally_supported_velocity_image
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    ∀ excluded : Finset (TerminalComponent tree),
    let selected := (Finset.univ.filter fun terminal : TerminalComponent tree =>
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) \ excluded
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
                (epsilon : ℝ) (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
                (∀ state, q state ≠ 0 → ∀ original,
                  state ∈ (presentations original).definition73RegularContactStateSet epsilon) →
                (∀ state, q state ≠ 0 →
                  (∀ original : ↥data.incidence.endEdges, ‖(state.1 original.val).2‖ ≤ X original) ∧
                  ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L ^ Cv) →
                ∀ state, q state ≠ 0 →
                let value := fun t : ↥selected =>
                  terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) t.val
                let velocity := fun (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) =>
                  ((value t).1 edge).2
                (∀ t : ↥selected, (terminalData tree t.val).incidence.atomKind (atom t) = .C →
                  definition73ContactNormal epsilon
                    ((value t).2 (atom t), (p t).incomingPhasePair (value t).1) = omega t) →
                WithLp.toLp 2 (fun i => velocity (outputName.symm i).2
                  (F (outputName.symm i).2).val (outputName.symm i).1) ∈ Y := by
  intro tree excluded selected
  have three (terminal : TerminalComponent tree) (member : terminal ∈ selected) :
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp member).1).2
  have allowed (terminal : TerminalComponent tree) :
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0 := by
    have shape := q1217_actual_tally_terminal_shapes data wf regular T start shapes terminal
    rcases shape with empty | two | three | four | pair
    · right
      have card := congrArg Finset.card empty
      simpa only [Finset.card_univ, Finset.card_empty, RawIncidence.Atom, Identity.card] using card
    · exact Or.inl (Or.inl two)
    · exact Or.inl (Or.inr (Or.inl three))
    · exact Or.inl (Or.inr (Or.inr (Or.inl four)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl pair.1))))
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint, factory⟩ :=
    ActualSelectedVelocityImage.exists_actual_selected_velocity_image tree selected three
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint, ?_⟩
  intro d omega unit Cv L large threshold X radiusOne
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    factory d omega unit Cv L large threshold (fun terminal _ => allowed terminal) X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro presentations epsilon q contacts support state nonzero value velocity normals
  have glued : definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1) = state.1 :=
    congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence
        (definition73RestrictFixedPhase d data.incidence state.1)).apply_symm_apply
          ⟨state.1, fun _ => rfl⟩)
  have nativeContact (terminal : ↥selected) :
      value terminal ∈ (p terminal).definition73RegularContactStateSet epsilon := by
    rw [definition73RegularContactStateSet_eq_of_presentation
      (terminalWellFormed tree terminal.val).linePathWellFormed (p terminal)
      (terminalPresentations tree presentations terminal.val (atom terminal)) epsilon]
    exact terminal_regularContact_of_allEdge tree d presentations epsilon state
      (contacts state nonzero) terminal.val (atom terminal)
  apply includes presentations epsilon (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
  · simpa only [glued] using contacts state nonzero
  · intro terminal kind
    have output := (nativeContact terminal).2.2
    have normal := normals terminal kind
    change ((p terminal).outgoingPhasePair (value terminal).1).1.2 =
        postVelocity ((p terminal).incomingPhasePair (value terminal).1).1.2
          ((p terminal).incomingPhasePair (value terminal).1).2.2 (omega terminal) ∧
      ((p terminal).outgoingPhasePair (value terminal).1).2.2 =
        postPartnerVelocity ((p terminal).incomingPhasePair (value terminal).1).1.2
          ((p terminal).incomingPhasePair (value terminal).1).2.2 (omega terminal)
    constructor
    · simpa only [kind, definition73SerialOutput, normal] using
        congrArg (fun pair => pair.1.2) output
    · simpa only [kind, definition73SerialOutput, normal] using
        congrArg (fun pair => pair.2.2) output
  · intro terminal kind
    have copies : (p terminal).outgoingPhasePair (value terminal).1 =
        (p terminal).incomingPhasePair (value terminal).1 := by
      simpa only [kind, definition73SerialOutput] using (nativeContact terminal).2.2
    exact ⟨congrArg (fun pair => pair.1.2) copies, congrArg (fun pair => pair.2.2) copies⟩
  · simpa only [glued] using (support state nonzero).1
  · intro terminal _ edge
    have reader := terminalState_phase_eq_original tree terminal edge d
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2)
    rw [glued] at reader
    rw [reader]
    exact (support state nonzero).2 _

end
end Boltzmann.Molecule.Section14SupportedVelocityImage
