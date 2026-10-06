module

public import Boltzmann.Estimates.CompatibleCutVelocityImage
public import Boltzmann.Estimates.ActualSelectedSourceContraction

/-!
# One measurable velocity image for genuine original selected sources


The actual singleton geometry is chosen before dimension and selected
normals. The SAME source contraction then supplies one measurable Y,
before source presentations, diameter, original fixed values or input.
Its volume retains the literal original-end radius product and the exact
bad-component logarithmic loss. Set L = |log epsilon| for the printed
application; the quantitative statement keeps L explicit and Cv real.

Original-end and bad-terminal EUCLIDEAN norm bounds imply the coordinate
box bounds used by the proved image theorem. No contraction, energy law,
phase alignment, source compatibility or chosen covering set is assumed.
The F output is the actual same-side free slot, with its complete original
star-injection and disjointness properties retained. Bad/empty components
are not discarded, and both flattened dimensions may be zero.

This is the actual original regular-contact source specialization of the
P9.9 image estimate. It does not establish a bare selected-only assignment
theorem, identify a physical Delta operator or apply the result to Q_M.
Only the selected normals are fixed; no all-node normal data are added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedVelocityImage

open MeasureTheory Set Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualCutTreeRegularContact
open scoped BigOperators ENNReal

noncomputable section

/-- Literal selected F readings of every compatible genuine source lie in
one measurable set chosen before that source, with the original explicit
anisotropic radius product and bad-component volume budget. -/
theorem exists_actual_selected_velocity_image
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
                (∀ t : ↥selected, (terminalData tree t.val).incidence.atomKind (atom t) = .C →
                  velocity t ((p t).topEdgeAtSlot 0) =
                    HardSphere.postVelocity (velocity t ((p t).bottomEdgeAtSlot 0))
                      (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t) ∧
                  velocity t ((p t).topEdgeAtSlot 1) =
                    HardSphere.postPartnerVelocity (velocity t ((p t).bottomEdgeAtSlot 0))
                      (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t)) →
                (∀ t : ↥selected, (terminalData tree t.val).incidence.atomKind (atom t) = .O →
                  velocity t ((p t).topEdgeAtSlot 0) = velocity t ((p t).bottomEdgeAtSlot 0) ∧
                  velocity t ((p t).topEdgeAtSlot 1) = velocity t ((p t).bottomEdgeAtSlot 1)) →
                (∀ original : ↥data.incidence.endEdges,
                  ‖(definition73GlueFixedPhase d data.incidence originalFixed input.1 original.val).2‖ ≤
                    X original) →
                (∀ (terminal : TerminalComponent tree), terminal ∉ selected →
                  ∀ edge : (terminalData tree terminal).incidence.Edge,
                    ‖((terminalState tree d originalFixed input terminal).1 edge).2‖ ≤ L ^ Cv) →
                WithLp.toLp 2 (fun i => velocity (outputName.symm i).2
                  (F (outputName.symm i).2).val (outputName.symm i).1) ∈ Y := by
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR,
    disjoint, contractions⟩ :=
    ActualSelectedSourceContraction.exists_actual_selected_source_contraction tree selected three
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint, ?_⟩
  intro d omega unit Cv L large threshold shapes X radiusOne
  dsimp only
  obtain ⟨P, contractive, readback⟩ := contractions d omega unit
  have positive (terminal : TerminalComponent tree) (member : terminal ∈ selected) :
      0 < (terminalData tree terminal).incidence.atomCount := by
    rw [one ⟨terminal, member⟩]
    exact Nat.zero_lt_one
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    CompatibleCutVelocityImage.exists_compatible_tagged_velocity_image_volume
      d Cv L large threshold tree selected positive shapes X radiusOne P contractive
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro presentations epsilon originalFixed input regular collision copies endBound badBound
  let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
    (terminalData tree terminal.val).incidence.Edge
  let Tagged := ↥data.incidence.endEdges ⊕ Bad
  let Coordinates := Fin d × Tagged
  let name := Fintype.equivFin Coordinates
  let gVelocity : Tagged → Velocity d := Sum.elim
    (fun original => (definition73GlueFixedPhase d data.incidence originalFixed input.1 original.val).2)
    (fun bad => ((terminalState tree d originalFixed input bad.1.val).1 bad.2).2)
  let x : EuclideanSpace ℝ (Fin (Fintype.card Coordinates)) :=
    WithLp.toLp 2 (fun i => gVelocity (name.symm i).2 (name.symm i).1)
  have normBound (target : Tagged) :
      ‖gVelocity target‖ ≤ Sum.elim X (fun _ : Bad => L ^ Cv) target := by
    cases target with
    | inl original => exact endBound original
    | inr bad => exact badBound bad.1.val bad.1.property bad.2
  have coordinate (z : Coordinates) : x (name z) = gVelocity z.2 z.1 := by
    change gVelocity (name.symm (name z)).2 (name.symm (name z)).1 = _
    rw [name.symm_apply_apply]
  have bounds (z : Coordinates) :
      |x (name z)| ≤ Sum.elim X (fun _ : Bad => L ^ Cv) z.2 := by
    rw [coordinate]
    have scalar : |gVelocity z.2 z.1| ≤ ‖gVelocity z.2‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gVelocity z.2) z.1
    exact scalar.trans (normBound z.2)
  have covered := includes x bounds
  have identity := readback presentations epsilon originalFixed input regular collision copies
  change P x = _ at identity
  rw [identity] at covered
  exact covered

end

end Boltzmann.Molecule.ActualSelectedVelocityImage
