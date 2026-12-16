module

public import Boltzmann.Estimates.CompatibleCutVelocityImage
public import Boltzmann.Estimates.CompatibleSelectedContraction
public import Boltzmann.Molecule.ActualOverlapCompatibleSource

/-!
# Uniform actual velocity image with only original overlap copies


This removes every original regular-contact/radial/C-scattering premise
from the actual P9.9 image consumer. Original O ordered phase copies
supply the derived global route; only the SELECTED printed C/O equations
and selected unit normals enter the homogeneous contraction. The actual
slot geometry and route precede all analytic assignments, and ONE Y is
chosen before presentations, original fixed values or integrated inputs.

The exact original-end radii, all bad-terminal edges, isolated empty
components, signed clocks and quantitative volume constants remain.
No readback/energy/P/Y conclusion or family of child diagonals is assumed.
The private contraction proof applies the existing kernel-space producer
to the newly proved overlap-source membership; the measurable image is
then the existing isometric tagged cover with Euclidean coordinate bounds.

Original O phase-copy equations still describe a source locus: their
realization for the paper's bare associated-variable convention or exact
vector-Dirac source is distinct. Arbitrary finite profile tuples need not
satisfy them. This is not full legal-operation/physical-Q/Delta closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOverlapVelocityImage

open MeasureTheory Set Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualCutTreeRegularContact ActualTerminalAllEdgeOrigin
open scoped BigOperators ENNReal

noncomputable section

/-- Actual geometry is chosen first, then one contraction for each fixed
selected normal family, uniformly over all original overlap-copy source inputs.
Its input and output are the literal terminal/source velocity readings. -/
private theorem exists_overlap_source_contraction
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
      let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
        (terminalData tree terminal.val).incidence.Edge
      let Input := ↥data.incidence.endEdges ⊕ Bad
      ∀ (d : ℕ) (omega : ↥selected → Velocity d), (∀ t, ‖omega t‖ = 1) →
        let inputName := Fintype.equivFin (Fin d × Input)
        let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
          (Fintype.equivFin (Fin d × ↥selected)).trans
            (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
        ∃ P : EuclideanSpace ℝ (Fin (Fintype.card (Fin d × Input))) →L[ℝ]
            EuclideanSpace ℝ (Fin (d * selected.card)),
          ‖P‖ ≤ 1 ∧
          ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
            (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
            (input : Definition73RealAssociatedVariables d data.incidence),
            let velocity := fun (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) =>
              ((terminalState tree d originalFixed input t.val).1 edge).2
            let gVelocity : Input → Velocity d := Sum.elim
              (fun original => (definition73GlueFixedPhase d data.incidence
                originalFixed input.1 original.val).2)
              (fun bad => ((terminalState tree d originalFixed input bad.1.val).1 bad.2).2)
            (∀ original : data.incidence.Atom, data.incidence.atomKind original = .O →
              (presentations original).outgoingPhasePair
                  (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
                (presentations original).incomingPhasePair
                  (definition73GlueFixedPhase d data.incidence originalFixed input.1)) →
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
            P (WithLp.toLp 2 (fun i => gVelocity (inputName.symm i).2 (inputName.symm i).1)) =
              WithLp.toLp 2 (fun i => velocity (outputName.symm i).2
                (F (outputName.symm i).2).val (outputName.symm i).1) := by
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR,
    disjoint, contractions⟩ :=
    CompatibleSelectedContraction.exists_actual_slots_and_compatible_contraction tree selected three
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint, ?_⟩
  dsimp only
  obtain ⟨route, injective, compatible⟩ :=
    ActualOverlapCompatibleSource.exists_injective_route_with_overlap_compatible_source
      tree selected atom p H R fixed (fun t j => (free t).2 j) injectR
  intro d omega unit
  obtain ⟨P, contractive, readback⟩ := contractions.2 route injective d omega unit
  refine ⟨P, contractive, ?_⟩
  intro presentations originalFixed input overlap collision copies
  let originalVelocity : data.incidence.Edge → Velocity d := fun edge =>
    (definition73GlueFixedPhase d data.incidence originalFixed input.1 edge).2
  have membership := compatible d omega presentations originalFixed input
    overlap collision copies
  have identity := readback ⟨originalVelocity, membership⟩
  let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
    (terminalData tree terminal.val).incidence.Edge
  let Input := ↥data.incidence.endEdges ⊕ Bad
  have terminalReader (terminal : TerminalComponent tree)
      (edge : (terminalData tree terminal).incidence.Edge) :
      originalVelocity (terminalOriginalEdge tree terminal edge) =
        ((terminalState tree d originalFixed input terminal).1 edge).2 :=
    (congrArg Prod.snd
      (terminalState_phase_eq_original tree terminal edge d originalFixed input)).symm
  have inputReader (target : Input) :
      originalVelocity (Sum.elim Subtype.val
        (fun bad : Bad => terminalOriginalEdge tree bad.1.val bad.2) target) =
      Sum.elim
        (fun original : ↥data.incidence.endEdges => (definition73GlueFixedPhase d
          data.incidence originalFixed input.1 original.val).2)
        (fun bad : Bad => ((terminalState tree d originalFixed input bad.1.val).1 bad.2).2)
        target := by
    cases target with
    | inl original => rfl
    | inr bad => exact terminalReader bad.1.val bad.2
  let name := Fintype.equivFin (Fin d × Input)
  let gName : Input → data.incidence.Edge := Sum.elim Subtype.val
    (fun bad : Bad => terminalOriginalEdge tree bad.1.val bad.2)
  let gVelocity : Input → Velocity d := Sum.elim
    (fun original => (definition73GlueFixedPhase d
      data.incidence originalFixed input.1 original.val).2)
    (fun bad : Bad => ((terminalState tree d originalFixed input bad.1.val).1 bad.2).2)
  have inputEq :
      WithLp.toLp 2 (fun i => originalVelocity (gName (name.symm i).2) (name.symm i).1) =
        WithLp.toLp 2 (fun i => gVelocity (name.symm i).2 (name.symm i).1) := by
    congr 1
    funext i
    exact congrArg (fun v : Velocity d => v (name.symm i).1)
      (inputReader (name.symm i).2)
  change P (WithLp.toLp 2
    (fun i => originalVelocity (gName (name.symm i).2) (name.symm i).1)) = _ at identity
  rw [inputEq] at identity
  simpa only [terminalReader] using identity

/-- Literal selected F readings of every overlap-compatible source lie in
one measurable set chosen before that source, with the original explicit
anisotropic radius product and bad-component volume budget. -/
theorem exists_overlap_selected_velocity_image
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
                (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
                (input : Definition73RealAssociatedVariables d data.incidence),
                let velocity := fun (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) =>
                  ((terminalState tree d originalFixed input t.val).1 edge).2
                (∀ original : data.incidence.Atom, data.incidence.atomKind original = .O →
                  (presentations original).outgoingPhasePair
                      (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
                    (presentations original).incomingPhasePair
                      (definition73GlueFixedPhase d data.incidence originalFixed input.1)) →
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
    exists_overlap_source_contraction tree selected three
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
  intro presentations originalFixed input overlap collision copies endBound badBound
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
  have identity := readback presentations originalFixed input overlap collision copies
  change P x = _ at identity
  rw [identity] at covered
  exact covered

end

end Boltzmann.Molecule.ActualOverlapVelocityImage
