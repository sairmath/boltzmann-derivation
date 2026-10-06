module

public import Boltzmann.Molecule.Definition73RawBottomBoundaryKernel

/-!
# Exact bottom and atom-output history coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. Every literal edge is either an actual bottom end
or one of the two top-output slots of a unique actual atom. The existing
edge equivalence therefore splits the all-edge/real-time state into all
bottom phases and one phase-before-time local output at each atom.

The forward chart is exactly the existing bottom restriction and atom
kernel-output readers. Its inverse uses the actual bottom/top-slot edge
address, not an independent incoming phase for each atom. Empty bottom
ends remain present. The chart requires the existing path certificate and
literal branch-presentation family, but no schedule or event hypothesis.

Only measurable coordinates and exact reconstruction are established here.
There is no volume identity, history measure, factorization of distributions,
time restriction, physical realization, or identification of the paper's
Delta product or associated operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private def atomOutputHistoryDecode
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge ↦
    match (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
        hpath presentations).symm edge with
    | .inl bottom => history.1 bottom
    | .inr atomSlot =>
      if atomSlot.2 = 0 then (history.2 atomSlot.1).1.1
      else (history.2 atomSlot.1).1.2,
    fun atom ↦ (history.2 atom).2)

/-- Literal all-edge phases and all atom times are measurably equivalent
to all bottom phases and each actual atom's ordered outgoing pair and time.
Shared bond phases occur once, at their unique generating top-output slot. -/
def definition73AtomOutputHistoryMeasurableEquiv
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Definition73AllEdgeRealAssociatedVariables d M ≃ᵐ
      Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) where
  toEquiv :=
    { toFun := fun state ↦
        (definition73BottomEndPhaseRestriction state.1,
          fun atom ↦ (presentations atom).kernelOutputCoordinates state)
      invFun := atomOutputHistoryDecode hpath presentations
      left_inv := by
        intro state
        apply Prod.ext
        · funext edge
          obtain ⟨address, rfl⟩ :=
            (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
              hpath presentations).surjective edge
          cases address with
          | inl bottom =>
            simp [atomOutputHistoryDecode, definition73BottomEndPhaseRestriction]
          | inr atomSlot =>
            rcases atomSlot with ⟨atom, slot⟩
            simp only [atomOutputHistoryDecode, Equiv.symm_apply_apply]
            fin_cases slot <;>
              simp [
                RawIncidence.Definition73AtomBranchPresentation.kernelOutputCoordinates,
                RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair]
        · rfl
      right_inv := by
        intro history
        apply Prod.ext
        · funext bottom
          change (atomOutputHistoryDecode hpath presentations history).1 bottom.1 =
            history.1 bottom
          simp [atomOutputHistoryDecode]
        · funext atom
          apply Prod.ext
          · apply Prod.ext
            · change (atomOutputHistoryDecode hpath presentations history).1
                ((presentations atom).topEdgeAtSlot 0) = (history.2 atom).1.1
              simp only [atomOutputHistoryDecode]
              rw [RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_symm_topSlot
                hpath presentations (atom, 0)]
              simp
            · change (atomOutputHistoryDecode hpath presentations history).1
                ((presentations atom).topEdgeAtSlot 1) = (history.2 atom).1.2
              simp only [atomOutputHistoryDecode]
              rw [RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_symm_topSlot
                hpath presentations (atom, 1)]
              simp
          · rfl }
  measurable_toFun :=
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst).prodMk
      (Measurable.of_eval fun atom ↦
        (presentations atom).measurable_kernelOutputCoordinates)
  measurable_invFun := by
    unfold atomOutputHistoryDecode
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro edge
      cases (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
          hpath presentations).symm edge with
      | inl bottom => fun_prop
      | inr atomSlot =>
        by_cases hslot : atomSlot.2 = 0
        · simp only [ite_eq_left hslot]
          fun_prop
        · simp only [ite_eq_right hslot]
          fun_prop
    · fun_prop

/-- Both forward blocks are the original source readers, with the full
literal atom carrier and original ordered phase-before-time convention. -/
theorem definition73AtomOutputHistoryMeasurableEquiv_apply
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73AtomOutputHistoryMeasurableEquiv hpath presentations state =
      (definition73BottomEndPhaseRestriction state.1,
        fun atom ↦ (presentations atom).kernelOutputCoordinates state) := rfl

/-- The inverse reconstructs the exact original edge carrier by its
bottom/top-slot address and reads each original atom's supplied time. -/
theorem definition73AtomOutputHistoryMeasurableEquiv_symm_apply
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history =
      (fun edge ↦
        match (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
            hpath presentations).symm edge with
        | .inl bottom => history.1 bottom
        | .inr atomSlot =>
          if atomSlot.2 = 0 then (history.2 atomSlot.1).1.1
          else (history.2 atomSlot.1).1.2,
        fun atom ↦ (history.2 atom).2) := rfl

/-- Reconstructing from all literal bottom and atom-output readers recovers
the complete original state, not merely its coordinates on a support set. -/
theorem definition73AtomOutputHistoryMeasurableEquiv_reconstruct
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (definition73BottomEndPhaseRestriction state.1,
        fun atom ↦ (presentations atom).kernelOutputCoordinates state) = state :=
  (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm_apply_apply state

/-- Every supplied history is recovered by the original source readers
after reconstruction; no local-contact constraint on that history is used. -/
theorem definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    let state := (definition73AtomOutputHistoryMeasurableEquiv
      hpath presentations).symm history
    (definition73BottomEndPhaseRestriction state.1,
      fun atom ↦ (presentations atom).kernelOutputCoordinates state) = history :=
  (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).apply_symm_apply history

end

end Boltzmann.Molecule
