module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryCoordinates
public import Boltzmann.Molecule.Definition75ConditionalKernelCarrier

/-!
# Exact conditional integration and atom-output history coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the fixed-bottom variables in (7.13).
The existing nonbottom-edge phases and all real atom times are reindexed
directly into the two ordered top phases and real time at each actual atom.
The index equivalence is obtained from the actual bottom/top-slot edge
decomposition. No edge cardinality identity substitutes for this map.

For every supplied bottom tuple, the resulting history is exactly the
atom-output block of the existing all-edge history chart after the existing
conditional gluing map. The inverse reconstructs those same nonbottom
coordinates, with all empty ends retained in the bottom parameter block.

These are exact measurable coordinates only. No ambient product-volume
identity is specialized to a fixed bottom fiber, and no volume preservation,
singular measure identity, chronological restriction, physical realization,
or global Delta product is asserted here. No schedule is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The two actual top slots at each atom are exactly the existing literal
nonbottom integration edges. Empty ends cannot enter this carrier. -/
def definition73TopSlotsEquivIntegrationEdge
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    (M.Atom × Fin 2) ≃ Definition75IntegrationEdge M :=
  Equiv.ofBijective
    (fun atomSlot ↦
      ⟨(presentations atomSlot.1).topEdgeAtSlot atomSlot.2,
        (presentations atomSlot.1).not_isBottomEnd_topEdgeAtSlot hpath atomSlot.2⟩)
    ⟨by
      intro first second heq
      exact RawIncidence.definition73TopEdgeAtSlot_injective hpath presentations
        (congrArg Subtype.val heq), by
      intro edge
      obtain ⟨address, haddress⟩ :=
        (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
          hpath presentations).surjective edge.1
      cases address with
      | inl bottom =>
          exfalso
          apply edge.2
          have hedge : bottom.1 = edge.1 := haddress
          exact hedge ▸ bottom.2
      | inr atomSlot =>
          exact ⟨atomSlot, Subtype.ext haddress⟩⟩

/-- The index map keeps the literal displayed top edge and slot order. -/
@[simp]
theorem definition73TopSlotsEquivIntegrationEdge_apply
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atomSlot : M.Atom × Fin 2) :
    (definition73TopSlotsEquivIntegrationEdge hpath presentations atomSlot).1 =
      (presentations atomSlot.1).topEdgeAtSlot atomSlot.2 := rfl

/-- Reindex the actual nonbottom integration phases and all real atom times
into one ordered phase-before-time local output at each actual atom. -/
def definition73ConditionalHistoryMeasurableEquiv
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Definition75IntegrationPhaseTimeConfiguration d M ≃ᵐ
      (M.Atom → Definition73LocalPhaseTimeOutput d) where
  toEquiv :=
    { toFun := fun phaseTimes atom ↦
        ((phaseTimes.1 (definition73TopSlotsEquivIntegrationEdge
            hpath presentations (atom, 0)),
          phaseTimes.1 (definition73TopSlotsEquivIntegrationEdge
            hpath presentations (atom, 1))), phaseTimes.2 atom)
      invFun := fun outputs ↦
        (fun edge ↦
          let atomSlot :=
            (definition73TopSlotsEquivIntegrationEdge hpath presentations).symm edge
          if atomSlot.2 = 0 then (outputs atomSlot.1).1.1
          else (outputs atomSlot.1).1.2,
          fun atom ↦ (outputs atom).2)
      left_inv := by
        intro phaseTimes
        apply Prod.ext
        · funext edge
          obtain ⟨atomSlot, rfl⟩ :=
            (definition73TopSlotsEquivIntegrationEdge hpath presentations).surjective edge
          rcases atomSlot with ⟨atom, slot⟩
          fin_cases slot <;> simp
        · rfl
      right_inv := by
        intro outputs
        funext atom
        simp }
  measurable_toFun := by
    apply Measurable.of_eval
    intro atom
    exact (((measurable_pi_apply (definition73TopSlotsEquivIntegrationEdge
        hpath presentations (atom, 0))).comp measurable_fst).prodMk
      ((measurable_pi_apply (definition73TopSlotsEquivIntegrationEdge
        hpath presentations (atom, 1))).comp measurable_fst)).prodMk
      ((measurable_pi_apply atom).comp measurable_snd)
  measurable_invFun := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro edge
      dsimp only
      by_cases hslot :
          ((definition73TopSlotsEquivIntegrationEdge hpath presentations).symm edge).2 = 0
      · simp only [ite_eq_left hslot]
        fun_prop
      · simp only [ite_eq_right hslot]
        fun_prop
    · fun_prop

/-- Every output coordinate is the original first top edge, second top
edge, and real atom time, in that exact order. -/
theorem definition73ConditionalHistoryMeasurableEquiv_apply
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (phaseTimes : Definition75IntegrationPhaseTimeConfiguration d M) :
    definition73ConditionalHistoryMeasurableEquiv hpath presentations phaseTimes =
      fun atom ↦
        ((phaseTimes.1 (definition73TopSlotsEquivIntegrationEdge
            hpath presentations (atom, 0)),
          phaseTimes.1 (definition73TopSlotsEquivIntegrationEdge
            hpath presentations (atom, 1))), phaseTimes.2 atom) := rfl

/-- At every given bottom tuple, the direct conditional chart is exactly
the atom-output history of the original state reconstructed by gluing. -/
theorem definition73ConditionalHistoryMeasurableEquiv_eq_history_glue
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (phaseTimes : Definition75IntegrationPhaseTimeConfiguration d M) :
    definition73ConditionalHistoryMeasurableEquiv hpath presentations phaseTimes =
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (definition75GlueBottomIntegration bottom phaseTimes)).2 := by
  have hcoordinates := congrArg Prod.snd
    (definition75GlueBottomIntegration_coordinates bottom phaseTimes)
  funext atom
  apply Prod.ext
  · apply Prod.ext
    · change phaseTimes.1 (definition73TopSlotsEquivIntegrationEdge
          hpath presentations (atom, 0)) =
        (definition75GlueBottomIntegration bottom phaseTimes).1
          ((presentations atom).topEdgeAtSlot 0)
      exact (congrArg
        (fun coordinates : Definition75IntegrationPhaseTimeConfiguration d M ↦
          coordinates.1 (definition73TopSlotsEquivIntegrationEdge
            hpath presentations (atom, 0))) hcoordinates).symm
    · change phaseTimes.1 (definition73TopSlotsEquivIntegrationEdge
          hpath presentations (atom, 1)) =
        (definition75GlueBottomIntegration bottom phaseTimes).1
          ((presentations atom).topEdgeAtSlot 1)
      exact (congrArg
        (fun coordinates : Definition75IntegrationPhaseTimeConfiguration d M ↦
          coordinates.1 (definition73TopSlotsEquivIntegrationEdge
            hpath presentations (atom, 1))) hcoordinates).symm
  · change phaseTimes.2 atom =
      (definition75GlueBottomIntegration bottom phaseTimes).2 atom
    exact (congrArg
      (fun coordinates : Definition75IntegrationPhaseTimeConfiguration d M ↦
        coordinates.2 atom) hcoordinates).symm

/-- Inverting the conditional chart agrees with restricting the exact
all-edge history reconstruction for every supplied bottom tuple. -/
theorem definition73ConditionalHistoryMeasurableEquiv_symm_eq_restrict_history
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) :
    (definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm outputs =
      definition75RestrictIntegrationPhaseTime
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)) := by
  let state :=
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm (bottom, outputs)
  have hbottom : definition73BottomEndPhaseRestriction state.1 = bottom := by
    exact congrArg Prod.fst
      (definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates
        hpath presentations (bottom, outputs))
  apply (definition73ConditionalHistoryMeasurableEquiv hpath presentations).injective
  rw [MeasurableEquiv.apply_symm_apply,
    definition73ConditionalHistoryMeasurableEquiv_eq_history_glue
      hpath presentations bottom]
  change outputs = (definition73AtomOutputHistoryMeasurableEquiv hpath presentations
    (definition75GlueBottomIntegration bottom
      (definition75RestrictIntegrationPhaseTime state))).2
  rw [definition75GlueBottomIntegration_restrict bottom state hbottom]
  exact (congrArg Prod.snd
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).apply_symm_apply
      (bottom, outputs))).symm

end

end Boltzmann.Molecule
