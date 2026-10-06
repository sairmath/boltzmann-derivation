module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryCoordinates

/-!
# Definition 7.3: exact ambient volume in atom-output history coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.6),
printed page 64, and the conditional coordinate construction in Proposition
7.5, printed pages 65--67.

The literal all-edge phase volume and all-real-atom-time volume are ordinary
finite products. Reindexing the actual edge carrier into bottom ends and
unique atom top slots, packing each pair of slots, and interleaving each
atom's time preserve those exact volumes with scalar one. The Fin-2 packing
is proved by an explicit sum-index equivalence and existing finite-product
measure theorems, not by an unproved volume rule for currying.

The full result concerns the exact measurable chart with the original
bottom restriction and atom output readers. All bottom ends, including empty
ends, are retained. The empty atom carrier and every natural dimension are
allowed. The only molecule premises are the existing line-path certificate
and literal presentation family; no schedule or contact is needed.

This is an AMBIENT product-volume identity, not a replacement of the actual
singular regular joint measure by volume. It does not identify the product
of the paper's Delta distributions, integrate arbitrary fixed-end parameters,
discard time endpoints, or prove a physical-indicator formula.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

private def atomSumEquivSlot (A : Type*) : A ⊕ A ≃ A × Fin 2 where
  toFun
    | .inl atom => (atom, 0)
    | .inr atom => (atom, 1)
  invFun pair := if pair.2 = 0 then .inl pair.1 else .inr pair.1
  left_inv := by
    intro atom
    cases atom <;> simp
  right_inv := by
    rintro ⟨atom, slot⟩
    fin_cases slot <;> simp

/-- Packing the two actual slots of each atom into an ordered phase pair
preserves ordinary finite-product phase volume exactly, with no factor of
two or atom-count normalization. -/
theorem measurePreserving_definition73AtomSlotPhasePairs
    (M : RawIncidence) (d : ℕ) :
    MeasurePreserving
      (fun phases : M.Atom × Fin 2 → PhasePoint d ↦
        fun atom ↦ (phases (atom, 0), phases (atom, 1)))
      (volume : Measure (M.Atom × Fin 2 → PhasePoint d))
      (Measure.pi fun _ : M.Atom ↦
        (volume : Measure (PhasePoint d × PhasePoint d))) := by
  have hindex := MeasurePreserving.symm _
    (volume_measurePreserving_piCongrLeft
      (fun _ : M.Atom × Fin 2 ↦ PhasePoint d) (atomSumEquivSlot M.Atom))
  have hsplit := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : M.Atom ⊕ M.Atom ↦ PhasePoint d)
  have hpair := MeasurePreserving.symm _
    (volume_measurePreserving_arrowProdEquivProdArrow
      (PhasePoint d) (PhasePoint d) M.Atom)
  have hmeasurable : Measurable
      (fun phases : M.Atom × Fin 2 → PhasePoint d ↦
        fun atom ↦ (phases (atom, 0), phases (atom, 1))) := by
    apply measurable_pi_lambda
    intro atom
    exact (measurable_pi_apply (atom, 0)).prodMk (measurable_pi_apply (atom, 1))
  refine (hpair.comp (hsplit.comp hindex)).congr hmeasurable ?_
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

-- Expose the already finite literal bottom-end subtype for its ordinary
-- finite-product phase volume in the full chart below.
attribute [local instance] Fintype.ofFinite

/-- The exact all-edge/time history chart has ambient Jacobian one. Its
target is ordinary volume on every bottom phase times the finite product
of the original phase-pair/real-time local output volumes. This does not
assert any equality between that ambient measure and a contact kernel. -/
theorem measurePreserving_definition73AtomOutputHistoryMeasurableEquiv
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    MeasurePreserving (definition73AtomOutputHistoryMeasurableEquiv (d := d)
      hpath presentations)
      ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M)))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (Measure.pi fun _ : M.Atom ↦
          (volume : Measure (Definition73LocalPhaseTimeOutput d)))) := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (M.Atom × Fin 2 → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73AllEdgePhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition73RealAtomTimes M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d)).prod
      (volume : Measure (PhasePoint d)))
    infer_instance
  letI : SigmaFinite (Measure.pi fun _ : M.Atom ↦
      (volume : Measure (PhasePoint d × PhasePoint d))) := Measure.pi.sigmaFinite _
  have hindex := MeasurePreserving.symm _
    (volume_measurePreserving_piCongrLeft (fun _ : M.Edge ↦ PhasePoint d)
      (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots hpath presentations))
  have hsplit := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : M.BottomEnd ⊕ (M.Atom × Fin 2) ↦ PhasePoint d)
  have hpair := (MeasurePreserving.id
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).prod
    (measurePreserving_definition73AtomSlotPhasePairs M d)
  have hphase : MeasurePreserving
      (fun phases : Definition73AllEdgePhaseConfiguration d M ↦
        (definition73BottomEndPhaseRestriction phases,
          fun atom ↦ (presentations atom).outgoingPhasePair phases))
      (volume : Measure (Definition73AllEdgePhaseConfiguration d M))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (Measure.pi fun _ : M.Atom ↦
          (volume : Measure (PhasePoint d × PhasePoint d)))) := by
    have hmeasurable : Measurable
        (fun phases : Definition73AllEdgePhaseConfiguration d M ↦
          (definition73BottomEndPhaseRestriction phases,
            fun atom ↦ (presentations atom).outgoingPhasePair phases)) :=
      measurable_definition73BottomEndPhaseRestriction.prodMk
        (measurable_pi_lambda _ fun atom ↦ (presentations atom).measurable_outgoingPhasePair)
    refine (hpair.comp (hsplit.comp hindex)).congr hmeasurable ?_
    exact Filter.Eventually.of_forall (fun _ ↦ rfl)
  have hassoc := measurePreserving_prodAssoc
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
    (Measure.pi fun _ : M.Atom ↦ (volume : Measure (PhasePoint d × PhasePoint d)))
    (volume : Measure (Definition73RealAtomTimes M))
  have htimePairs := MeasurePreserving.symm _
    (volume_measurePreserving_arrowProdEquivProdArrow
      (PhasePoint d × PhasePoint d) ℝ M.Atom)
  have hinterleave := (MeasurePreserving.id
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))).prod htimePairs
  have hwithTime := hphase.prod
    (MeasurePreserving.id (volume : Measure (Definition73RealAtomTimes M)))
  refine (hinterleave.comp (hassoc.comp hwithTime)).congr
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable ?_
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

end

end Boltzmann.Molecule
