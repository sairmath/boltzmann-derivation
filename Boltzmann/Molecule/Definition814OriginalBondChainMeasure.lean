module

public import Boltzmann.Molecule.Definition814DiracCopyChain
public import Boltzmann.Molecule.Cutting.OvSegmentBondCoordinates

/-!
# Proposition 8.14: normalized chain on the original bond carrier

The finite implementation of the literal residual-Dirac chain is transported
by an explicit coordinate bijection. Its value is then proved to be the
diagonal pushforward of ONE original phase-space volume on the same original
bond subtype. Neither the chain nor its transport is defined by that desired
diagonal value. The coordinate reader and the original high-to-low ordering
are retained explicitly.

Only the nonempty bond-chain case is asserted here. Empty bond carriers have
the already proved coordinate equivalence, but no spurious free root variable
is integrated for them. Mixed atom selection provides nonemptiness separately.
Other local contact factors, inherited ends and the actual Definition 8.12(3)
assignments remain outside this local normalization statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d n : ℕ} {I : Type*}

/-- Restore the exact original coordinate named by a finite enumeration. -/
def definition814ChainCoordinateReader (order : Fin (n + 1) ≃ I)
    (phases : Fin (n + 1) → PhasePoint d) : I → PhasePoint d :=
  fun edge => phases (order.symm edge)

/-- The exact coordinate reader is measurable without regular-state premises. -/
theorem measurable_definition814ChainCoordinateReader
    (order : Fin (n + 1) ≃ I) :
    Measurable (definition814ChainCoordinateReader (d := d) order) := by
  exact measurable_pi_iff.mpr fun edge => measurable_pi_apply (order.symm edge)

/-- The coordinate permutation preserves native product phase-space volume.
This justifies its normalization independently of the singular chain. -/
theorem measurePreserving_definition814ChainCoordinateReader [Fintype I]
    (order : Fin (n + 1) ≃ I) :
    MeasurePreserving (definition814ChainCoordinateReader (d := d) order)
      (volume : Measure (Fin (n + 1) → PhasePoint d))
      (volume : Measure (I → PhasePoint d)) := by
  have sameReader : definition814ChainCoordinateReader (d := d) order =
      (MeasurableEquiv.piCongrLeft (fun _ : I => PhasePoint d) order :
        (Fin (n + 1) → PhasePoint d) → (I → PhasePoint d)) := by
    funext phases edge
    obtain ⟨index, rfl⟩ := order.surjective edge
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp only [definition814ChainCoordinateReader, Equiv.symm_apply_apply]
  rw [sameReader]
  exact volume_measurePreserving_piCongrLeft (fun _ : I => PhasePoint d) order

/-- Transport of the independently constructed residual-Dirac chain. -/
def definition814ChainMeasureOnCarrier (order : Fin (n + 1) ≃ I) :
    Measure (I → PhasePoint d) :=
  (definition814CopyChainMeasure d n).map (definition814ChainCoordinateReader order)

/-- Exact normalization on the same original finite carrier, not just equality
of support sets. Values and all original coordinates are preserved. -/
theorem definition814ChainMeasureOnCarrier_eq_diagonal
    (order : Fin (n + 1) ≃ I) :
    definition814ChainMeasureOnCarrier (d := d) order =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d => fun _ : I => root) := by
  rw [definition814ChainMeasureOnCarrier, definition814CopyChainMeasure_eq_diagonal]
  have constantMeasurable : Measurable
      (fun root : PhasePoint d => fun _ : Fin (n + 1) => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  calc
    _ = (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          definition814ChainCoordinateReader order (fun _ : Fin (n + 1) => root)) :=
      Measure.map_map (measurable_definition814ChainCoordinateReader order) constantMeasurable
    _ = _ := rfl

/-- The same original test is evaluated on the unchanged constant phases;
infinite lower-integral values are retained. -/
theorem lintegral_definition814ChainMeasureOnCarrier
    (order : Fin (n + 1) ≃ I) {Q : (I → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ phases, Q phases ∂definition814ChainMeasureOnCarrier order =
      ∫⁻ root : PhasePoint d, Q (fun _ => root) := by
  rw [definition814ChainMeasureOnCarrier_eq_diagonal]
  exact lintegral_map hQ (measurable_pi_iff.mpr fun _ => measurable_id)

end

namespace RawIncidence.OvSegment

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}

/-- Successor-length coordinates identify the exact original bond subtype.
The equality only identifies two finite index types; it adds no mathematical
condition beyond the displayed count. -/
def chainBondIndexEquiv (segment : M.OvSegment) (n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1) :
    Fin (n + 1) ≃ OriginalBond segment :=
  (Equiv.cast (congrArg Fin lengthEq.symm)).trans (bondIndexEquiv segment)

/-- The restored coordinate at an original bond is the corresponding
coordinate in the original high-to-low list, with only a length cast. -/
theorem chainBondIndexEquiv_val (segment : M.OvSegment) (n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (index : Fin (n + 1)) :
    (chainBondIndexEquiv segment n lengthEq index).val.val =
      (bondEdgesHighToLow segment).get
        ((Equiv.cast (congrArg Fin lengthEq.symm)) index) := rfl

/-- The literal residual chain transported to the SAME original segment
bonds has exact one-root phase-volume normalization. -/
theorem chainMeasureOnOriginalBonds_eq_diagonal
    (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1) :
    definition814ChainMeasureOnCarrier (d := d)
        (chainBondIndexEquiv segment n lengthEq) =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d => fun _ : OriginalBond segment => root) :=
  definition814ChainMeasureOnCarrier_eq_diagonal
    (chainBondIndexEquiv segment n lengthEq)

/-- Any nonempty original bond carrier admits the exact successor-length
chain presentation, derived using its true length rather than assumed. -/
theorem exists_chainBondIndexEquiv_of_nonempty
    (segment : M.OvSegment) (nonempty : segment.bondsInSegment.Nonempty) :
    ∃ n : ℕ, ∃ _ : (bondEdgesHighToLow segment).length = n + 1,
      Nonempty (Fin (n + 1) ≃ OriginalBond segment) := by
  have positive : 0 < (bondEdgesHighToLow segment).length := by
    rw [length_bondEdgesHighToLow]
    exact Finset.card_pos.mpr nonempty
  refine ⟨(bondEdgesHighToLow segment).length - 1, ?_, ?_⟩
  · omega
  · exact ⟨chainBondIndexEquiv segment _ (by omega)⟩

end
end RawIncidence.OvSegment
end Boltzmann.Molecule
