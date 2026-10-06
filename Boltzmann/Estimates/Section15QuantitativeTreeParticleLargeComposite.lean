module

public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeCore
public import Boltzmann.Molecule.Cutting.Section15QuantitativeParticleLarge

/-!
# Section 15 tree, file 12: nonempty top, size certificate and composite

Locked source: arXiv:2408.07818v3, printed page 178 (the particle-large
alternative of (3.7)) and Definition 3.20(4) (printed page 32).

* (A1-cap) Under the root cap `s ≤ Λℓ` the top layer has an atom.  If it had
  none, `ρ(Mℓ) = 0` would leave the particle alternative `Λℓ < |p(Mℓ)|` of
  (3.7), while every line of `p(Mℓ)` would be an atom-free line of the top,
  hence a root by the top clause, so `|p(Mℓ)| ≤ s ≤ Λℓ`.
* (Size) In the particle-large alternative `Λℓ < |p(Mℓ)| ≤ 2|Mℓ| + (s − κ)`
  (main's `card_linesOccurringAt_le` and
  `inducedEmptyLinesAt_top_eq_rootLinesAvoidingTop`, both for any
  well-formed molecule data), hence `Λℓ < 2|M°| + s`, as `M°` keeps every
  atom of `M`.
* (A5-PL) The removal keeps the core clauses (R5-core), the top of `M°` is
  that of `M`, the selection exists (A1), `M°^{+j}` is qualified (A3-core),
  and the counts are those of A5.  The corrected (7.1) of `M°^{+j}` is
  `ρ' + s(M°) + R_top + j ≥ ρ' + κ`, because the `κ` top-meeting roots are
  roots of `M°`.

Nonclaims: no Proposition 9.7 output is produced or assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

noncomputable section

/-- The root number of Proposition 9.7 is Definition 3.6's `|M|_r`. -/
theorem rootCard_eq_rootLineNumber (source : InitialGainMolecule) :
    Proposition97Blueprint.rootCard source = source.molecule.data.layers.rootLineNumber := by
  unfold Proposition97Blueprint.rootCard LayerData.rootLineNumber
  rw [LayerData.linesCrossingAt_top_eq_rootLines]

/-! ## A1-cap -/

/-- Target A1-cap. -/
theorem topNonemptyOfRootCap : TopNonemptyOfRootCap := by
  intro parameters source clauses rootCap
  by_contra empty
  rw [Finset.not_nonempty_iff_eq_empty] at empty
  have large : parameters.clusterCap parameters.ell <
      (source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top).card := by
    rcases clauses.top.2.2.2.2 with particles | recollisions
    · exact particles
    · rw [empty, recollisionNumber_empty] at recollisions
      omega
  have count := source.molecule.data.card_linesOccurringAt_le source.molecule.wellFormed
    source.molecule.data.layers.bounds.top
  rw [source.molecule.data.inducedEmptyLinesAt_top_eq_rootLinesAvoidingTop clauses.top.1.2,
    empty, Finset.card_empty] at count
  have split := source.molecule.data.card_rootLinesAvoidingTop_add_card_rootLinesMeetingTop
  have roots := rootCard_eq_rootLineNumber source
  omega

/-! ## The size certificate -/

/-- In the particle-large alternative, `Λℓ < 2|M°| + s`, for any
Definition 3.20 parameters. -/
theorem clusterCap_lt_two_mul_atomCount_add_rootCard
    (parameters : MoleculeData.Definition320Parameters) (source : InitialGainMolecule)
    (clauses : TruncationCountClauses parameters source)
    (small : ¬ (parameters.recollisionCap : ℤ) <
      source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)) :
    parameters.clusterCap parameters.ell <
      2 * (removal source).molecule.data.incidence.atomCount +
        Proposition97Blueprint.rootCard source := by
  have large : parameters.clusterCap parameters.ell <
      (source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top).card :=
    clauses.top.2.2.2.2.resolve_right small
  have count := source.molecule.data.card_linesOccurringAt_le source.molecule.wellFormed
    source.molecule.data.layers.bounds.top
  rw [source.molecule.data.inducedEmptyLinesAt_top_eq_rootLinesAvoidingTop clauses.top.1.2] at count
  have atoms := source.molecule.data.card_atomsAt_le_atomCount source.molecule.data.layers.bounds.top
  have split := source.molecule.data.card_rootLinesAvoidingTop_add_card_rootLinesMeetingTop
  have roots := rootCard_eq_rootLineNumber source
  have same := removal_atomCount source
  omega

/-- Target Size. -/
theorem particleLargeSize : ParticleLargeSize := by
  intro parameters ell source clauses small
  exact clusterCap_lt_two_mul_atomCount_add_rootCard (parameters.fParameters ell) source clauses
    small

/-! ## A5-PL -/

/-- Target A5-PL. -/
theorem particleLargeComposite : ParticleLargeComposite := by
  intro parameters ell source clauses lowerD rootCap noTwo regular
  have removedClauses := removalCoreClauses _ source (truncationCoreClauses_of_count clauses)
  have removedD := removalClauseD (parameters.fParameters ell) source clauses.highest lowerD
  have nonempty : ((removal source).molecule.data.layers.atomsAt
      (removal source).molecule.data.layers.bounds.top).Nonempty := by
    obtain ⟨atom, member⟩ := topNonemptyOfRootCap (parameters.fParameters ell) source clauses rootCap
    obtain ⟨kept, rfl⟩ := (removalAtomOf_bijective source).2 atom
    exact ⟨kept, (removal_mem_atomsAt_iff source kept _).mpr member⟩
  obtain ⟨selection⟩ := artificialSelection_exists (removal source) nonempty
  refine ⟨selection, artificialRoot_qualified_core parameters ell (removal source) selection
    removedClauses removedD (removal_isoLines_eq_empty source) (removal_noTwoOvSegments source noTwo)
    (removal_regularLinkQualification source regular), ?_, ?_, ?_, ?_⟩
  · have artificial := artificial_rootCard (selection.chosenTopLines (removal source))
    have removed := removal_rootCard source
    have kappa := removal_truncationTopKappa source
    have card := selection.card_eq
    rw [kappa] at card
    omega
  · rw [artificial_truncationLowerRho (selection.chosenTopLines (removal source)),
      removal_truncationLowerRho]
  · rw [artificial_definition71Rho (selection.chosenTopLines (removal source)),
      definition71Rho_eq_truncationLowerRho, removal_truncationLowerRho]
    have kappa := removal_truncationTopKappa source
    have kappaLe : truncationTopKappa (removal source) ≤
        (removal source).molecule.layerCrossingNumber
          (removal source).molecule.data.layers.bounds.top := by
      unfold truncationTopKappa LabeledMolecule.layerCrossingNumber
      rw [LayerData.linesCrossingAt_top_eq_rootLines]
      convert Finset.card_filter_le _ _
    omega
  · rw [artificial_definition71Rho (selection.chosenTopLines (removal source)),
      definition71Rho_eq_truncationLowerRho, removal_truncationLowerRho]
    have bound := removal_rootCard_le source
    have card := selection.card_eq
    have recollision := clauses.top.2.2.2.1
    have topRank : ((removal source).molecule.layerRecollisionNumber
        (removal source).molecule.data.layers.bounds.top).toNat ≤ 2 * parameters.Gamma := by
      change ((removal source).molecule.layerRecollisionNumber
        source.molecule.data.layers.bounds.top).toNat ≤ _
      rw [removal_layerRecollisionNumber]
      change (source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)).toNat ≤ _
      change _ ≤ ((2 * parameters.Gamma : ℕ) : ℤ) at recollision
      omega
    unfold Boltzmann.HardSphere.Proposition97Blueprint.rootCard at bound
    rw [LayerData.linesCrossingAt_top_eq_rootLines] at bound
    have crossing : (removal source).molecule.layerCrossingNumber
        (removal source).molecule.data.layers.bounds.top =
        (removal source).molecule.data.layers.rootLines.card := by
      unfold LabeledMolecule.layerCrossingNumber
      rw [LayerData.linesCrossingAt_top_eq_rootLines]
    omega

end

end Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge
