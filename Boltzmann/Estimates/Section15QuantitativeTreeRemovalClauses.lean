module

public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalLayerCut

/-!
# Section 15 tree, file 9: Definition 3.20(4) for `M°`

Locked source: arXiv:2408.07818v3, Definition 3.20(1a)–(1d) and (4) (printed
pages 31–32) and the removal on printed page 178.

Below the top layer `M°` and `M` have the same atoms, the same occurring and
crossing lines up to the restriction maps, and isomorphic actual layer cuts.
Hence every lower clause (1a)–(1c), the lifespan clause, the initial-link
forest and the corrected lower clause (1d) transport from `M` to `M°`.

At the top, the atom-bearing part, its C-atoms, its bond components and its
recollision number are unchanged; the remaining induced empty lines are still
roots; and `|p(M_ℓ)|` drops by exactly `|J(M)|`. So the top clause holds for
`M°` exactly when the strict trigger `Λ_ℓ < |p(M_ℓ)| ∨ Γ < ρ(M_ℓ)` survives,
i.e. `Λ_ℓ + |J(M)| < |p(M_ℓ)|` or `Γ < ρ(M_ℓ)` (target R5). Target R6 is the
corrected lower clause (1d).

Nonclaims: the particle-large trigger is not produced here (it comes from
FRONT's same-E provenance); nothing about Proposition 9.7 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeRemoval

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.Estimates.Section15QuantitativeCount

noncomputable section

variable (source : InitialGainMolecule)

/-! ## Connectivity below the top -/

/-- A line crossing a layer below the top is a retained line. -/
theorem exists_removalLineOf_of_crosses {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    {line : source.molecule.data.incidence.Line}
    (member : line ∈ source.molecule.data.layers.linesCrossingAt layer) :
    ∃ kept, removalLineOf source kept = line :=
  (exists_removalLineOf_iff source line).mpr (not_isolated_of_occurs_ne_top source notTop
    (source.molecule.data.layers.lineCrossesAt_imp_lineOccursAt
      ((source.molecule.data.layers.mem_linesCrossingAt _ _).mp member)))

/-- A line connected via a layer meets an atom, so it is a retained line. -/
theorem exists_removalLineOf_of_connected {layer : AtomLayer source.molecule.data.layers.bounds}
    {first second : source.molecule.data.incidence.Line}
    (connected : source.molecule.data.incidence.LinesConnectedVia
      (source.molecule.data.layers.atomsAt layer) first second) :
    ∃ kept, removalLineOf source kept = second := by
  obtain ⟨_, atom, _, _, _, on, _⟩ := connected
  exact (exists_removalLineOf_iff source second).mpr (IsIsolatedTopRootLine.not_of_atomOnLine on)

theorem removal_connectedToAnotherCrossingLine {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (line : (removal source).molecule.data.incidence.Line)
    (connected : source.molecule.data.ConnectedToAnotherCrossingLine layer
      (removalLineOf source line)) :
    (removal source).molecule.data.ConnectedToAnotherCrossingLine layer line := by
  obtain ⟨other, otherMember, otherNe, otherConnected⟩ := connected
  obtain ⟨kept, rfl⟩ := exists_removalLineOf_of_crosses source notTop otherMember
  refine ⟨kept, (removal_mem_linesCrossingAt_iff source kept layer).mpr otherMember, ?_,
    (removal_linesConnectedVia_iff source layer line kept).mpr otherConnected⟩
  intro equal
  exact otherNe (congrArg (removalLineOf source) equal)

/-! ## Clause (1b) below the top -/

theorem removal_clauseB {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (clause : source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer) :
    (removal source).molecule.data.Definition320ClauseBAt (removal source).molecule.wellFormed
      layer := by
  refine ⟨?_, ?_⟩
  · intro line occurs
    rcases clause.1 (removalLineOf source line)
        ((removal_mem_linesOccurringAt_iff source line layer).mp occurs) with
      ⟨root, rootMember, connected⟩ | crossing
    · obtain ⟨kept, rfl⟩ := exists_removalLineOf_of_crosses source notTop rootMember
      exact Or.inl ⟨kept, (removal_mem_linesCrossingAt_iff source kept layer).mpr rootMember,
        (removal_linesConnectedVia_iff source layer line kept).mpr connected⟩
    · exact Or.inr ((removal_mem_linesCrossingAt_iff source line layer).mpr crossing)
  · intro component
    refine Quotient.inductionOn component ?_
    intro atom
    let equiv := removalAtomInEquiv source layer
    obtain ⟨root, rootMember, originalAtom, ⟨originalMember, owner⟩, on⟩ :=
      clause.2 (source.molecule.data.incidence.atomBondComponent
        (source.molecule.data.layers.atomsAt layer) (equiv atom))
    obtain ⟨kept, rfl⟩ := exists_removalLineOf_of_crosses source notTop rootMember
    let keptAtom := equiv.symm ⟨originalAtom, originalMember⟩
    have keptVal : removalAtomOf source keptAtom.1 = originalAtom :=
      congrArg Subtype.val (equiv.apply_symm_apply ⟨originalAtom, originalMember⟩)
    refine ⟨kept, (removal_mem_linesCrossingAt_iff source kept layer).mpr rootMember,
      keptAtom.1, ⟨keptAtom.2, ?_⟩, ?_⟩
    · apply Quotient.sound
      have same : source.molecule.data.incidence.SameBondComponentWithin
          (source.molecule.data.layers.atomsAt layer) (equiv keptAtom) (equiv atom) := by
        rw [Equiv.apply_symm_apply]
        exact Quotient.exact owner
      exact (removal_sameBondComponentWithin_iff source layer _ _).mpr same
    · rw [removal_atomOnLine_iff, keptVal]
      exact on

/-! ## Clause (1d) below the top -/

theorem removal_clauseDAbove {layer previous : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (clause : source.molecule.data.Definition320ClauseDAbove layer previous) :
    (removal source).molecule.data.Definition320ClauseDAbove layer previous := by
  have previousNotTop : previous ≠ source.molecule.data.layers.bounds.top := by
    intro equal
    have succ := clause.1
    rw [equal] at succ
    have upper := AtomLayer.le_upper layer
    change source.molecule.data.layers.bounds.ellHi + 1 = layer.1 at succ
    omega
  refine ⟨clause.1, ?_⟩
  intro line crossing
  rcases clause.2 (removalLineOf source line)
      ((removal_mem_linesCrossingAt_iff source line layer).mp crossing) with
    connected | ⟨previousLine, previousMember, connected⟩ | previousCrossing
  · exact Or.inl (removal_connectedToAnotherCrossingLine source notTop line connected)
  · obtain ⟨kept, rfl⟩ := exists_removalLineOf_of_crosses source previousNotTop previousMember
    exact Or.inr (Or.inl ⟨kept,
      (removal_mem_linesCrossingAt_iff source kept previous).mpr previousMember,
      (removal_linesConnectedVia_iff source layer line kept).mpr connected⟩)
  · exact Or.inr (Or.inr ((removal_mem_linesCrossingAt_iff source line previous).mpr previousCrossing))

theorem removal_clauseDBottom (notTop : source.molecule.data.layers.bounds.bottom ≠
      source.molecule.data.layers.bounds.top)
    (clause : source.gain.Definition320ClauseDBottom source.molecule.wellFormed) :
    (removal source).gain.Definition320ClauseDBottom (removal source).molecule.wellFormed := by
  intro line crossing
  rcases clause (removalLineOf source line)
      ((removal_mem_linesCrossingAt_iff source line _).mp crossing) with
    connected | ⟨supported, support, connected⟩ | support
  · exact Or.inl (removal_connectedToAnotherCrossingLine source notTop line connected)
  · right
    left
    obtain ⟨kept, rfl⟩ := exists_removalLineOf_of_connected source connected
    exact ⟨kept, (removal_lineHasInitialSupport_iff source kept).mpr support,
      (removal_linesConnectedVia_iff source _ line kept).mpr connected⟩
  · exact Or.inr (Or.inr ((removal_lineHasInitialSupport_iff source line).mpr support))

/-- The corrected clause (1d) at a layer below the top. -/
theorem removal_clauseD {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (clause : source.gain.Definition320ClauseDAt source.molecule.wellFormed layer) :
    (removal source).gain.Definition320ClauseDAt (removal source).molecule.wellFormed layer := by
  unfold InitialGainSet.Definition320ClauseDAt at clause ⊢
  by_cases bottom : layer = source.molecule.data.layers.bounds.bottom
  · have bottom' : layer = (removal source).molecule.data.layers.bounds.bottom := bottom
    rw [ite_eq_left bottom] at clause
    have notBottomTop := notTop
    rw [bottom] at notBottomTop
    exact cast (ite_eq_left bottom').symm (removal_clauseDBottom source notBottomTop clause)
  · have bottom' : ¬ layer = (removal source).molecule.data.layers.bounds.bottom := bottom
    rw [ite_eq_right bottom] at clause
    obtain ⟨previous, above⟩ := clause
    exact cast (ite_eq_right bottom').symm ⟨previous, removal_clauseDAbove source notTop above⟩

/-- A layer below `ℓ = ellHi` is not the top layer. -/
theorem ne_top_of_lt {ell : ℕ} (highest : source.molecule.data.layers.bounds.ellHi = ell)
    {layer : AtomLayer source.molecule.data.layers.bounds} (below : layer.1 < ell) :
    layer ≠ source.molecule.data.layers.bounds.top := by
  intro equal
  rw [equal] at below
  change source.molecule.data.layers.bounds.ellHi < ell at below
  omega

/-- Target R6. -/
theorem removalClauseD : RemovalClauseD := by
  intro parameters source highest clause layer below
  exact removal_clauseD source (ne_top_of_lt source highest below) (clause layer below)

/-! ## The top clause -/

/-- The bond components of a layer, as an equivalence. -/
def removalBondComponentEquiv (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.incidence.BondComponent
        ((removal source).molecule.data.layers.atomsAt layer) ≃
      source.molecule.data.incidence.BondComponent (source.molecule.data.layers.atomsAt layer) :=
  Quotient.congr (removalAtomInEquiv source layer)
    (fun first second => removal_sameBondComponentWithin_iff source layer first second)

theorem removal_bondComponentNumber (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.incidence.bondComponentNumber
        ((removal source).molecule.data.layers.atomsAt layer) =
      source.molecule.data.incidence.bondComponentNumber
        (source.molecule.data.layers.atomsAt layer) := by
  unfold RawIncidence.bondComponentNumber
  convert Fintype.card_congr (removalBondComponentEquiv source layer)

theorem removal_topConnected
    (connected : source.molecule.data.TopLayerConnectedApartFromEmptyRootLines) :
    (removal source).molecule.data.TopLayerConnectedApartFromEmptyRootLines := by
  refine ⟨?_, ?_⟩
  · change (removal source).molecule.data.incidence.bondComponentNumber
      ((removal source).molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) ≤ 1
    rw [removal_bondComponentNumber source source.molecule.data.layers.bounds.top]
    exact connected.1
  · intro line empty
    exact (removal_isRootLine_iff source line).mpr
      (connected.2 _ ((removal_isInducedEmptyLineAt_iff source line _).mp empty))

theorem removal_topOnlyC
    (onlyC : source.molecule.data.incidence.IsCAtomSet
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)) :
    (removal source).molecule.data.incidence.IsCAtomSet
      ((removal source).molecule.data.layers.atomsAt
        (removal source).molecule.data.layers.bounds.top) := by
  intro atom member
  exact onlyC _ ((removal_mem_atomsAt_iff source atom _).mp member)

/-- The literal top clause of `M°`, given that of `M` and the surviving
trigger. -/
theorem removal_topClause (parameters : MoleculeData.Definition320Parameters)
    (top : MoleculeData.Definition320TruncationTopClause parameters source.molecule.data
      source.molecule.wellFormed)
    (trigger : parameters.clusterCap parameters.ell + (isoLines source).card <
        (source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top).card ∨
      (parameters.recollisionCap : ℤ) < source.molecule.data.incidence.recollisionNumber
        source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)) :
    MoleculeData.Definition320TruncationTopClause parameters (removal source).molecule.data
      (removal source).molecule.wellFormed := by
  have occurring := card_removal_linesOccurringAt_top_add source
  have rank := removal_recollisionNumber_eq source source.molecule.data.layers.bounds.top
  refine ⟨removal_topConnected source top.1, removal_topOnlyC source top.2.1, ?_, ?_, ?_⟩
  · change ((removal source).molecule.data.layers.linesOccurringAt
      source.molecule.data.layers.bounds.top).card ≤ _
    have := top.2.2.1
    omega
  · change (removal source).molecule.data.incidence.recollisionNumber
      (removal source).molecule.wellFormed.bondOrientation
      ((removal source).molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) ≤ _
    rw [rank]
    exact top.2.2.2.1
  · change ((removal source).molecule.data.layers.linesOccurringAt
        source.molecule.data.layers.bounds.top).card > _ ∨
      (removal source).molecule.data.incidence.recollisionNumber
        (removal source).molecule.wellFormed.bondOrientation
        ((removal source).molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) > _
    rw [rank]
    rcases trigger with particles | recollisions
    · left
      omega
    · exact Or.inr recollisions

/-- Conversely, the top clause of `M°` gives the surviving trigger. -/
theorem trigger_of_removal_topClause (parameters : MoleculeData.Definition320Parameters)
    (top : MoleculeData.Definition320TruncationTopClause parameters (removal source).molecule.data
      (removal source).molecule.wellFormed) :
    parameters.clusterCap parameters.ell + (isoLines source).card <
        (source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top).card ∨
      (parameters.recollisionCap : ℤ) < source.molecule.data.incidence.recollisionNumber
        source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) := by
  have occurring := card_removal_linesOccurringAt_top_add source
  have rank := removal_recollisionNumber_eq source source.molecule.data.layers.bounds.top
  have trigger := top.2.2.2.2
  change ((removal source).molecule.data.layers.linesOccurringAt
        source.molecule.data.layers.bounds.top).card > _ ∨
      (removal source).molecule.data.incidence.recollisionNumber
        (removal source).molecule.wellFormed.bondOrientation
        ((removal source).molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) > _
    at trigger
  rw [rank] at trigger
  rcases trigger with particles | recollisions
  · left
    omega
  · exact Or.inr recollisions

/-! ## Target R5 -/

theorem removal_truncationCountClauses (parameters : MoleculeData.Definition320Parameters)
    (clauses : TruncationCountClauses parameters source)
    (trigger : parameters.clusterCap parameters.ell + (isoLines source).card <
        (source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top).card ∨
      (parameters.recollisionCap : ℤ) < source.molecule.data.incidence.recollisionNumber
        source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)) :
    TruncationCountClauses parameters (removal source) where
  lowest := clauses.lowest
  highest := clauses.highest
  lifespans line := clauses.lifespans (removalLineOf source line)
  lowerA layer below := removal_clauseA_of_ne_top source parameters
    (ne_top_of_lt source clauses.highest below) (clauses.lowerA layer below)
  lowerB layer below := removal_clauseB source (ne_top_of_lt source clauses.highest below)
    (clauses.lowerB layer below)
  lowerForests layer below := removal_clusterGraphIsForest_of_ne_top source
    (ne_top_of_lt source clauses.highest below) (clauses.lowerForests layer below)
  initialForest := (removal_bottomInitialLinkGraphIsForest_iff source clauses.lowest).mpr
    clauses.initialForest
  top := removal_topClause source parameters clauses.top trigger

/-- Target R5. -/
theorem removalClauses : RemovalClauses := by
  intro parameters source clauses
  exact ⟨fun removed => trigger_of_removal_topClause source parameters removed.top,
    removal_truncationCountClauses source parameters clauses⟩

end

end Boltzmann.Estimates.Section15QuantitativeTreeRemoval
