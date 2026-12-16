module

public import Boltzmann.Estimates.Section15QuantitativeLowerPrefixLayerQuantities
public import Boltzmann.Estimates.Section15QuantitativeCountReader
public import Boltzmann.Estimates.Prop97BlueprintInterface

/-!
# Section 15, Case 1: `M<ℓ` is an actual source of Proposition 9.7 at layer `ℓ − 1`

Locked source: arXiv:2408.07818v3, proof of Proposition 6.3 assuming
Proposition 15.1, Case 1, printed page 178:

> "In this case, `Mℓ` and `M<ℓ` are two disconnected components of `M`, which
> we can cut separately. Note that `|r(M<ℓ)| = s − κ`. By applying Proposition
> 9.7 to `M<ℓ` and Proposition 15.1 to `Mℓ`, we get (15.3)."

and Definition 3.20 (printed pages 31--32). Definition 3.20(4) imposes
(1a)--(1d) on the layers `ℓ′ ≤ ℓ − 1` of a truncation-error molecule. Each of
these layers is the layer with the same number of `M<ℓ`, with the same atoms,
lines, roots, clusters, components and links (modules `Transport`,
`Correspondence` and `LayerQuantities`). So `M<ℓ` satisfies (1a)--(1d) at all
of its layers `1, …, ℓ − 1`, and it is a regular source of `F_{Λ_{ℓ−1}}`,
i.e. a member of the regular family used by the frozen Proposition 9.7 target
`ActualBoundedProposition97Statement`, at the parameter record
`fParameters (ℓ − 1)`. The caps `A`, `Λ`, `Γ` of `fParameters` do not depend
on the layer index.

Hypotheses: `TruncationCountClauses (fParameters ℓ) M` (Definition 3.20(4)
without clause (1d)), the carrier's clause (1d) below `ℓ` (`lowerD`, with
initial gains), `2 ≤ ℓ`, and the Case 1 hypothesis `TopSeparated`. Membership
of `M<ℓ` is concluded, never assumed. Fullness of `M<ℓ` (needed by the
Proposition 9.7 source input) follows from that of `M`.

Nonclaims: no operation sequence, no `(9.51)`, no `(15.3)` and no estimate is
proved here; the remaining fields of the Proposition 9.7 source input (labels,
widths, densities, initial-link factor, branch presentations) are not
constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLowerPrefix

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.HardSphere Boltzmann.Estimates.Section15QuantitativeCount

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {input : LowerInput data}

/-! ## Clause (1b) -/

/-- Definition 3.19's connection to another root line is read back exactly. -/
theorem lower_connectedToAnotherCrossingLine (layer : AtomLayer (lowerData wf input).layers.bounds)
    (line : (lowerIncidence wf).Line)
    (connected : data.ConnectedToAnotherCrossingLine (originalLayer input layer) (lowerLineOf wf line)) :
    (lowerData wf input).ConnectedToAnotherCrossingLine layer line := by
  obtain ⟨other, otherMember, otherNe, otherConnected⟩ := connected
  obtain ⟨restricted, rfl⟩ := lower_line_surjective layer (originalLayer input layer) rfl
    (data.layers.lineCrossesAt_imp_lineOccursAt ((data.layers.mem_linesCrossingAt _ _).mp otherMember))
  refine ⟨restricted,
    (lower_mem_linesCrossingAt_iff restricted layer (originalLayer input layer) rfl).mpr otherMember,
    ?_, ?_⟩
  · intro equal
    exact otherNe (congrArg (lowerLineOf wf) equal)
  · exact (lower_linesConnectedVia_iff layer (originalLayer input layer) rfl line restricted).mpr
      otherConnected

/-- Definition 3.20(1b) at a layer of `M<ℓ`, from the same layer of `M`. -/
theorem lower_clauseB (layer : AtomLayer (lowerData wf input).layers.bounds)
    (clause : data.Definition320ClauseBAt wf (originalLayer input layer)) :
    (lowerData wf input).Definition320ClauseBAt (lowerData_wellFormed wf input) layer := by
  refine ⟨?_, ?_⟩
  · intro line occurs
    rcases clause.1 (lowerLineOf wf line)
        ((lower_mem_linesOccurringAt_iff line layer (originalLayer input layer) rfl).mp occurs) with
      ⟨root, rootMember, connected⟩ | crossing
    · obtain ⟨restricted, rfl⟩ := lower_line_surjective layer (originalLayer input layer) rfl
        (data.layers.lineCrossesAt_imp_lineOccursAt ((data.layers.mem_linesCrossingAt _ _).mp rootMember))
      exact Or.inl ⟨restricted,
        (lower_mem_linesCrossingAt_iff restricted layer (originalLayer input layer) rfl).mpr rootMember,
        (lower_linesConnectedVia_iff layer (originalLayer input layer) rfl line restricted).mpr connected⟩
    · exact Or.inr ((lower_mem_linesCrossingAt_iff line layer (originalLayer input layer) rfl).mpr
        crossing)
  · intro component
    refine Quotient.inductionOn component ?_
    intro atom
    let equiv := lowerAtomInEquiv (wf := wf) (input := input) layer (originalLayer input layer) rfl
    obtain ⟨root, rootMember, originalAtom, ⟨originalMember, owner⟩, on⟩ :=
      clause.2 (data.incidence.atomBondComponent (data.layers.atomsAt (originalLayer input layer))
        (equiv atom))
    obtain ⟨restricted, rfl⟩ := lower_line_surjective layer (originalLayer input layer) rfl
      (data.layers.lineCrossesAt_imp_lineOccursAt ((data.layers.mem_linesCrossingAt _ _).mp rootMember))
    let restrictedAtom := equiv.symm ⟨originalAtom, originalMember⟩
    have restrictedVal : lowerAtomOf wf restrictedAtom.1 = originalAtom :=
      congrArg Subtype.val (equiv.apply_symm_apply ⟨originalAtom, originalMember⟩)
    refine ⟨restricted,
      (lower_mem_linesCrossingAt_iff restricted layer (originalLayer input layer) rfl).mpr rootMember,
      restrictedAtom.1, ⟨restrictedAtom.2, ?_⟩, ?_⟩
    · apply Quotient.sound
      have same : data.incidence.SameBondComponentWithin
          (data.layers.atomsAt (originalLayer input layer)) (equiv restrictedAtom) (equiv atom) := by
        rw [Equiv.apply_symm_apply]
        exact Quotient.exact owner
      exact (lower_sameBondComponentWithin_iff layer (originalLayer input layer) rfl _ _).mpr same
    · rw [lower_atomOnLine_iff input.separated, restrictedVal]
      exact on

/-! ## Clause (1d) -/

/-- The layer below a layer of `M<ℓ` is below the top of `M`. -/
theorem previous_lt (layer : AtomLayer (lowerData wf input).layers.bounds)
    (previous : AtomLayer data.layers.bounds)
    (succ : previous.1 + 1 = (originalLayer input layer).1) :
    previous.1 < data.layers.bounds.ellHi := by
  have below := lowerLayer_lt input layer
  rw [originalLayer_val] at succ
  omega

/-- Definition 3.20(1d) above the bottom, from the same layer of `M`. -/
theorem lower_clauseDAbove (layer : AtomLayer (lowerData wf input).layers.bounds)
    (previous : AtomLayer data.layers.bounds)
    (clause : data.Definition320ClauseDAbove (originalLayer input layer) previous) :
    (lowerData wf input).Definition320ClauseDAbove layer
      (prefixLayer (wf := wf) input previous (previous_lt layer previous clause.1)) := by
  let below := prefixLayer (wf := wf) input previous (previous_lt layer previous clause.1)
  have belowVal : below.1 = previous.1 := rfl
  refine ⟨clause.1, ?_⟩
  intro line crossing
  rcases clause.2 (lowerLineOf wf line)
      ((lower_mem_linesCrossingAt_iff line layer (originalLayer input layer) rfl).mp crossing) with
    connected | ⟨previousLine, previousMember, connected⟩ | previousCrossing
  · exact Or.inl (lower_connectedToAnotherCrossingLine layer line connected)
  · obtain ⟨restricted, rfl⟩ := lower_line_surjective below previous belowVal
      (data.layers.lineCrossesAt_imp_lineOccursAt ((data.layers.mem_linesCrossingAt _ _).mp previousMember))
    exact Or.inr (Or.inl ⟨restricted,
      (lower_mem_linesCrossingAt_iff restricted below previous belowVal).mpr previousMember,
      (lower_linesConnectedVia_iff layer (originalLayer input layer) rfl line restricted).mpr connected⟩)
  · exact Or.inr (Or.inr
      ((lower_mem_linesCrossingAt_iff line below previous belowVal).mpr previousCrossing))

end

noncomputable section

variable (M : InitialGainMolecule) (input : LowerInput M.molecule.data)

/-- Definition 3.20(1d) at the bottom, with initial gains, from that of `M`. -/
theorem lower_clauseDBottom (clause : M.gain.Definition320ClauseDBottom M.molecule.wellFormed) :
    (lowerGain M input).Definition320ClauseDBottom
      (lowerData_wellFormed M.molecule.wellFormed input) := by
  intro line crossing
  have bottomVal : ((lowerData M.molecule.wellFormed input).layers.bounds.bottom).1 =
      (originalLayer input (lowerData M.molecule.wellFormed input).layers.bounds.bottom).1 := rfl
  have bottomEq : originalLayer input (lowerData M.molecule.wellFormed input).layers.bounds.bottom =
      M.molecule.data.layers.bounds.bottom := Subtype.ext rfl
  have crossingOriginal := (lower_mem_linesCrossingAt_iff line _ _ bottomVal).mp crossing
  rw [bottomEq] at crossingOriginal
  rcases clause (lowerLineOf M.molecule.wellFormed line) crossingOriginal with
    connected | ⟨supported, support, connected⟩ | support
  · left
    apply lower_connectedToAnotherCrossingLine
    rw [bottomEq]
    exact connected
  · right
    left
    have lower : IsLowerLine M.molecule.data supported := by
      obtain ⟨_, atom, _, member, _, on, _⟩ := connected
      apply (isLowerLine_iff_of_atomOnLine M.molecule.wellFormed input.separated on).mpr
      rw [(M.molecule.data.layers.mem_atomsAt _ _).mp member]
      exact input.below
    obtain ⟨restricted, rfl⟩ := lowerLineOf_surjective M.molecule.wellFormed input.separated supported lower
    refine ⟨restricted, (lower_lineHasInitialSupport_iff M input restricted).mpr support, ?_⟩
    apply (lower_linesConnectedVia_iff _ _ bottomVal line restricted).mpr
    rw [bottomEq]
    exact connected
  · right
    right
    exact (lower_lineHasInitialSupport_iff M input line).mpr support

/-- Definition 3.20(1d) at every layer of `M<ℓ`, from the same layer of `M`. -/
theorem lower_clauseD (layer : AtomLayer (lowerData M.molecule.wellFormed input).layers.bounds)
    (clause : M.gain.Definition320ClauseDAt M.molecule.wellFormed (originalLayer input layer)) :
    (lowerGain M input).Definition320ClauseDAt (lowerData_wellFormed M.molecule.wellFormed input)
      layer := by
  unfold InitialGainSet.Definition320ClauseDAt at clause ⊢
  by_cases bottom : layer = (lowerData M.molecule.wellFormed input).layers.bounds.bottom
  · have originalBottom : originalLayer input layer = M.molecule.data.layers.bounds.bottom := by
      have values := congrArg Subtype.val bottom
      exact Subtype.ext values
    rw [ite_eq_left originalBottom] at clause
    rw [ite_eq_left bottom]
    exact lower_clauseDBottom M input clause
  · have originalBottom : originalLayer input layer ≠ M.molecule.data.layers.bounds.bottom := by
      intro equal
      apply bottom
      have values := congrArg Subtype.val equal
      exact Subtype.ext values
    rw [ite_eq_right originalBottom] at clause
    rw [ite_eq_right bottom]
    obtain ⟨previous, above⟩ := clause
    exact ⟨_, lower_clauseDAbove layer previous above⟩

/-! ## The representative -/

variable {M}

theorem lower_allLinesHaveNonemptyLifespan
    (lifespans : M.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan) :
    (lowerData M.molecule.wellFormed input).layers.AllParticleLinesHaveNonemptyLifespan := by
  intro line
  exact (lowerData_finish_contains_iff M.molecule.wellFormed input line _
    (M.molecule.data.layers.startLayer (lowerLineOf M.molecule.wellFormed line)) rfl).mpr
    (lifespans _)

end

/-! ## Main qualification theorem -/

noncomputable section

open Boltzmann.HardSphere.Proposition97Blueprint

/-- The layer index `ℓ − 1` of `M<ℓ`. -/
def previousIndex {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) (two : 2 ≤ ell.1) :
    PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by
    have := (Finset.mem_Icc.mp ell.2).2
    omega⟩⟩

@[simp] theorem previousIndex_val {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) (two : 2 ≤ ell.1) :
    (previousIndex ell two).1 = ell.1 - 1 := rfl

variable {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
  {M : InitialGainMolecule}

/-- The Case 1 input of the construction, read from the truncation-error
clauses and the case hypothesis. -/
theorem lowerInput_of_clauses (two : 2 ≤ ell.1)
    (clauses : TruncationCountClauses (parameters.fParameters ell) M)
    (separated : TopSeparated M.molecule.data) : LowerInput M.molecule.data where
  below := by
    have lowest := clauses.lowest
    have highest := clauses.highest
    change M.molecule.data.layers.bounds.ellHi = ell.1 at highest
    omega
  separated := separated
  topRoots := clauses.top.1.2

/-- **Page 178, Case 1.** For a truncation-error source `M` at layer `ℓ ≥ 2`
in Case 1, the molecule `M<ℓ` is a regular member of `F_{Λ_{ℓ−1}}`, i.e. a
`BoundedMember` of the regular family at the parameter record
`fParameters (ℓ − 1)` of the frozen Proposition 9.7 target. -/
theorem lowerPrefix_boundedMember (two : 2 ≤ ell.1)
    (clauses : TruncationCountClauses (parameters.fParameters ell) M)
    (lowerD : ∀ layer : AtomLayer M.molecule.data.layers.bounds, layer.1 < ell.1 →
      M.gain.Definition320ClauseDAt M.molecule.wellFormed layer)
    (separated : TopSeparated M.molecule.data) :
    BoundedMember (parameters.fParameters (previousIndex ell two)) .regular
      (lowerPrefix M (lowerInput_of_clauses two clauses separated)) := by
  let input := lowerInput_of_clauses two clauses separated
  have highest : M.molecule.data.layers.bounds.ellHi = ell.1 := clauses.highest
  have below (layer : AtomLayer (lowerData M.molecule.wellFormed input).layers.bounds) :
      (originalLayer input layer).1 < (parameters.fParameters ell).ell := by
    change layer.1 < ell.1
    rw [← highest]
    exact lowerLayer_lt input layer
  change InitialGainMolecule.ExactIsFRepresentative (parameters.fParameters (previousIndex ell two))
    (lowerPrefix M input)
  refine ⟨clauses.lowest, ?_, lower_allLinesHaveNonemptyLifespan input clauses.lifespans, ?_, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · change M.molecule.data.layers.bounds.ellHi - 1 = ell.1 - 1
    rw [highest]
  · intro layer
    have clause := clauses.lowerA (originalLayer input layer) (below layer)
    refine ⟨?_, fun component => ?_, fun cluster => ?_⟩
    · rw [card_lower_linesCrossingAt layer]
      exact clause.1
    · exact lower_componentClusterNumber_lt M.molecule input (parameters.fParameters ell) layer clause
        component
    · exact lower_clusterBounds M.molecule input (parameters.fParameters ell) layer clause cluster
  · intro layer
    exact lower_clauseB layer (clauses.lowerB (originalLayer input layer) (below layer))
  · intro layer
    exact lower_clusterGraphIsForest M.molecule input layer
      (clauses.lowerForests (originalLayer input layer) (below layer))
  · exact (lower_bottomInitialLinkGraphIsForest_iff clauses.lowest).mpr clauses.initialForest
  · intro layer
    exact lower_clauseD M input layer (lowerD (originalLayer input layer) (below layer))

/-- `M<ℓ` is full when `M` is: the fullness field of the Proposition 9.7
source input. -/
theorem lowerPrefixOfClauses_isFull (two : 2 ≤ ell.1)
    (clauses : TruncationCountClauses (parameters.fParameters ell) M)
    (separated : TopSeparated M.molecule.data) (full : M.molecule.data.IsFull) :
    (lowerPrefix M (lowerInput_of_clauses two clauses separated)).molecule.data.IsFull :=
  lowerData_isFull M.molecule.wellFormed _ full

end

end Boltzmann.Estimates.Section15QuantitativeLowerPrefix
