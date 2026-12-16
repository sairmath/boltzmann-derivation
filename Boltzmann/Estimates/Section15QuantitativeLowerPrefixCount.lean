module

public import Boltzmann.Estimates.Section15QuantitativeLowerPrefixQualification
public import Boltzmann.Estimates.Section15QuantitativeCountCode

/-!
# Section 15, Case 1: `ρ(M<ℓ) = ρ′`, `|r(M<ℓ)| = |r(Mℓ−1)|` and `|r(M<ℓ)| = s − κ`

Locked source: arXiv:2408.07818v3, proof of Proposition 6.3 assuming
Proposition 15.1, printed page 178:

> "Define `ρ` as in (7.1), but only summing `sℓ′` and `Rℓ′` for `ℓ′ ≤ ℓ − 1`.
> Define also `κ` to be the number of root particle lines that have an atom in
> `Mℓ` ... If a particle line `p ∈ r(Mℓ) = [s]` is an empty end in `M` and
> `p ∉ r(Mℓ−1)`, then we remove it from `M` ... Case 1 ... Note that
> `|r(M<ℓ)| = s − κ`."

`lower_definition71Rho`: the corrected Definition 7.1 value of the decorated
molecule `M<ℓ` (with its inherited gains) is exactly the page-178 `ρ′ =
truncationLowerRho M` used by the class count. Each layer `ℓ′ ≤ ℓ − 1` keeps
`sℓ′` and `Rℓ′`, and `s₀ = |H₀|` is unchanged because every initially linked or
gain-marked line is born at layer one.

`lower_rootCard`: the roots of `M<ℓ` are `r(Mℓ−1)`.

`lower_rootCard_add_kappa_add_isolated`: `|r(M<ℓ)| + κ + #iso = s`, where
`#iso` counts the root lines that are empty ends of `M` outside `r(Mℓ−1)`.
These are exactly the lines removed by the paper before the two cases
(`isoLines`, with `IsIsolatedTopRootLine`). The removal does not change
`M<ℓ`, and after it `s′ = s − #iso`. So this identity is the printed
`|r(M<ℓ)| = s′ − κ`, and no removal construction is needed for it.

Nonclaims: the removal itself, its effect on `(15.2)`, Proposition 15.1 and
`(15.3)` are not constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLowerPrefix

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.HardSphere Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.HardSphere.Proposition97Blueprint

noncomputable section

variable (M : InitialGainMolecule) (input : LowerInput M.molecule.data)

/-! ## `ρ′` -/

include input in
/-- A line with initial support is born at layer one, hence is a lower line. -/
theorem lower_of_initialSupport (lowest : M.molecule.data.layers.bounds.ellLo = 1)
    {line : M.molecule.data.incidence.Line}
    (support : M.gain.LineHasInitialSupport M.molecule.wellFormed line) :
    IsLowerLine M.molecule.data line := by
  have start : (M.molecule.data.layers.startLayer line).1 = 1 := by
    rcases support with ⟨link, incident⟩ | gain
    · exact M.molecule.wellFormed.initialLinkWellFormed.startLayer_eq_one_of_lineIncident
        M.molecule.wellFormed.lineEndWellFormed incident
    · have := M.gain.startsAtOne _ gain
      unfold LayerData.startLayerOfBottomEnd at this
      rwa [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] at this
  have below := input.below
  exact isLowerLine_of_start_eq_one start (by omega)

/-- `H₀` of `M<ℓ` is `H₀` of `M`. -/
theorem lower_supportLines_map (lowest : M.molecule.data.layers.bounds.ellLo = 1) :
    ((lowerIncidence M.molecule.wellFormed).lineFinset.filter fun line =>
        (lowerGain M input).LineHasInitialSupport (lowerData_wellFormed M.molecule.wellFormed input)
          line).map ⟨lowerLineOf M.molecule.wellFormed, lowerLineOf_injective M.molecule.wellFormed⟩ =
      M.molecule.data.incidence.lineFinset.filter fun line =>
        M.gain.LineHasInitialSupport M.molecule.wellFormed line := by
  ext line
  simp only [Finset.mem_map, Finset.mem_filter, RawIncidence.mem_lineFinset, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨restricted, support, rfl⟩
    exact (lower_lineHasInitialSupport_iff M input restricted).mp support
  · intro support
    obtain ⟨restricted, rfl⟩ := lowerLineOf_surjective M.molecule.wellFormed input.separated line
      (lower_of_initialSupport M input lowest support)
    exact ⟨restricted, (lower_lineHasInitialSupport_iff M input restricted).mpr support, rfl⟩

theorem lower_initialSupportParticleNumber (lowest : M.molecule.data.layers.bounds.ellLo = 1) :
    (lowerPrefix M input).initialSupportParticleNumber = M.initialSupportParticleNumber := by
  unfold InitialGainMolecule.initialSupportParticleNumber
  rw [← lower_supportLines_map M input lowest, Finset.card_map]

/-- A layer of `M<ℓ` is not the top layer of `M`. -/
theorem originalLayer_ne_top (layer : AtomLayer (lowerData M.molecule.wellFormed input).layers.bounds) :
    originalLayer input layer ≠ M.molecule.data.layers.bounds.top := by
  intro equal
  have values := congrArg Subtype.val equal
  have below := lowerLayer_lt input layer
  change layer.1 = M.molecule.data.layers.bounds.ellHi at values
  omega

/-- The terms `sℓ′ + Rℓ′` of a layer of `M<ℓ` are those of the same layer of `M`. -/
theorem lower_layerTerm (layer : AtomLayer (lowerData M.molecule.wellFormed input).layers.bounds) :
    (lowerPrefix M input).molecule.layerCrossingNumber layer +
        ((lowerPrefix M input).molecule.layerRecollisionNumber layer).toNat =
      M.molecule.layerCrossingNumber (originalLayer input layer) +
        (M.molecule.layerRecollisionNumber (originalLayer input layer)).toNat := by
  unfold LabeledMolecule.layerCrossingNumber LabeledMolecule.layerRecollisionNumber
  rw [card_lower_linesCrossingAt layer, lower_recollisionNumber_eq layer]

/-- **Page 178.** The corrected (7.1) value of `M<ℓ` is `ρ′`. -/
theorem lower_definition71Rho (lowest : M.molecule.data.layers.bounds.ellLo = 1) :
    (lowerPrefix M input).definition71Rho = truncationLowerRho M := by
  unfold InitialGainMolecule.definition71Rho truncationLowerRho
  rw [lower_initialSupportParticleNumber M input lowest, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_bij (fun layer _ => originalLayer input layer)
  · intro layer _
    exact Finset.mem_erase.mpr ⟨originalLayer_ne_top M input layer, Finset.mem_univ _⟩
  · intro first _ second _ equal
    have values := congrArg Subtype.val equal
    exact Subtype.ext values
  · intro original member
    have notTop := (Finset.mem_erase.mp member).1
    have lt : original.1 < M.molecule.data.layers.bounds.ellHi := by
      apply lt_of_le_of_ne (AtomLayer.le_upper original)
      intro equal
      exact notTop (Subtype.ext equal)
    exact ⟨prefixLayer input original lt, Finset.mem_univ _, Subtype.ext rfl⟩
  · intro layer _
    exact lower_layerTerm M input layer

/-! ## Roots -/

/-- **Page 178.** The roots of `M<ℓ` are `r(Mℓ−1)`. -/
theorem lower_rootCard :
    rootCard (lowerPrefix M input) =
      (M.molecule.data.layers.linesCrossingAt (belowTop M.molecule.data input.below)).card := by
  unfold rootCard
  have top : originalLayer input (lowerData M.molecule.wellFormed input).layers.bounds.top =
      belowTop M.molecule.data input.below := Subtype.ext rfl
  rw [← top]
  exact card_lower_linesCrossingAt _

/-! ## `|r(M<ℓ)| = s − κ` after removing the isolated top roots -/

/-- In Case 1 every line of `r(Mℓ−1)` is a root line avoiding `Mℓ`. -/
theorem crossing_belowTop_root {line : M.molecule.data.incidence.Line}
    (crossing : line ∈ M.molecule.data.layers.linesCrossingAt (belowTop M.molecule.data input.below)) :
    M.molecule.data.layers.IsRootLine line ∧
      ¬ M.molecule.data.incidence.LineIntersectsAtomSet
        (M.molecule.data.layers.atomsAt M.molecule.data.layers.bounds.top) line := by
  have avoids : ¬ M.molecule.data.incidence.LineIntersectsAtomSet
      (M.molecule.data.layers.atomsAt M.molecule.data.layers.bounds.top) line := by
    intro intersects
    exact input.separated line intersects (belowTop M.molecule.data input.below)
      (by rw [belowTop_val]; have := input.below; omega) crossing
  refine ⟨input.topRoots line ⟨?_, avoids⟩, avoids⟩
  have crosses := (M.molecule.data.layers.mem_linesCrossingAt _ _).mp crossing
  rw [M.molecule.data.layers.mem_linesOccurringAt]
  refine ⟨?_, ?_⟩
  · have := crosses.1
    rw [belowTop_val] at this
    change (M.molecule.data.layers.startLayer line).1 ≤ M.molecule.data.layers.bounds.ellHi
    omega
  · have after := crosses.2
    rw [FinishLayer.strictlyAfter_iff_succ_le_endpointIndex, belowTop_val] at after
    rw [FinishLayer.contains_iff_le_endpointIndex]
    change M.molecule.data.layers.bounds.ellHi ≤ _
    have := input.below
    omega

/-- A root line avoiding `Mℓ` is in `r(Mℓ−1)` or is an isolated top root,
and not both. -/
theorem avoiding_root_iff (two : 2 ≤ M.molecule.data.layers.bounds.ellHi)
    (lowest : M.molecule.data.layers.bounds.ellLo = 1) (line : M.molecule.data.incidence.Line) :
    line ∈ M.molecule.data.layers.rootLines.filter (fun line =>
        ¬ M.molecule.data.incidence.LineIntersectsAtomSet
          (M.molecule.data.layers.atomsAt M.molecule.data.layers.bounds.top) line) ↔
      line ∈ M.molecule.data.layers.linesCrossingAt (belowTop M.molecule.data input.below) ∪
        isoLines M := by
  rw [Finset.mem_filter, LayerData.mem_rootLines, Finset.mem_union]
  constructor
  · rintro ⟨root, avoids⟩
    by_cases crossing : line ∈ M.molecule.data.layers.linesCrossingAt (belowTop M.molecule.data input.below)
    · exact Or.inl crossing
    · right
      have occursTop : M.molecule.data.layers.LineOccursAt line M.molecule.data.layers.bounds.top :=
        M.molecule.data.layers.lineCrossesAt_imp_lineOccursAt
          ((M.molecule.data.layers.lineCrossesAt_top_iff_isRootLine line).mpr root)
      have start : (M.molecule.data.layers.startLayer line).1 = M.molecule.data.layers.bounds.ellHi := by
        by_contra notTop
        apply crossing
        rw [M.molecule.data.layers.mem_linesCrossingAt]
        refine ⟨?_, ?_⟩
        · rw [belowTop_val]
          have := occursTop.1
          change (M.molecule.data.layers.startLayer line).1 ≤ M.molecule.data.layers.bounds.ellHi at this
          omega
        · unfold LayerData.IsRootLine at root
          rw [root]
          trivial
      refine mem_isoLines ⟨root, ⟨(M.molecule.data.layers.mem_linesOccurringAt _ _).mpr occursTop,
        avoids⟩, start, ?_⟩
      intro support
      have born := lower_of_initialSupport M input lowest support
      unfold IsLowerLine at born
      omega
  · rintro (crossing | isolated)
    · exact crossing_belowTop_root M input crossing
    · have iso := (Finset.mem_filter.mp isolated).2
      exact ⟨iso.1, iso.2.1.2⟩

theorem disjoint_belowTop_isoLines :
    Disjoint (M.molecule.data.layers.linesCrossingAt (belowTop M.molecule.data input.below))
      (isoLines M) := by
  rw [Finset.disjoint_left]
  intro line crossing isolated
  have start := (Finset.mem_filter.mp isolated).2.2.2.1
  have crosses := ((M.molecule.data.layers.mem_linesCrossingAt _ _).mp crossing).1
  rw [belowTop_val] at crosses
  have := input.below
  omega

/-- **Page 178, Case 1.** `|r(M<ℓ)| + κ + #iso = s`. -/
theorem lower_rootCard_add_kappa_add_isolated (two : 2 ≤ M.molecule.data.layers.bounds.ellHi)
    (lowest : M.molecule.data.layers.bounds.ellLo = 1) :
    rootCard (lowerPrefix M input) + truncationTopKappa M + (isoLines M).card = rootCard M := by
  have roots : M.molecule.data.layers.linesCrossingAt M.molecule.data.layers.bounds.top =
      M.molecule.data.layers.rootLines := by
    ext line
    rw [LayerData.mem_linesCrossingAt, LayerData.mem_rootLines]
    exact M.molecule.data.layers.lineCrossesAt_top_iff_isRootLine line
  have avoiding : M.molecule.data.layers.rootLines.filter (fun line =>
        ¬ M.molecule.data.incidence.LineIntersectsAtomSet
          (M.molecule.data.layers.atomsAt M.molecule.data.layers.bounds.top) line) =
      M.molecule.data.layers.linesCrossingAt (belowTop M.molecule.data input.below) ∪ isoLines M := by
    ext line
    exact avoiding_root_iff M input two lowest line
  have split := Finset.card_filter_add_card_filter_not (s := M.molecule.data.layers.rootLines)
    (fun line => M.molecule.data.incidence.LineIntersectsAtomSet
      (M.molecule.data.layers.atomsAt M.molecule.data.layers.bounds.top) line)
  rw [avoiding, Finset.card_union_of_disjoint (disjoint_belowTop_isoLines M input)] at split
  have kappaSplit : truncationTopKappa M +
      ((M.molecule.data.layers.linesCrossingAt (belowTop M.molecule.data input.below)).card +
        (isoLines M).card) = M.molecule.data.layers.rootLines.card := by
    unfold truncationTopKappa
    convert split using 3
    ext line
    simp only [Finset.mem_filter]
  have rootsCard : rootCard M = M.molecule.data.layers.rootLines.card := by
    unfold rootCard
    rw [roots]
  rw [lower_rootCard M input, rootsCard]
  omega

/-- The printed form: `|r(M<ℓ)| = s′ − κ` with `s′ = s − #iso`, the root count
after the paper's removal of the isolated top roots. -/
theorem lower_rootCard_eq (two : 2 ≤ M.molecule.data.layers.bounds.ellHi)
    (lowest : M.molecule.data.layers.bounds.ellLo = 1) :
    rootCard (lowerPrefix M input) = rootCard M - (isoLines M).card - truncationTopKappa M := by
  have identity := lower_rootCard_add_kappa_add_isolated M input two lowest
  omega

end

/-! ## The three statements on the truncation-error carrier -/

noncomputable section

variable {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
  {M : InitialGainMolecule}

/-- **Page 178, Case 1, for Proposition 9.7 applied to `M<ℓ`.** On the
truncation-error clauses at layer `ℓ ≥ 2` with clause (1d) below `ℓ`, in Case 1:
(a) `M<ℓ` is a regular source at `fParameters (ℓ − 1)`;
(b) its corrected `ρ` is `ρ′` and its roots are `r(Mℓ−1)`;
(c) `|r(M<ℓ)| + κ + #iso = s`. -/
theorem lowerPrefix_qualification (two : 2 ≤ ell.1)
    (clauses : TruncationCountClauses (parameters.fParameters ell) M)
    (lowerD : ∀ layer : AtomLayer M.molecule.data.layers.bounds, layer.1 < ell.1 →
      M.gain.Definition320ClauseDAt M.molecule.wellFormed layer)
    (separated : TopSeparated M.molecule.data) :
    BoundedMember (parameters.fParameters (previousIndex ell two)) .regular
        (lowerPrefix M (lowerInput_of_clauses two clauses separated)) ∧
      (lowerPrefix M (lowerInput_of_clauses two clauses separated)).definition71Rho =
        truncationLowerRho M ∧
      rootCard (lowerPrefix M (lowerInput_of_clauses two clauses separated)) =
        (M.molecule.data.layers.linesCrossingAt
          (belowTop M.molecule.data (lowerInput_of_clauses two clauses separated).below)).card ∧
      rootCard (lowerPrefix M (lowerInput_of_clauses two clauses separated)) +
          truncationTopKappa M + (isoLines M).card = rootCard M := by
  have highest : M.molecule.data.layers.bounds.ellHi = ell.1 := clauses.highest
  refine ⟨lowerPrefix_boundedMember two clauses lowerD separated,
    lower_definition71Rho M _ clauses.lowest, lower_rootCard M _,
    lower_rootCard_add_kappa_add_isolated M _ (by omega) clauses.lowest⟩

end

end Boltzmann.Estimates.Section15QuantitativeLowerPrefix
