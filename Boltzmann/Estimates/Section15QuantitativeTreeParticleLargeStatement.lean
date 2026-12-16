module

public import Boltzmann.Estimates.Section15QuantitativeTreeTransportStatement

/-!
# Section 15 tree, file 12: the particle-large branch (statements)

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 assuming Proposition 15.1:

> "We will assume `ρ(Mℓ) > Γ` in (3.7); otherwise `|Mℓ|p > Λℓ`, in which
> case we can argue similarly as below, and the powers of `τ^{Λℓ/10}` coming
> from time integration will provide enough gain, similar to the proof of
> (6.4)."

and Definition 3.20(4) (printed page 32).

**Route.**  The particle-large classes use the artificial-root sequence of
tree files 10–11: Proposition 9.7 on `C = M°^{+j}` for GAIN's relaxed
Chapter 15 caps, transported back to `M°`.  Proposition 15.1 is not used.

* **No trigger.**  The qualification of `M°^{+j}` (A3) reads the top clause
  of Definition 3.20(4) only through its connectivity, its C-atoms,
  `|p(Mℓ)| ≤ 3Λℓ` and `ρ(Mℓ) ≤ 2Γ`; it never reads the strict trigger (3.7).
  `TruncationCoreClauses` are the page-178 count clauses with the top clause
  stripped of (3.7) exactly (`truncationCountClauses_iff`).  In the
  particle-large alternative the trigger can fail for `M°` (the removed
  isolated roots are counted in `|p(Mℓ)|`), but the core clauses survive the
  removal (R5-core) and A3 holds under them (A3-core).
* **Nonempty top.**  The selection of `j = 2 − κ` lines needs a top atom.
  Under the root cap `s ≤ Λℓ` the top is nonempty in either alternative of
  (3.7): an atom-free top has `ρ(Mℓ) = 0` and only root lines, so
  `|p(Mℓ)| ≤ s ≤ Λℓ`.  The root cap is FRONT's (`s ≤ A_L` on the actual
  carrier, with `A_L ≤ Aℓ ≤ Λℓ` from (1.32)).
* **Ledger.**  `ρ(C) = ρ' + s(C) + R_top(C)` with `s(C) = s(M°) + j ≥ κ + j`,
  so GAIN's regular (9.51) on `C` gives on every leaf of the transported
  sequence `(υ/2)·#good + (d−1)(s(M°) − #bad) ≥ C13⁻¹(ρ' + κ) − 2(d−1)`.
* **Not (15.2').**  This lower bound does not imply (15.2') (it is negative
  when `ρ' + κ` is small).  The deficit is paid by the time factor of the
  class rate: the size certificate `Λℓ < 2|M°| + s` (`ParticleLargeSize`)
  and the pure-ℝ absorption of tree file 12's `Absorption` module.  The
  class rate itself is HUB's.

**Producer.**  `ParticleLargeBranchProducer` is assembled by
`particleLargeBranchProducer_of_named_producers` from GAIN's
`Section15CapsProducer`, the composite `ParticleLargeComposite` and cc's
transport `ArtificialRootTransportCore`.

This module freezes the definitions and targets of file 12 as `Prop`-valued
definitions; the proofs are in the companion modules.

Nonclaims: no Proposition 9.7 output, class rate, time integration or
(6.4)-type estimate is constructed or assumed here, and Proposition 6.3 is
not asserted.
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
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeTransport

noncomputable section

/-! ## The count clauses without the strict trigger -/

/-- Definition 3.20(4)'s top clause without the strict trigger (3.7): the top
is connected apart from empty root lines, has only C-atoms, `|p(Mℓ)| ≤ 3Λℓ`
and `ρ(Mℓ) ≤ 2Γ`. -/
structure TruncationTopCoreClause (parameters : MoleculeData.Definition320Parameters)
    (data : MoleculeData) (h : data.WellFormed) : Prop where
  connected : data.TopLayerConnectedApartFromEmptyRootLines
  onlyC : data.incidence.IsCAtomSet (data.layers.atomsAt data.layers.bounds.top)
  occurring : (data.layers.linesOccurringAt data.layers.bounds.top).card ≤
    3 * parameters.clusterCap parameters.ell
  recollision : data.incidence.recollisionNumber h.bondOrientation
      (data.layers.atomsAt data.layers.bounds.top) ≤ (2 * parameters.recollisionCap : ℕ)

/-- The strict trigger (3.7): `|p(Mℓ)| > Λℓ` or `ρ(Mℓ) > Γ`. -/
def TopTrigger (parameters : MoleculeData.Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed) : Prop :=
  (data.layers.linesOccurringAt data.layers.bounds.top).card >
      parameters.clusterCap parameters.ell ∨
    data.incidence.recollisionNumber h.bondOrientation
        (data.layers.atomsAt data.layers.bounds.top) > (parameters.recollisionCap : ℤ)

/-- The top clause is exactly the core top clause together with the trigger. -/
theorem definition320TruncationTopClause_iff (parameters : MoleculeData.Definition320Parameters)
    (data : MoleculeData) (h : data.WellFormed) :
    MoleculeData.Definition320TruncationTopClause parameters data h ↔
      TruncationTopCoreClause parameters data h ∧ TopTrigger parameters data h :=
  ⟨fun top => ⟨⟨top.1, top.2.1, top.2.2.1, top.2.2.2.1⟩, top.2.2.2.2⟩,
    fun both => ⟨both.1.connected, both.1.onlyC, both.1.occurring, both.1.recollision, both.2⟩⟩

/-- The page-178 count clauses with the top clause stripped of the strict
trigger (3.7). -/
structure TruncationCoreClauses (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule) : Prop where
  lowest : source.molecule.data.layers.bounds.ellLo = 1
  highest : source.molecule.data.layers.bounds.ellHi = parameters.ell
  lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan
  lowerA : ∀ layer : AtomLayer source.molecule.data.layers.bounds, layer.1 < parameters.ell →
    MoleculeData.ExactDefinition320ClauseAAt parameters source.molecule.data
      source.molecule.wellFormed layer
  lowerB : ∀ layer : AtomLayer source.molecule.data.layers.bounds, layer.1 < parameters.ell →
    source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer
  lowerForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
    layer.1 < parameters.ell →
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer
  initialForest : source.molecule.data.BottomInitialLinkGraphIsForest source.molecule.wellFormed
  top : TruncationTopCoreClause parameters source.molecule.data source.molecule.wellFormed

/-- The count clauses are exactly the core clauses together with the trigger. -/
theorem truncationCountClauses_iff (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule) :
    TruncationCountClauses parameters source ↔
      TruncationCoreClauses parameters source ∧
        TopTrigger parameters source.molecule.data source.molecule.wellFormed := by
  constructor
  · intro clauses
    obtain ⟨core, trigger⟩ := (definition320TruncationTopClause_iff parameters _ _).mp clauses.top
    exact ⟨⟨clauses.lowest, clauses.highest, clauses.lifespans, clauses.lowerA, clauses.lowerB,
      clauses.lowerForests, clauses.initialForest, core⟩, trigger⟩
  · intro both
    exact ⟨both.1.lowest, both.1.highest, both.1.lifespans, both.1.lowerA, both.1.lowerB,
      both.1.lowerForests, both.1.initialForest,
      (definition320TruncationTopClause_iff parameters _ _).mpr ⟨both.1.top, both.2⟩⟩

/-- The count clauses give the core clauses. -/
theorem truncationCoreClauses_of_count {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} (clauses : TruncationCountClauses parameters source) :
    TruncationCoreClauses parameters source :=
  ((truncationCountClauses_iff parameters source).mp clauses).1

/-! ## Target statements of file 12 -/

/-- (R5-core) The removal keeps the core clauses, with no trigger condition. -/
def RemovalCoreClauses : Prop :=
  ∀ (parameters : MoleculeData.Definition320Parameters) (source : InitialGainMolecule),
    TruncationCoreClauses parameters source → TruncationCoreClauses parameters (removal source)

/-- (A3-core) The qualification of `N^{+j}` for the relaxed caps under the
core clauses: A3 of tree file 10 without the trigger. -/
def ArtificialRootQualifiedCore : Prop :=
  ∀ (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)
    (source : InitialGainMolecule) (selection : ArtificialSelection source),
    TruncationCoreClauses (parameters.fParameters ell) source →
      LowerClauseD (parameters.fParameters ell) source →
      isoLines source = ∅ →
      source.molecule.data.incidence.NoTwoOvSegments →
      RegularLinkQualification source →
      QualifiedMember (artificialParameters parameters ell) .regular
        (artificialRoot source selection.lines)

/-- (A1-cap) Under the root cap `s ≤ Λℓ` the top layer is nonempty, in either
alternative of (3.7). -/
def TopNonemptyOfRootCap : Prop :=
  ∀ (parameters : MoleculeData.Definition320Parameters) (source : InitialGainMolecule),
    TruncationCountClauses parameters source →
      Proposition97Blueprint.rootCard source ≤ parameters.clusterCap parameters.ell →
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top).Nonempty

/-- (Size) The particle-large size certificate on the decorated class:
`Λℓ < 2|M°| + s`, i.e. `M°` (which has the atoms of `M`) has more than
`(Λℓ − s)/2` atoms. -/
def ParticleLargeSize : Prop :=
  ∀ (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)
    (source : InitialGainMolecule),
    TruncationCountClauses (parameters.fParameters ell) source →
      ¬ TopRecollisionLarge parameters.Gamma source →
      parameters.Lambda ell.1 <
        2 * (removal source).molecule.data.incidence.atomCount +
          Proposition97Blueprint.rootCard source

/-- (A5-PL) The composite under the root cap, on the original `M` with the
literal truncation clauses: a selection on `M°` exists, `M°^{+j}` is a
qualified regular member for the relaxed caps, its root number is
`s − |J(M)| + (2 − κ)`, its `ρ'` is that of `M`, and its corrected (7.1) lies
between `ρ' + κ` and `2ρ' + κ + 2 + 2Γ`. -/
def ParticleLargeComposite : Prop :=
  ∀ (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)
    (source : InitialGainMolecule),
    TruncationCountClauses (parameters.fParameters ell) source →
      LowerClauseD (parameters.fParameters ell) source →
      Proposition97Blueprint.rootCard source ≤ parameters.Lambda ell.1 →
      source.molecule.data.incidence.NoTwoOvSegments →
      RegularLinkQualification source →
      ∃ selection : ArtificialSelection (removal source),
        QualifiedMember (artificialParameters parameters ell) .regular
            (artificialRoot (removal source) selection.lines) ∧
          Proposition97Blueprint.rootCard (artificialRoot (removal source) selection.lines) +
              (isoLines source).card =
            Proposition97Blueprint.rootCard source + (2 - truncationTopKappa source) ∧
          truncationLowerRho (artificialRoot (removal source) selection.lines) =
            truncationLowerRho source ∧
          truncationLowerRho source + truncationTopKappa source ≤
            (artificialRoot (removal source) selection.lines).definition71Rho ∧
          (artificialRoot (removal source) selection.lines).definition71Rho ≤
            2 * truncationLowerRho source + truncationTopKappa source + 2 + 2 * parameters.Gamma

/-- **cc's core transport**: for a selection on `M°` whose carrier `M°^{+j}`
has corrected (7.1) between `ρ' + κ` and `2ρ' + κ + 2 + 2Γ`, every family of
Proposition 9.7 outputs on the carrier gives one sequence on `M°`, for every
aligned input of `M°`, with ledger at least `C13⁻¹(ρ' + κ) − 2(d−1)`.  No
branch of (3.7) and no class qualification is read. -/
def ArtificialRootTransportCore (d Gamma L : ℕ) (gainConstants constants : Constants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ (source : InitialGainMolecule) (selection : ArtificialSelection (removal source)),
      truncationLowerRho source + truncationTopKappa source ≤
          (artificialRoot (removal source) selection.lines).definition71Rho →
      (artificialRoot (removal source) selection.lines).definition71Rho ≤
          2 * truncationLowerRho source + truncationTopKappa source + 2 + 2 * parameters.Gamma →
      ∀ input : QualifiedSourceInput (removal source) .regular d parameters.epsilon,
        ActualInputAligned parameters input →
        (∀ roots : ExplicitRoots (artificialRoot (removal source) selection.lines),
          ∀ carrierInput : QualifiedSourceInput (artificialRoot (removal source) selection.lines)
              .regular d parameters.epsilon,
            ActualInputAligned parameters carrierInput →
            Nonempty (OutputAtRoots gainConstants roots carrierInput)) →
        Nonempty (BranchOutput constants input
          (constants.cThirteen⁻¹ * ((truncationLowerRho (removal source) : ℝ) +
              (truncationTopKappa (removal source) : ℝ)) - 2 * ((d : ℝ) - 1)))

/-- The core transport under the constant relations of tree file 11. -/
def ArtificialRootTransportCoreProducer : Prop :=
  ∀ (d Gamma L : ℕ) (gainConstants constants : Constants) (epsilonZero : ℝ),
    TransportConstants Gamma gainConstants constants epsilonZero →
      ArtificialRootTransportCore d Gamma L gainConstants constants epsilonZero

/-- **Producer of the particle-large sequence** on `M°` (Proposition 9.7 on
`M°^{+j}`), with lower bound `C13⁻¹(ρ' + κ) − 2(d−1)`, under the root cap
`s ≤ Λℓ`.  It reads neither alternative of (3.7); in the particle-large
alternative it is paired with the size certificate `ParticleLargeSize`. -/
def ParticleLargeBranchProducer (d Gamma L : ℕ) (constants : Constants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      TruncationQualified (parameters.fParameters ell) source →
      Proposition97Blueprint.rootCard source ≤ parameters.Lambda ell.1 →
      LinkQualified source →
      ∀ input : QualifiedSourceInput (removal source) .regular d parameters.epsilon,
        ActualInputAligned parameters input →
        Nonempty (BranchOutput constants input
          (constants.cThirteen⁻¹ * ((truncationLowerRho (removal source) : ℝ) +
              (truncationTopKappa (removal source) : ℝ)) - 2 * ((d : ℝ) - 1)))

/-- **Conditional assembly of the particle-large producer** from GAIN's
Chapter 15 caps producer, the composite (A5-PL) and cc's core transport.  The
producers are premises, not results. -/
theorem particleLargeBranchProducer_of_named_producers (d Gamma L : ℕ)
    (gainConstants constants : Constants) (epsilonZero : ℝ)
    (caps : Section15CapsProducer d Gamma L gainConstants epsilonZero)
    (composite : ParticleLargeComposite)
    (transport : ArtificialRootTransportCore d Gamma L gainConstants constants epsilonZero) :
    ParticleLargeBranchProducer d Gamma L constants epsilonZero := by
  intro parameters compatible sameL sameGamma epsilonSmall ell source qualified rootCap links
    input aligned
  obtain ⟨selection, member, _roots, _sameLower, lower, upper⟩ :=
    composite parameters ell source qualified.1 qualified.2 rootCap links.1 links.2
  exact transport parameters compatible sameL sameGamma epsilonSmall source selection lower upper
    input aligned fun explicit carrierInput carrierAligned =>
      caps parameters compatible sameL sameGamma epsilonSmall ell _ member explicit carrierInput
        carrierAligned

end

end Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge
