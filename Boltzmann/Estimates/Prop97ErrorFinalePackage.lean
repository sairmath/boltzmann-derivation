module

public import Boltzmann.Estimates.Prop97NormalizedErrorInterface
public import Boltzmann.Estimates.Prop97LargeRootNineTop
public import Boltzmann.HardSphere.ExactLayerCarrierBounds
public import Boltzmann.Molecule.Section10.InitialGainConnectionAlternative

/-!
# The `F^err` finale, part (b): the shared small-root clause package

Locked source: arXiv:2408.07818v3, end of Section 13.5, "The finale: the
case when `M ∈ F^err_{Λ_ℓ}`" (printed page 169):

> Now, suppose `ρ ≫ C*|H|`, then we can repeat exactly the same proof in
> Sections 11–13. The only place where Proposition 10.4 (9) is used (beyond
> Proposition 12.3 which is already taken cared of), is in layer selection
> (Definition 12.12). However, in this case we always have `ℓ₁ − 1 ≤ ℓ − 1`,
> so Proposition 10.4 (9) remains true for the set `r(M_{ℓ₁−1})`, therefore
> the proof goes exactly the same way as in the `M ∈ F_{Λ_ℓ}` case.

and Proposition 10.4(8) (printed page 98) for the normalized source.

`SmallRootClauses` lists exactly the source facts read by the existing
corrected small-root declarations of both families: the decorated regular
corrected 12.9(8)/12.13/12.15/12.17 chain with its literal-`L` terminal
charge count (`q1217_actual_half_none_uniform_retained_linked_charge_count`
and the original link identity replacement), the family-generic
Proposition 9.7 small-root heads (`QualifiedMember family`, read by
`cases family`), the class size bounds, and the private bounded-error drafts.
Their reads are
* `ellLo = 1`, `ellHi = ℓ` and the all-line lifespans;
* the shared per-layer carrier bound `ExactLayerCarrierBounded` with the
  layer's own caps at every layer (the size bounds, and the per-cluster
  recollision cap `≤ Γ` read at every layer, the top included);
* Clause B and the exact layer cluster forests at every layer;
* the corrected Clause D strictly below `ℓ` (Proposition 10.4(9) is queried
  only on the closed prefix of the selection boundary `ℓ₁ − 1 < ℓ`);
* `NoTwoOvSegments`;
* the at-most-two half of Proposition 10.4(8) (`AtMostTwoLinksPerEnd`) and
  the looplessness of the initial links (`LinksLoopless`), both read by the
  literal-`L` terminal charge count.
Nothing else is read on that path. In particular neither the regular strict
top component bound `< Λ_ℓ`, nor the regular top Clause D, nor the error's
"exactly one top component attains `Λ_ℓ`", nor the gain-or-one/two half of
(8) is a field. The bottom initial-link forest is read only through its
looplessness. (The regular large-root count, the Section 6 codes, HUB's
normalization and the Proposition 10.1 replacement majorant
`q1217_exists_actual_free_effective_majorant`, which has no small-root
consumer, read more; they are not on the small-root path.)

Both qualified families satisfy the package, and only through their
qualified membership: `SmallRootClauses.of_regular` (the regular member's
Clause C forest gives looplessness, its regular link qualification gives
`AtMostTwoLinksPerEnd`) and `SmallRootClauses.of_normalizedError` (the
candidate's own bounded `F^err` Clause C forest gives looplessness, the
candidate's actual link qualification gives `AtMostTwoLinksPerEnd`; for the
top carrier bound the top error clause `≤ Λ_ℓ` and the retained caps). A raw
`F^err` source has no (8) and is not a package instance. The generic
closed-prefix reader (`SmallRootClauses.closedPrefix_initialSupport_alternative`)
is Proposition 10.4(9) on a closed prefix strictly below the top, the only
range used by the layer selection.

The GAIN interface `Prop97NormalizedErrorInterface` is a byte-identical
snapshot (sha `30376f27…`, recorded in `cc_audit/gain_snapshot_manifest.json`).

Nonclaims: no small-root output, operation word, (9.51) or Proposition 9.7
is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97ErrorFinale

open Classical Boltzmann.Molecule
open Boltzmann.HardSphere.Proposition97Qualified

noncomputable section

/-! ## The package -/

/-- The source facts read by the corrected small-root chain, common to the
regular family and to normalized `F^err` candidates. -/
structure SmallRootClauses (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule) : Prop where
  lowest : source.molecule.data.layers.bounds.ellLo = 1
  highest : source.molecule.data.layers.bounds.ellHi = parameters.ell
  lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan
  carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
    ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
      (parameters.particleCap layer.1) (parameters.clusterCap layer.1) parameters.recollisionCap
  clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
    source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer
  forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
    source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer
  lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds, layer.1 < parameters.ell →
    source.gain.Definition320ClauseDAt source.molecule.wellFormed layer
  noTwo : source.molecule.data.incidence.NoTwoOvSegments
  atMostTwo : source.molecule.data.AtMostTwoLinksPerEnd
  loopless : source.molecule.data.LinksLoopless

namespace SmallRootClauses

variable {parameters : MoleculeData.Definition320Parameters} {source : InitialGainMolecule}

/-! ## The regular family -/

/-- **The regular family satisfies the package.** -/
theorem of_regular (member : QualifiedMember parameters .regular source) :
    SmallRootClauses parameters source := by
  have exact : source.ExactIsFRepresentative parameters := member.1
  have links : RegularLinkQualification source := member.2.regularLinks
  exact
    { lowest := exact.1
      highest := exact.2.1
      lifespans := exact.2.2.1
      carrier := fun layer => exactLayerCarrierBounded_of_clauseA parameters source.molecule.data
        source.molecule.wellFormed layer (exact.2.2.2.1 layer)
      clauseB := exact.2.2.2.2.1
      forests := exact.2.2.2.2.2.1.1
      lowerD := fun layer _ => exact.2.2.2.2.2.2 layer
      noTwo := member.2.noTwoOvSegments
      atMostTwo := links.atMostTwo
      loopless := source.molecule.data.largeRoot_linksLoopless_of_forest source.molecule.wellFormed
        exact.2.2.2.2.2.1.2 }

/-! ## Normalized `F^err` candidates -/

/-- The shared per-layer carrier bound of a bounded `F^err` source: its
Clause A strictly below `ℓ`, and at the top the error clause (component
cluster number `≤ Λ_ℓ`) with the retained root and per-cluster caps. -/
theorem carrier_of_boundedError (member : source.ExactIsFErrorRepresentativeBounded parameters)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
      (parameters.particleCap layer.1) (parameters.clusterCap layer.1)
      parameters.recollisionCap := by
  by_cases below : layer.1 < parameters.ell
  · exact exactLayerCarrierBounded_of_clauseA parameters source.molecule.data
      source.molecule.wellFormed layer (member.1.2.2.2.1 layer below)
  · have upper := (Finset.mem_Icc.mp layer.2).2
    have highest : source.molecule.data.layers.bounds.ellHi = parameters.ell := member.1.2.1
    have value : layer.1 = parameters.ell := by omega
    have top : layer = source.molecule.data.layers.bounds.top :=
      Subtype.ext (show layer.1 = source.molecule.data.layers.bounds.ellHi by omega)
    rw [value, top]
    exact ⟨member.2.1, member.1.2.2.2.2.1.1, member.2.2⟩

/-- **Normalized `F^err` candidates satisfy the package.** The candidate's
genuine bounded `F^err` membership gives the Definition 3.20 fields, its own
Clause C forest gives looplessness, and its actual link qualification gives
`AtMostTwoLinksPerEnd`. -/
theorem of_normalizedError (member : Proposition97NormalizedError.Member parameters source) :
    SmallRootClauses parameters source := by
  have bounded : source.ExactIsFErrorRepresentativeBounded parameters := member.1.1
  exact
    { lowest := bounded.1.1
      highest := bounded.1.2.1
      lifespans := bounded.1.2.2.1
      carrier := carrier_of_boundedError bounded
      clauseB := bounded.1.2.2.2.2.2.1
      forests := bounded.1.2.2.2.2.2.2.1.1
      lowerD := bounded.1.2.2.2.2.2.2.2
      noTwo := member.1.2.noTwoOvSegments
      atMostTwo := member.2.atMostTwo
      loopless := source.molecule.data.largeRoot_linksLoopless_of_forest source.molecule.wellFormed
        bounded.1.2.2.2.2.2.2.1.2 }

/-! ## Proposition 10.4(9) below the top -/

/-- **Proposition 10.4(9) on a closed prefix strictly below the top**, from
the package: Clause B at every layer and the corrected Clause D at the layers
`≤ upper < ℓ`. This is the range read by the layer selection
(`ℓ₁ − 1 < ℓ`). -/
theorem closedPrefix_initialSupport_alternative (clauses : SmallRootClauses parameters source)
    (upper : AtomLayer source.molecule.data.layers.bounds) (below : upper.1 < parameters.ell)
    (line : source.molecule.data.incidence.Line)
    (crossing : line ∈ source.molecule.data.layers.linesCrossingAt upper) :
    (∃ other ∈ source.molecule.data.layers.linesCrossingAt upper, other ≠ line ∧
      source.molecule.data.incidence.LinesConnectedVia
        (source.molecule.data.layers.regularClosedPrefixAtoms upper) line other) ∨
    source.molecule.data.incidence.LineConnectedToCycleWithin
      source.molecule.wellFormed.bondOrientation
      (source.molecule.data.layers.regularClosedPrefixAtoms upper) line ∨
    source.gain.FormsInitialSupportWithin source.molecule.wellFormed
      (source.molecule.data.layers.regularClosedPrefixAtoms upper) line :=
  source.molecule.data.initialGain_regularClosedPrefix_connection_alternative_of_clauses
    source.molecule.wellFormed source.gain upper
    (fun layer _ => clauses.clauseB layer)
    (fun layer atMost => clauses.lowerD layer (lt_of_le_of_lt atMost below)) line crossing

end SmallRootClauses

end

end Boltzmann.HardSphere.Proposition97ErrorFinale
