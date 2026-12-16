module

public import Boltzmann.Estimates.Section15QuantitativeCountCode
public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Boltzmann.Molecule.ComponentRestrictionInitialGain
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition73InputMeasurability

/-!
# Section 15 tree, file 9: removing the isolated empty top roots (statements)

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 assuming Proposition 15.1:

> "Suppose a particle line `p ∈ r(M_ℓ) = [s]` is an empty end in `M` and
> `p ∉ r(M_{ℓ−1})`; then it can be removed, as an empty end counts as one
> bad molecule, which does not affect (15.2)."

`J(M)` is `isoLines`: the root lines which are induced empty ends of `M_ℓ`,
are born in `M_ℓ` and carry no initial link and no initial gain
(`IsIsolatedTopRootLine`). Such a line meets no atom, so its complete
molecule component is the line alone. `M°` (`removal`) is the existing
canonical complete-component restriction of `M` to the components of the
lines outside `J(M)`, with the inherited physical labels and the existing
restriction of the original gain set. Nothing else is changed: the layer
bounds, every atom, every initial link, every gain end and every layer value
are retained.

This module freezes the definitions and the target statements of file 9 as
`Prop`-valued definitions. The proofs are in the companion modules.

The truncation predicate of main,
`InitialGainMolecule.ExactIsFTruncationErrorRepresentative parameters M`
(`Boltzmann/Molecule/InitialGainTruncationRepresentative.lean`), is not in
this worktree. Its conjuncts are, in order, the eight fields of
`TruncationCountClauses parameters M` together with `LowerClauseD parameters M`
(the author-corrected clause (1d) below the top). The targets below are
stated for this literal pair.

The whole identity `RemovalWholeIdentity` is HUB's producer. It is stated
only on the actual Definition 7.3 whole objects of `M` and `M°` (same
`f^A`, `τ`, `ε`, canonical schedule, presentations and labels, the same
boundary convention on every retained link, the gain scalar paid once). It is
never assumed by a theorem of this file.

Nonclaims: no proof is given here, nothing about Proposition 9.7, 6.3 or
equation (3.20) is asserted, and FRONT's positive-layer carrier is not used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeRemoval

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.Estimates.Section15QuantitativeCount
open scoped ENNReal NNReal

noncomputable section

/-! ## The literal truncation predicate pair -/

/-- The author-corrected clause (1d) of Definition 3.20(4) below the top
layer: the eighth conjunct of main's
`InitialGainMolecule.ExactIsFTruncationErrorRepresentative`. -/
def LowerClauseD (parameters : MoleculeData.Definition320Parameters)
    (source : InitialGainMolecule) : Prop :=
  ∀ layer : AtomLayer source.molecule.data.layers.bounds, layer.1 < parameters.ell →
    source.gain.Definition320ClauseDAt source.molecule.wellFormed layer

/-! ## The removal `M ↦ M°` -/

section Construction

variable (source : InitialGainMolecule)

/-- The complete components kept by the removal: those of the particle lines
outside `J(M)`. -/
def keptComponents : Finset source.molecule.data.incidence.MoleculeComponent :=
  (source.molecule.data.incidence.lineFinset.filter fun line =>
      ¬ IsIsolatedTopRootLine source line).image
    (source.molecule.data.incidence.moleculeComponentOfLine
      source.molecule.wellFormed.lineEndWellFormed)

/-- `M°` with the inherited physical labels: the canonical complete-component
restriction to `keptComponents`. -/
abbrev removalMolecule : LabeledMolecule :=
  canonicalComponentRestrictionLabeledMolecule source.molecule (keptComponents source)

/-- The gains of `M°`: the existing restriction of the original gain set. -/
def removalGain : InitialGainSet (removalMolecule source).data :=
  (canonicalComponentRestrictionRealization source.molecule.wellFormed
    (keptComponents source)).restrictInitialGain source.gain

/-- Page 178: the decorated molecule `M°`, i.e. `M` with `J(M)` removed. -/
abbrev removal : InitialGainMolecule :=
  ⟨removalMolecule source, removalGain source⟩

/-- The original identity of an atom of `M°`. -/
def removalAtomOf (atom : (removal source).molecule.data.incidence.Atom) :
    source.molecule.data.incidence.Atom :=
  ((componentRestrictionAtomNaming source.molecule.data (keptComponents source)).symm atom).1

/-- The original identity of a particle line of `M°`. -/
def removalLineOf (line : (removal source).molecule.data.incidence.Line) :
    source.molecule.data.incidence.Line :=
  ((componentRestrictionLineNaming source.molecule.data source.molecule.wellFormed
    (keptComponents source)).symm line).1

/-- The original identity of an edge of `M°`. -/
def removalEdgeOf (edge : (removal source).molecule.data.incidence.Edge) :
    source.molecule.data.incidence.Edge :=
  ((componentRestrictionEdgeNaming source.molecule.data (keptComponents source)).symm edge).1

/-- The original identity of a port of `M°`. -/
def removalPortOf (port : (removal source).molecule.data.incidence.Port) :
    source.molecule.data.incidence.Port :=
  ((componentRestrictionPortNaming source.molecule.data (keptComponents source)).symm port).1

/-- The original identity of an initial link of `M°`. -/
def removalLinkOf (link : (removal source).molecule.data.incidence.Link) :
    source.molecule.data.incidence.Link :=
  ((componentRestrictionLinkNaming source.molecule.data (keptComponents source)).symm link).1

/-- `M°` is full when `M` is: its edge forms are the original ones. -/
theorem removal_isFull (full : source.molecule.data.IsFull) :
    (removal source).molecule.data.IsFull := by
  change (componentRestrictionIncidence source.molecule.data source.molecule.wellFormed
    (keptComponents source)).IsFull
  change source.molecule.data.incidence.IsFull at full
  rw [RawIncidence.isFull_iff_no_fixedEnd] at full ⊢
  intro edge
  exact full (removalEdgeOf source edge)

end Construction

/-! ## HUB's whole identity (definition only) -/

section Whole

variable {d : ℕ}

/-- The actual Definition 7.3 whole PLUS object of a full decorated source:
the gain scalar paid once, times the original regular associated lower
integral of the zero-extended PLUS magnitude input. The schedule, branch
presentations and normalized labels are the source's own canonical ones, and
the initial-link factor is the original one with the given boundary
convention. This is the left-hand object of FRONT's
`actualPositiveLayerTruncation_fullPLUS_eq_physicalInput`. -/
def wholePlus (epsilon : ℝ) (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (source : InitialGainMolecule) (full : source.molecule.data.IsFull)
    (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
    (boundary : source.molecule.data.incidence.Link → InitialLinkBoundaryConvention) : ℝ≥0∞ :=
  ENNReal.ofReal (source.gain.factor d epsilon) *
    source.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      full source.molecule.wellFormed.linePathWellFormed
      source.molecule.wellFormed.definition73AtomBranchPresentationFamily epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput full lowest
          (Identity.equivFin : NormalizedLineLabeling source.molecule.data.incidence) tau fA
          (AdmissibleInitialLinkFactor.ofBoundary source.molecule.wellFormed Identity.equivFin
            epsilon boundary)) input))

/-- The start time `(ℓ − 1)τ` of a particle line born in the top layer `ℓ`. -/
def topStartTime (source : InitialGainMolecule) (tau : PositiveLayerWidth) : ℝ≥0 :=
  ((source.molecule.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1

/-- `‖f^A(t)‖_{L¹} = ∫ |f^A(t, x, v)| dx dv`. -/
def layerLOneNorm (fA : ApproximateOneParticleDensity d) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z : Boltzmann.PhasePoint d, ENNReal.ofReal |fA t z|

/-- HUB's whole identity for the removal (page 178), at the level of whole
integrals only:

`ε^{(d−1)s} · W(M) = ‖f^A((ℓ−1)τ)‖_{L¹}^{|J(M)|} · ε^{(d−1)s°} · W(M°)`,

where `W` is `wholePlus`, `s` and `s°` are the root numbers of `M` and `M°`,
and every retained link of `M°` keeps its original boundary convention.
This is a named target for HUB; no theorem here assumes it. -/
def RemovalWholeIdentity (epsilon : ℝ) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (source : InitialGainMolecule)
    (full : source.molecule.data.IsFull) (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
    (boundary : source.molecule.data.incidence.Link → InitialLinkBoundaryConvention) : Prop :=
  ENNReal.ofReal (epsilon ^ ((d - 1) * Boltzmann.HardSphere.Proposition97Blueprint.rootCard source)) *
      wholePlus epsilon tau fA source full lowest boundary =
    layerLOneNorm fA (topStartTime source tau) ^ (isoLines source).card *
      (ENNReal.ofReal (epsilon ^ ((d - 1) *
          Boltzmann.HardSphere.Proposition97Blueprint.rootCard (removal source))) *
        wholePlus epsilon tau fA (removal source) (removal_isFull source full) lowest
          (fun link => boundary (removalLinkOf source link)))

end Whole

/-! ## Target statements of file 9 -/

/-- (R1) Carriers and counts. Every atom, port and initial link of `M` is
retained, the retained lines are exactly those outside `J(M)`, labels are
read back, the gain set keeps its cardinality (no gain is dropped) and the
corrected `|H₀|` is unchanged. -/
def RemovalCarriers : Prop :=
  ∀ source : InitialGainMolecule,
    Function.Bijective (removalAtomOf source) ∧
      Function.Bijective (removalPortOf source) ∧
      Function.Bijective (removalLinkOf source) ∧
      Function.Injective (removalLineOf source) ∧
      (∀ line : source.molecule.data.incidence.Line,
        (∃ kept, removalLineOf source kept = line) ↔ ¬ IsIsolatedTopRootLine source line) ∧
      (∀ line, (removal source).molecule.labels line =
        source.molecule.labels (removalLineOf source line)) ∧
      (∀ line, (removal source).gain.LineHasInitialSupport (removal source).molecule.wellFormed line ↔
        source.gain.LineHasInitialSupport source.molecule.wellFormed (removalLineOf source line)) ∧
      (removal source).gain.ends.card = source.gain.ends.card ∧
      (removal source).molecule.data.incidence.lineCount + (isoLines source).card =
        source.molecule.data.incidence.lineCount ∧
      (removal source).initialSupportParticleNumber = source.initialSupportParticleNumber

/-- (R2) Roots: `s° + |J(M)| = s`, the root labels of `M°` are those of `M`
outside `J(M)`, and `J(M°) = ∅`. -/
def RemovalRoots : Prop :=
  ∀ source : InitialGainMolecule,
    Boltzmann.HardSphere.Proposition97Blueprint.rootCard (removal source) + (isoLines source).card =
        Boltzmann.HardSphere.Proposition97Blueprint.rootCard source ∧
      (removal source).molecule.labels.rootLabelSet (removal source).molecule.data.layers =
        source.molecule.labels.rootLabelSet source.molecule.data.layers \
          (isoLines source).image source.molecule.labels ∧
      isoLines (removal source) = ∅

/-- (R3) The page-178 profile `(|M|, ρ', κ)` is unchanged, and the corrected
(7.1) loses exactly the `|J(M)|` top crossings. -/
def RemovalProfile : Prop :=
  ∀ source : InitialGainMolecule,
    (removal source).molecule.data.incidence.atomCount =
        source.molecule.data.incidence.atomCount ∧
      truncationLowerRho (removal source) = truncationLowerRho source ∧
      truncationTopKappa (removal source) = truncationTopKappa source ∧
      (removal source).definition71Rho + (isoLines source).card = source.definition71Rho

/-- (R4) The page-178 bound `s° ≤ κ + ρ'`. -/
def RemovalRootBound : Prop :=
  ∀ source : InitialGainMolecule,
    Boltzmann.HardSphere.Proposition97Blueprint.rootCard (removal source) ≤
      truncationTopKappa source + truncationLowerRho source

/-- (R5) The Definition 3.20(4) clauses read by the count. For an `M`
satisfying them, `M°` satisfies them exactly when the strict top trigger
survives the removal: `Λ_ℓ + |J(M)| < |p(M_ℓ)|` or `Γ < ρ(M_ℓ)`. The isolated
empty roots are counted in `|p(M_ℓ)|`, so the trigger can fail for `M°`.
In the `ρ(M_ℓ) > Γ` branch of page 178 the second disjunct holds. In the
particle-large branch the trigger is not read from the count clauses of
`M°`: it comes from FRONT's same-E provenance (the first-bad core's own cap
failure, which excludes the empty-root spectators). -/
def RemovalClauses : Prop :=
  ∀ (parameters : MoleculeData.Definition320Parameters) (source : InitialGainMolecule),
    TruncationCountClauses parameters source →
      (TruncationCountClauses parameters (removal source) ↔
        (parameters.clusterCap parameters.ell + (isoLines source).card <
            (source.molecule.data.layers.linesOccurringAt
              source.molecule.data.layers.bounds.top).card ∨
          (parameters.recollisionCap : ℤ) <
            source.molecule.data.incidence.recollisionNumber
              source.molecule.wellFormed.bondOrientation
              (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)))

/-- (R6) The corrected lower clause (1d) is inherited by `M°`. -/
def RemovalClauseD : Prop :=
  ∀ (parameters : MoleculeData.Definition320Parameters) (source : InitialGainMolecule),
    source.molecule.data.layers.bounds.ellHi = parameters.ell →
      LowerClauseD parameters source → LowerClauseD parameters (removal source)

/-- (R7) Class compatibility: a gain-preserving Definition 3.3 equivalence
`M ≃ M'` gives `M° ≃ M'°` and `|J(M)| = |J(M')|`. -/
def RemovalClass : Prop :=
  ∀ first second : InitialGainMolecule,
    InitialGainMoleculeEquivalent first second →
      InitialGainMoleculeEquivalent (removal first) (removal second) ∧
        (isoLines first).card = (isoLines second).card

end

end Boltzmann.Estimates.Section15QuantitativeTreeRemoval
