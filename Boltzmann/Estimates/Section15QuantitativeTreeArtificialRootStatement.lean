module

public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalStatement
public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Section 15 tree, file 10: artificial roots on `M°` (statements)

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 assuming Proposition 15.1, Case 2, and Definition 3.20(1a)–(1d)
(printed pages 31–32).

The uniform route (ROOT, CC_BLUEPRINT_HANDOFF 09:56) applies Proposition 9.7
to `M°^{+j}`: on `j = 2 − κ` (natural subtraction, so `j = 0` when `κ ≥ 2`)
non-root lines through atoms of `M_ℓ`, the finish value is replaced by the
root sentinel. Nothing else changes: the incidence, the atom layers, the
start layers, the initial links, the gain ends and the physical labels are
literally those of `M°`. This is only a proof transport of the original
object; the original `M`, `Q`, `τ`, measure and `ε` are untouched.

`artificialParameters` are the Chapter 15 caps fixed by GAIN (ROOT 10:21,
`Section15Caps`): the original `fParameters` with, at the top layer `ℓ`,
particle cap `3Λ_ℓ + 2` and cluster cap `3Λ_ℓ + 1`, and recollision cap `2Γ`.
Every other layer keeps the original particle and cluster caps. The field
layout is that of `Proposition325Parameters.fParameters`.

This module freezes the definitions and target statements of file 10 as
`Prop`-valued definitions. The proofs are in the companion modules.

Nonclaims: no proof of Proposition 9.7 is given or assumed here; the
qualification target is a membership statement only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

open Classical Boltzmann.Molecule Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open scoped ENNReal NNReal

noncomputable section

/-! ## The relaxed Chapter 15 caps -/

/-- GAIN's `Section15Caps parameters ell` (ROOT 10:21): `fParameters` with the
top-layer particle and cluster caps raised to `3Λ_ℓ + 2` and `3Λ_ℓ + 1`, and
recollision cap `2Γ`; every other layer keeps `A_k` and `Λ_k`. -/
def artificialParameters (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) : MoleculeData.Definition320Parameters where
  ell := ell.1
  ell_positive := (Finset.mem_Icc.mp ell.2).1
  L := parameters.L
  ell_le_L := (Finset.mem_Icc.mp ell.2).2
  particleCap k := if k = ell.1 then 3 * parameters.Lambda ell.1 + 2 else parameters.A k
  clusterCap k := if k = ell.1 then 3 * parameters.Lambda ell.1 + 1 else parameters.Lambda k
  recollisionCap := 2 * parameters.Gamma

/-! ## The artificial-root molecule -/

section Construction

variable (data : MoleculeData) (chosen : Finset data.incidence.Line)

/-- The layers of `M^{+chosen}`: the chosen lines get the root sentinel;
bounds, atom layers and start layers are unchanged. -/
def artificialLayers : LayerData data.incidence where
  bounds := data.layers.bounds
  atomLayer := data.layers.atomLayer
  startLayer := data.layers.startLayer
  finishLayer line := if line ∈ chosen then .rootSentinel else data.layers.finishLayer line

/-- The molecule data of `M^{+chosen}`: same incidence and initial links. -/
abbrev artificialData : MoleculeData where
  incidence := data.incidence
  layers := artificialLayers data chosen
  links := data.links

/-- Only the lifespan clause reads a finish value, and the root sentinel
contains every layer. -/
theorem artificialData_wellFormed (wf : data.WellFormed) :
    (artificialData data chosen).WellFormed := by
  refine ⟨wf.linePathWellFormed, wf.atomsHaveTwoTopPorts, wf.atomsHaveTwoBottomPorts,
    wf.parentAcyclic, ⟨wf.layerWellFormed.parentLayersMonotone, ?_⟩,
    ⟨wf.initialLinkWellFormed.linkEnds_injective, wf.initialLinkWellFormed.ellLo_eq_one,
      wf.initialLinkWellFormed.endpoints_start_at_one⟩⟩
  intro atom line on
  have within := wf.layerWellFormed.atomsWithinLifespans on
  refine ⟨within.1, ?_⟩
  change (if line ∈ chosen then FinishLayer.rootSentinel else data.layers.finishLayer line).Contains
    (data.layers.atomLayer atom)
  split_ifs
  · trivial
  · exact within.2

end Construction

section Decorated

variable (source : InitialGainMolecule) (chosen : Finset source.molecule.data.incidence.Line)

/-- The same gain ends on `M^{+chosen}`. -/
def artificialGain : InitialGainSet (artificialData source.molecule.data chosen) where
  ends := source.gain.ends
  lowestLayer := source.gain.lowestLayer
  startsAtOne := source.gain.startsAtOne
  unlinked := source.gain.unlinked

/-- `M^{+chosen}`: the same decorated molecule with the chosen lines made
roots. The physical labels are the original ones. -/
abbrev artificialRoot : InitialGainMolecule :=
  ⟨⟨artificialData source.molecule.data chosen,
      artificialData_wellFormed source.molecule.data chosen source.molecule.wellFormed,
      source.molecule.labels⟩,
    artificialGain source chosen⟩

end Decorated

/-- Page 178's artificial roots on a decorated molecule: `2 − κ` distinct
non-root lines, each through an atom of the top layer `M_ℓ`. -/
structure ArtificialSelection (source : InitialGainMolecule) where
  lines : Finset source.molecule.data.incidence.Line
  card_eq : lines.card = 2 - truncationTopKappa source
  nonRoot : ∀ line ∈ lines, ¬ source.molecule.data.layers.IsRootLine line
  meetsTop : ∀ line ∈ lines, source.molecule.data.incidence.LineIntersectsAtomSet
    (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line

/-! ## Target statements of file 10 -/

/-- (A1) Existence of the selection for every nonempty top layer: `κ ≥ 2`
gives the empty selection, `κ = 1` the other line through an atom of the
unique top-meeting root, `κ = 0` the two lines through any top atom. -/
def ArtificialSelectionExists : Prop :=
  ∀ source : InitialGainMolecule,
    (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top).Nonempty →
      Nonempty (ArtificialSelection source)

/-- (A1') In the `ρ(M_ℓ) > Γ` branch the top layer is nonempty. -/
def TopNonemptyOfRecollision : Prop :=
  ∀ (source : InitialGainMolecule) (Gamma : ℕ),
    (Gamma : ℤ) < source.molecule.data.incidence.recollisionNumber
        source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) →
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top).Nonempty

/-- (A2) Counts of `M^{+chosen}` for non-root chosen lines through `M_ℓ`:
`s + |chosen|` roots with the added labels, `ρ'` unchanged, `κ + |chosen|`,
and the corrected (7.1) grows by exactly `|chosen|`. -/
def ArtificialRootCounts : Prop :=
  ∀ (source : InitialGainMolecule) (chosen : Finset source.molecule.data.incidence.Line),
    (∀ line ∈ chosen, ¬ source.molecule.data.layers.IsRootLine line ∧
      source.molecule.data.incidence.LineIntersectsAtomSet
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line) →
      Boltzmann.HardSphere.Proposition97Blueprint.rootCard (artificialRoot source chosen) =
          Boltzmann.HardSphere.Proposition97Blueprint.rootCard source + chosen.card ∧
        (artificialRoot source chosen).molecule.labels.rootLabelSet
            (artificialRoot source chosen).molecule.data.layers =
          source.molecule.labels.rootLabelSet source.molecule.data.layers ∪
            chosen.image source.molecule.labels ∧
        truncationLowerRho (artificialRoot source chosen) = truncationLowerRho source ∧
        truncationTopKappa (artificialRoot source chosen) = truncationTopKappa source + chosen.card ∧
        (artificialRoot source chosen).definition71Rho = source.definition71Rho + chosen.card

/-- (A3) The real qualification of `N^{+j}` for the relaxed caps, for a
decorated `N` with no isolated empty top root which satisfies the
Definition 3.20(4) count clauses and the corrected lower (1d) for the
original `fParameters`. `NoTwoOvSegments` and the regular link
qualification are not consequences of Definition 3.20; they are read from
`N` (where HUB's zero-measure bridge and the Proposition 10.1 normalization
supply them) and transported. Every Definition 3.20 clause of the top layer
of `N^{+j}` is derived. -/
def ArtificialRootQualified : Prop :=
  ∀ (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)
    (source : InitialGainMolecule) (selection : ArtificialSelection source),
    TruncationCountClauses (parameters.fParameters ell) source →
      LowerClauseD (parameters.fParameters ell) source →
      isoLines source = ∅ →
      source.molecule.data.incidence.NoTwoOvSegments →
      Boltzmann.HardSphere.Proposition97Qualified.RegularLinkQualification source →
      Boltzmann.HardSphere.Proposition97Qualified.QualifiedMember
        (artificialParameters parameters ell) .regular (artificialRoot source selection.lines)

/-- (A4) The two source qualifications are inherited by `M°` from `M`. -/
def RemovalSourceQualification : Prop :=
  ∀ source : InitialGainMolecule,
    (source.molecule.data.incidence.NoTwoOvSegments →
        (removal source).molecule.data.incidence.NoTwoOvSegments) ∧
      (Boltzmann.HardSphere.Proposition97Qualified.RegularLinkQualification source →
        Boltzmann.HardSphere.Proposition97Qualified.RegularLinkQualification (removal source))

/-- (A5) The composite for the `ρ(M_ℓ) > Γ` branch of page 178, on the
original `M` with the literal truncation clauses: a selection on `M°`
exists, `M°^{+j}` is a qualified regular member for the relaxed caps, its
root number is `s − |J(M)| + (2 − κ)`, its `ρ'` is that of `M`, and its
corrected (7.1) lies between `ρ'` and `2ρ' + κ + 2 + 2Γ`. -/
def ArtificialRootComposite : Prop :=
  ∀ (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)
    (source : InitialGainMolecule),
    TruncationCountClauses (parameters.fParameters ell) source →
      LowerClauseD (parameters.fParameters ell) source →
      (parameters.Gamma : ℤ) < source.molecule.data.incidence.recollisionNumber
        source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) →
      source.molecule.data.incidence.NoTwoOvSegments →
      Boltzmann.HardSphere.Proposition97Qualified.RegularLinkQualification source →
      ∃ selection : ArtificialSelection (removal source),
        Boltzmann.HardSphere.Proposition97Qualified.QualifiedMember
            (artificialParameters parameters ell) .regular
            (artificialRoot (removal source) selection.lines) ∧
          Boltzmann.HardSphere.Proposition97Blueprint.rootCard
              (artificialRoot (removal source) selection.lines) + (isoLines source).card =
            Boltzmann.HardSphere.Proposition97Blueprint.rootCard source +
              (2 - truncationTopKappa source) ∧
          truncationLowerRho (artificialRoot (removal source) selection.lines) =
            truncationLowerRho source ∧
          truncationLowerRho source ≤
            (artificialRoot (removal source) selection.lines).definition71Rho ∧
          (artificialRoot (removal source) selection.lines).definition71Rho ≤
            2 * truncationLowerRho source + truncationTopKappa source + 2 + 2 * parameters.Gamma

/-- (A6) The whole PLUS object does not read a finish value: it is literally
the same for `M^{+chosen}` and `M`. -/
def ArtificialRootWholePlus : Prop :=
  ∀ (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (source : InitialGainMolecule) (chosen : Finset source.molecule.data.incidence.Line)
    (full : source.molecule.data.IsFull) (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
    (boundary : source.molecule.data.incidence.Link → InitialLinkBoundaryConvention),
    wholePlus epsilon tau fA (artificialRoot source chosen) full lowest boundary =
      wholePlus epsilon tau fA source full lowest boundary

end

end Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
