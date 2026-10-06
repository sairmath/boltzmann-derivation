module

public import Boltzmann.Molecule.Definition320AtomFreeFixedRootFiberObstruction
public import Boltzmann.Molecule.DisjointUnionAtomFreeSummandAuxiliaryClusters

/-!
# Atom-free Definition-3.20 transport without a cluster-data premise

The exact C-skeleton, layer-cluster, and auxiliary-cluster-graph equivalences
construct the complete `AtomFreeSummandPreservesClusterData` bridge.  This file
specializes the earlier conditional representative-transport and fixed-root
fiber theorems to that constructor.  The source representative and strict
multi-layer hypotheses remain explicit throughout.

In particular, these results do not construct the required source
`IsFRepresentative`.  Consequently they prove no fixed root fiber inhabited
or infinite without that explicit hypothesis.  They do not by themselves
refute Proposition 3.25, and they do not alter the literal root-set subset
condition in the exact class-enumeration obstruction.

The subsequent all-line lifespan audit identifies `IsFRepresentative` as the
legacy local encoding: it omits the nonempty-lifespan boundary required by
Proposition 10.4(5).  Every result in this file is therefore about that legacy
predicate and does not transport the corrected `ExactIsFRepresentative`.
The word `Exact` in the final package type refers to its enumeration payload,
not to the corrected representative predicate.

The implementation reuses the explicit particle-line carrier equivalence
inside a Definition-3.3 molecule equivalence to separate stages by line count,
and the fieldwise equivalence between `Definition320FFiber` and
`Definition320RootFiber`; no carrier identification is taken by silent
definitional equality.  In particular, it does not identify a molecule's line
carrier with the strictly larger carrier of its atom-free extension.

Paper map: Definition 3.1(2), printed pages 25--26, fixes the line carrier;
Definition 3.3, printed page 26, supplies the molecule equivalence relation and
preservation of root labels; Definition 3.6(2), printed page 27, fixes the line
count; Definitions 3.18--3.20, printed pages 31--32, supply the occurring and
crossing line sets and the four representative clauses; and equation (3.17),
printed page 34, uses the literal condition `r(M) = H` on each regular-`F`
root fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace MoleculeData

/-- Adjoining one atom-free line preserves the legacy local
Definition-3.20 representative predicate on a strict multi-layer interval.
The target labeling remains arbitrary. -/
theorem isFRepresentative_withAtomFreeLine
    (parameters : Definition320Parameters) (M : LabeledMolecule)
    (hunion : M.data.withAtomFreeLine.WellFormed)
    (labels : LineLabeling M.data.withAtomFreeLine.incidence ℕ)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : IsFRepresentative parameters M) :
    IsFRepresentative parameters
      { data := M.data.withAtomFreeLine
        wellFormed := hunion
        labels := labels } :=
  isFRepresentative_withAtomFreeLine_of_atomFreeSummandPreservesClusterData
    parameters M hunion labels hlt
      (atomFreeSummandPreservesClusterData_construct
        M.data M.wellFormed hunion) hM

end MoleculeData

namespace LabeledMolecule

/-- The canonical fresh-labeled atom-free extension preserves the legacy
Definition-3.20 representative predicate on a strict multi-layer interval. -/
theorem isFRepresentative_withAtomFreeFreshLine
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    MoleculeData.IsFRepresentative parameters M.withAtomFreeFreshLine :=
  MoleculeData.isFRepresentative_withAtomFreeLine
    parameters M M.withAtomFreeFreshLine.wellFormed
      M.withAtomFreeFreshLine.labels hlt hM

/-- Every finite stage of the canonical atom-free sequence carries the exact
cluster-data bridge required by the earlier conditional iteration API. -/
theorem iteratedAtomFreeSummandPreservesClusterData
    (M : LabeledMolecule) :
    M.IteratedAtomFreeSummandPreservesClusterData := by
  intro n
  exact MoleculeData.atomFreeSummandPreservesClusterData_construct
    (M.withAtomFreeFreshLines n).data
    (M.withAtomFreeFreshLines n).wellFormed
    (M.withAtomFreeFreshLines (n + 1)).wellFormed

/-- A source legacy representative remains a legacy representative through
every finite atom-free iteration, with no separate cluster-data premise. -/
theorem isFRepresentative_withAtomFreeFreshLines
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    ∀ n : ℕ, MoleculeData.IsFRepresentative parameters
      (M.withAtomFreeFreshLines n) :=
  isFRepresentative_withAtomFreeFreshLines_of_iteratedAtomFreeSummandPreservesClusterData
    parameters M hlt (iteratedAtomFreeSummandPreservesClusterData M) hM

/-- The legacy Definition-3.20 fixed-`F` fiber at the source's literal root
carrier is infinite, assuming an explicit source representative. -/
theorem definition320FFiber_infinite_of_strictMultiLayerFRepresentative
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    Infinite
      (Definition320FFiber parameters
        (M.labels.rootLabelSet M.data.layers)) :=
  definition320FFiber_infinite_of_iteratedAtomFreeSummandPreservesClusterData
    parameters M hlt (iteratedAtomFreeSummandPreservesClusterData M) hM

/-- The generic legacy fixed-root presentation corresponding to the source's
literal root carrier is infinite, assuming an explicit source representative. -/
theorem definition320RootFiber_infinite_of_strictMultiLayerFRepresentative
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    Infinite
      (Definition320RootFiber
        (MoleculeData.IsFRepresentative parameters)
        (M.labels.rootLabelSet M.data.layers)) :=
  definition320RootFiber_infinite_of_iteratedAtomFreeSummandPreservesClusterData
    parameters M hlt (iteratedAtomFreeSummandPreservesClusterData M) hM

/-- The currently encoded Proposition-3.25 regular-`F` fiber, whose predicate
is still the legacy `IsFRepresentative`, is infinite at the source
representative's unchanged literal root carrier. -/
theorem proposition325FRootFiber_infinite_of_strictMultiLayerFRepresentative
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : MoleculeData.IsFRepresentative (parameters.fParameters ell) M) :
    Infinite
      (Proposition325FRootFiber parameters ell
        (M.labels.rootLabelSet M.data.layers)) :=
  proposition325FRootFiber_infinite_of_iteratedAtomFreeSummandPreservesClusterData
    parameters ell M hlt (iteratedAtomFreeSummandPreservesClusterData M) hM

/-- No finite enumeration exists for the generic legacy regular-`F` root
fiber selected by the source representative. -/
theorem no_finiteEnumeration_definition320RootFiber_of_strictMultiLayerFRepresentative
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : MoleculeData.IsFRepresentative parameters M) :
    FiniteEnumeration
        (Definition320RootFiber
          (MoleculeData.IsFRepresentative parameters)
          (M.labels.rootLabelSet M.data.layers)) →
      False :=
  no_finiteEnumeration_definition320RootFiber_of_iteratedAtomFreeSummandPreservesClusterData
    parameters M hlt (iteratedAtomFreeSummandPreservesClusterData M) hM

/-- The current Proposition-3.25 enumeration package is impossible when its
legacy regular-`F` field includes the literal root carrier of the supplied
representative.  This theorem does not apply to the corrected exact
representative predicate. -/
theorem not_proposition325ExactRootFiberClassEnumerations_of_strictMultiLayerFRepresentative
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (M : LabeledMolecule)
    (hlt : M.data.layers.bounds.ellLo < M.data.layers.bounds.ellHi)
    (hM : MoleculeData.IsFRepresentative (parameters.fParameters ell) M)
    (hrootBound : M.labels.rootLabelSet M.data.layers ⊆
      paperParticleLabelSet (parameters.A ell.1)) :
    Proposition325ExactRootFiberClassEnumerations parameters → False :=
  not_proposition325ExactRootFiberClassEnumerations_of_iteratedAtomFreeSummandPreservesClusterData
    parameters ell M hlt (iteratedAtomFreeSummandPreservesClusterData M)
      hM hrootBound

end LabeledMolecule

end

end Boltzmann.Molecule
