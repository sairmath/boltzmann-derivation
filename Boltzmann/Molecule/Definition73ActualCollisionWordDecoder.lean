module

public import Boltzmann.Molecule.Definition317CausalAtomDecoder
public import Boltzmann.Molecule.Definition317ActualChronologicalAtomReadiness

/-!
# Decode the actual intrinsic collision history into original atoms

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and the COMPLETE
Definition 3.17, including Footnote 6, and Definition 7.3. The actual strict
chronological occurrence at each index supplies its intrinsic unordered
physical pair. This list agrees exactly with the EXISTING ordered collision
history after forgetting only the orientation of each letter; repeated
pairs keep their original positions.

Starting from the EMPTY completed set, the existing causal decoder returns
the full chronological list of literal original atoms. A finite-list
induction derives the complete enabled-atom trace from the proved readiness
at each actual indexed prefix. Neither that trace nor any event/atom match
is a hypothesis. Only afterwards is the returned list's finite set read as
the exact original strict time filter.

The original C-only well-formed molecule, lowest layer one, regular state,
whole strict domain and injective real atom clocks are explicit. No fullness,
dimension bound, positive query, terminal exclusion, prescribed-layer band,
future extension, reduction oracle or oracle acceptance is assumed. Query
zero and the empty atom/history carriers remain included. This establishes
the finite causal decoder's actual-history correctness, not a replacement
for the paper's semantic topological-reduction or governing oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem enabledAtomTrace_of_indexedPrefix
    (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence)
    (count : ℕ) :
    ∀ (completed : AtomSubmolecule data)
      (pairs : Fin count → DistinctParticlePair data.incidence.lineCount)
      (atoms : Fin count → data.incidence.Atom),
      (∀ index : Fin count, IsEnabledNextCollisionAtom data
          (completed ∪ ((List.ofFn atoms).take index.val).toFinset) (atoms index) ∧
        NormalizedParticlePairIntersectsAtAtom data labels (pairs index) (atoms index)) →
      Definition317EnabledAtomTrace data labels completed (List.ofFn pairs) (List.ofFn atoms) := by
  classical
  induction count with
  | zero =>
      intro completed pairs atoms _steps
      simp only [List.ofFn_zero, Definition317EnabledAtomTrace]
  | succ count ih =>
      intro completed pairs atoms steps
      have first := steps 0
      have firstEnabled : IsEnabledNextCollisionAtom data completed (atoms 0) := by
        simpa only [Fin.val_zero, List.take_zero, List.toFinset_nil,
          Finset.union_empty] using first.1
      rw [List.ofFn_succ, List.ofFn_succ]
      refine ⟨firstEnabled, first.2, ?_⟩
      apply ih (insert (atoms 0) completed) (fun index => pairs index.succ)
        (fun index => atoms index.succ)
      intro index
      have step := steps index.succ
      have completedEq :
          completed ∪ ((List.ofFn atoms).take index.succ.val).toFinset =
            insert (atoms 0) completed ∪
              ((List.ofFn (fun next : Fin count => atoms next.succ)).take index.val).toFinset := by
        simp only [List.ofFn_succ, Fin.val_succ, List.take_succ_cons,
          List.toFinset_cons, Finset.union_insert, Finset.insert_union]
      exact ⟨completedEq ▸ step.1, step.2⟩

namespace MoleculeData.WellFormed

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Chronological" =>
  RawIncidence.LinePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "AtomAt" =>
  (fun index : Fin (Regular).strictPastCollisionCount =>
    Subtype.val (Subtype.val ((Chronological) index)))
local notation "PairAt" =>
  (fun index : Fin (Regular).strictPastCollisionCount =>
    (Subtype.mk
      (CollisionOccurrenceOn.particlePair
        (Subtype.val (RegularTrajectoryOn.strictPastCollisionOccurrenceEquiv Regular index)))
      (CollisionOccurrenceOn.particlePair_not_isDiag
        (Subtype.val (RegularTrajectoryOn.strictPastCollisionOccurrenceEquiv Regular index))) :
      DistinctParticlePair target.incidence.lineCount))

/-- The intrinsic occurrence-pair list is the EXISTING chronological
ordered history with only each letter's orientation forgotten. The exact
list positions, including repeated physical pairs, are unchanged. -/
theorem definition73AssembledIntrinsicCollisionPairs_eq_orderedPairs :
    List.ofFn PairAt =
      (Regular).strictPastCollisionOrderedPairs.map
        (fun pair => distinctParticlePair pair.1.1 pair.1.2 pair.2) := by
  unfold RegularTrajectoryOn.strictPastCollisionOrderedPairs
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext index
  apply Subtype.ext
  exact (Regular).strictPastCollisionOrderedPair_particlePair index

include hC firstLayer in
/-- The existing decoder, from EMPTY completed atoms and the actual
intrinsic unordered history, returns the complete actual chronological
original-atom list. Every step's readiness and pair incidence are derived. -/
theorem definition73DecodeActualCollisionPairs_eq_chronologicalAtoms :
    definition317DecodeCollisionPairs target labels ∅ (List.ofFn PairAt) =
      some (List.ofFn AtomAt) := by
  apply (hWF.definition317DecodeCollisionPairs_eq_some_iff labels ∅
    (List.ofFn PairAt) (List.ofFn AtomAt)).mpr
  apply enabledAtomTrace_of_indexedPrefix target labels
    (Regular).strictPastCollisionCount ∅ PairAt AtomAt
  intro index
  simpa only [Finset.empty_union] using
    definition73AssembledChronologicalCollisionAtom_enabled_at_prefix hWF hC firstLayer
      labels presentations tau hepsilon state hregular hD hinjective query index

include hC firstLayer in
/-- Reading the already-proved decoder result as a finite set gives
exactly the original strict time filter. No set equality substitutes for
the preceding eventwise list-decoding proof. -/
theorem definition73DecodeActualCollisionPairs_toFinset :
    (definition317DecodeCollisionPairs target labels ∅ (List.ofFn PairAt)).map List.toFinset =
      some (Finset.univ.filter
        (fun atom : target.incidence.Atom => state.2 atom < (query : ℝ))) := by
  rw [definition73DecodeActualCollisionPairs_eq_chronologicalAtoms hWF hC firstLayer
    labels presentations tau hepsilon state hregular hD hinjective query]
  change some (List.ofFn AtomAt).toFinset = _
  exact congrArg some
    (definition73AssembledChronologicalCollisionAtoms_toFinset hWF hC firstLayer
      labels presentations tau hepsilon state hregular hD hinjective query)

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
