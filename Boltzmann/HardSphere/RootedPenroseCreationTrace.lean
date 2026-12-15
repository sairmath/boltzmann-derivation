module

public import Boltzmann.HardSphere.RootedPenroseMolecule
public import Boltzmann.Molecule.OCreationDeletedClusterGraph
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Iterated O-creation for Proposition 5.10

This file records the concrete, dependent part of the construction of
`M_G` in proof part 1 of Proposition 5.10.  A trace consists only of actual
certified, label-preserving O-creations.  It starts at the fixed C-molecule
whose particle set is `[N]` and is tagged by a strictly ordered list of
possible overlaps.
At every step, the selected source edges are required to descend to the two
base edges named by that overlap under the cumulative reverse-deletion edge
map.

No existence of such a trace is asserted here.  In particular, the carrier
allocation and simultaneous-creation existence problem remains an explicit
boundary rather than an implicit choice.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## Generic finite chains of labeled O-creations -/

/-- A dependent finite chain of actual label-preserving O-creations from a
fixed labeled molecule. -/
inductive LabeledOCreationChain (start : LabeledMolecule) :
    LabeledMolecule → Type
  | nil : LabeledOCreationChain start start
  | snoc {current target : LabeledMolecule}
      (prior : LabeledOCreationChain start current)
      (created : LabeledOCreation current target) :
      LabeledOCreationChain start target

namespace LabeledOCreationChain

/-- The number of certified O-creations in a chain. -/
def length {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) : ℕ :=
  match chain with
  | .nil => 0
  | .snoc prior _ => prior.length + 1

/-- The cumulative reverse-deletion map from final edges back to initial
edges.  At one creation this is the deletion certificate's `edgeMap`; along
a chain these maps are composed in reverse chronological order. -/
def edgeToStart {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    target.data.incidence.Edge → start.data.incidence.Edge :=
  match chain with
  | .nil => id
  | .snoc prior created =>
      fun edge => prior.edgeToStart (created.creation.edgeMap edge)

@[simp]
theorem edgeToStart_nil {start : LabeledMolecule}
    (edge : start.data.incidence.Edge) :
    (LabeledOCreationChain.nil (start := start)).edgeToStart edge = edge :=
  rfl

@[simp]
theorem edgeToStart_snoc {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target)
    (edge : target.data.incidence.Edge) :
    (prior.snoc created).edgeToStart edge =
      prior.edgeToStart (created.creation.edgeMap edge) :=
  rfl

/-! ## Cumulative particle-line, layer, and label transport -/

/-- The cumulative exact equivalence from final particle lines back to the
initial labeled molecule. -/
def lineToStartEquiv {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    target.data.incidence.Line ≃ start.data.incidence.Line :=
  match chain with
  | .nil => Equiv.refl _
  | .snoc prior created =>
      created.creation.lineEquiv.trans prior.lineToStartEquiv

@[simp]
theorem lineToStartEquiv_nil_apply {start : LabeledMolecule}
    (line : start.data.incidence.Line) :
    (LabeledOCreationChain.nil
      (start := start)).lineToStartEquiv line = line :=
  rfl

@[simp]
theorem lineToStartEquiv_snoc_apply
    {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target)
    (line : target.data.incidence.Line) :
    (prior.snoc created).lineToStartEquiv line =
      prior.lineToStartEquiv (created.creation.lineEquiv line) :=
  rfl

/-- Every certified creation preserves the complete layer window, hence so
does an arbitrary finite creation chain. -/
theorem bounds_eq_start {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    target.data.layers.bounds = start.data.layers.bounds := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      exact created.creation.bounds_eq.trans ih

/-- Physical particle labels are transported exactly along the cumulative
line equivalence. -/
@[simp]
theorem label_lineToStartEquiv
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (line : target.data.incidence.Line) :
    target.labels line = start.labels (chain.lineToStartEquiv line) := by
  induction chain with
  | nil => rfl
  | @snoc current final prior created ih =>
      rw [created.label_map]
      exact ih (created.creation.lineEquiv line)

/-- Root-line status is preserved exactly by the cumulative line
equivalence. -/
theorem isRootLine_iff
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (line : target.data.incidence.Line) :
    target.data.layers.IsRootLine line ↔
      start.data.layers.IsRootLine (chain.lineToStartEquiv line) := by
  induction chain with
  | nil => rfl
  | @snoc current final prior created ih =>
      have hstep : final.data.layers.IsRootLine line ↔
          current.data.layers.IsRootLine
            (created.creation.lineEquiv line) := by
        unfold LayerData.IsRootLine
        rw [created.creation.finishLayer_map]
        exact (FinishLayer.cast_eq_rootSentinel_iff
          created.creation.bounds_eq
          (final.data.layers.finishLayer line)).symm
      exact hstep.trans (ih (created.creation.lineEquiv line))

/-- The complete physical particle-label set is invariant under a finite
chain of label-preserving O-creations. -/
theorem labelSet_eq_start
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    target.labels.labelSet = start.labels.labelSet := by
  ext label
  simp only [LineLabeling.mem_labelSet]
  constructor
  · rintro ⟨line, hlabel⟩
    refine ⟨chain.lineToStartEquiv line, ?_⟩
    exact (chain.label_lineToStartEquiv line).symm.trans hlabel
  · rintro ⟨line, hlabel⟩
    let targetLine := chain.lineToStartEquiv.symm line
    refine ⟨targetLine, ?_⟩
    have htransport := chain.label_lineToStartEquiv targetLine
    rw [chain.lineToStartEquiv.apply_symm_apply] at htransport
    exact htransport.trans hlabel

/-- The root-particle label set is invariant under a finite chain of
label-preserving O-creations. -/
theorem rootLabelSet_eq_start
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    target.labels.rootLabelSet target.data.layers =
      start.labels.rootLabelSet start.data.layers := by
  ext label
  simp only [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, hroot, hlabel⟩
    refine ⟨chain.lineToStartEquiv line,
      (chain.isRootLine_iff line).mp hroot, ?_⟩
    exact (chain.label_lineToStartEquiv line).symm.trans hlabel
  · rintro ⟨line, hroot, hlabel⟩
    let targetLine := chain.lineToStartEquiv.symm line
    refine ⟨targetLine, ?_, ?_⟩
    · apply (chain.isRootLine_iff targetLine).mpr
      simpa [targetLine]
    · have htransport := chain.label_lineToStartEquiv targetLine
      rw [chain.lineToStartEquiv.apply_symm_apply] at htransport
      exact htransport.trans hlabel

/-- Being supported on one displayed physical layer is invariant under a
finite certified creation chain. -/
theorem isSingleLayerAt_iff
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) (ell : ℕ) :
    Definition57IsSingleLayerAt ell target ↔
      Definition57IsSingleLayerAt ell start := by
  have hbounds := chain.bounds_eq_start
  have hlo := congrArg LayerBounds.ellLo hbounds
  have hhi := congrArg LayerBounds.ellHi hbounds
  constructor
  · rintro ⟨htargetLo, htargetHi⟩
    exact ⟨hlo.symm.trans htargetLo, hhi.symm.trans htargetHi⟩
  · rintro ⟨hstartLo, hstartHi⟩
    exact ⟨hlo.trans hstartLo, hhi.trans hstartHi⟩

/-- Exact cumulative transport of all-O-deleted clusters along the chain. -/
def deletedClusterEquiv {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    start.data.incidence.DeletedCluster ≃
      target.data.incidence.DeletedCluster :=
  match chain with
  | .nil => Equiv.refl _
  | .snoc prior created =>
      prior.deletedClusterEquiv.trans created.deletedClusterEquiv

@[simp]
theorem deletedClusterEquiv_nil_apply {start : LabeledMolecule}
    (cluster : start.data.incidence.DeletedCluster) :
    (LabeledOCreationChain.nil (start := start)).deletedClusterEquiv cluster =
      cluster :=
  rfl

@[simp]
theorem deletedClusterEquiv_snoc_apply
    {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target)
    (cluster : start.data.incidence.DeletedCluster) :
    (prior.snoc created).deletedClusterEquiv cluster =
      created.deletedClusterEquiv (prior.deletedClusterEquiv cluster) :=
  rfl

/-- Final edge ownership transported back through the cumulative cluster
equivalence is exactly ownership of its cumulative reverse-deletion image. -/
@[simp]
theorem deletedClusterEquiv_symm_deletedClusterOfEdge
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (edge : target.data.incidence.Edge) :
    chain.deletedClusterEquiv.symm
        (target.data.incidence.deletedClusterOfEdge edge) =
      start.data.incidence.deletedClusterOfEdge
        (chain.edgeToStart edge) := by
  induction chain with
  | nil => rfl
  | @snoc current final prior created ih =>
      change prior.deletedClusterEquiv.symm
          (created.creation.deletedClusterEquiv.symm
            (final.data.incidence.deletedClusterOfEdge edge)) = _
      rw [created.creation.deletedClusterEquiv_symm_deletedClusterOfEdge]
      exact ih (created.creation.edgeMap edge)

/-- Forward form of cumulative deleted-cluster ownership, specialized to an
edge whose cumulative reverse-deletion image is known. -/
theorem deletedClusterEquiv_deletedClusterOfEdge_of_edgeToStart_eq
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (edge : target.data.incidence.Edge)
    (startEdge : start.data.incidence.Edge)
    (hancestry : chain.edgeToStart edge = startEdge) :
    chain.deletedClusterEquiv
        (start.data.incidence.deletedClusterOfEdge startEdge) =
      target.data.incidence.deletedClusterOfEdge edge := by
  apply chain.deletedClusterEquiv.symm.injective
  rw [chain.deletedClusterEquiv.symm_apply_apply,
    chain.deletedClusterEquiv_symm_deletedClusterOfEdge, hancestry]

/-! The following nested `Option` carrier is the exact cumulative form of
`OCreation.oAtomEquivOption`.  A `none` at a given level is the atom inserted
by that creation; reaching the bottom carrier means that the atom was
already present in the initial molecule. -/

/-- Exact origin carrier for final O-atoms along a creation chain. -/
@[reducible]
def OAtomHistory {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) : Type :=
  match chain with
  | .nil => start.data.incidence.OAtom
  | .snoc prior _ => Option prior.OAtomHistory

/-- Cumulative exact classification of final O-atoms, obtained by composing
the one-step equivalences `OCreation.oAtomEquivOption`. -/
def oAtomEquivHistory {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    target.data.incidence.OAtom ≃ chain.OAtomHistory :=
  match chain with
  | .nil => Equiv.refl _
  | .snoc prior created =>
      created.creation.oAtomEquivOption.trans
        (Equiv.optionCongr prior.oAtomEquivHistory)

@[simp]
theorem oAtomEquivHistory_nil_apply {start : LabeledMolecule}
    (atom : start.data.incidence.OAtom) :
    (LabeledOCreationChain.nil
      (start := start)).oAtomEquivHistory atom = atom :=
  rfl

@[simp]
theorem oAtomEquivHistory_snoc_insertedOAtom
    {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target) :
    (prior.snoc created).oAtomEquivHistory
        created.creation.insertedOAtom = none := by
  change Equiv.optionCongr prior.oAtomEquivHistory
      (created.creation.oAtomEquivOption
        created.creation.insertedOAtom) = none
  rw [created.creation.oAtomEquivOption_insertedOAtom]
  rfl

@[simp]
theorem oAtomEquivHistory_snoc_symm_none
    {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target) :
    (prior.snoc created).oAtomEquivHistory.symm none =
      created.creation.insertedOAtom :=
  rfl

@[simp]
theorem oAtomEquivHistory_snoc_symm_some
    {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target)
    (history : prior.OAtomHistory) :
    (prior.snoc created).oAtomEquivHistory.symm (some history) =
      created.creation.optionToOAtom
        (some (prior.oAtomEquivHistory.symm history)) :=
  rfl

/-- Forget at which creation an O-atom was inserted, retaining only a
possible initial O-atom ancestor. -/
def initialOAtom? {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    chain.OAtomHistory → Option start.data.incidence.OAtom :=
  match chain with
  | .nil => some
  | .snoc prior _ => fun
      | none => none
      | some history => prior.initialOAtom? history

/-- If the initial molecule has no O-atoms, every inhabitant of the exact
history carrier is introduced at one of the creation steps. -/
theorem initialOAtom?_eq_none_of_isEmpty
    {start target : LabeledMolecule}
    [IsEmpty start.data.incidence.OAtom]
    (chain : LabeledOCreationChain start target)
    (history : chain.OAtomHistory) :
    chain.initialOAtom? history = none := by
  induction chain with
  | nil =>
      change start.data.incidence.OAtom at history
      exact isEmptyElim history
  | snoc prior created ih =>
      cases history with
      | none => rfl
      | some history => exact ih history

/-- Iterating the one-step cardinality theorem shows that a chain adds
exactly its length to the initial number of O-atoms. -/
theorem card_oAtom_eq_start_add_length
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    Fintype.card target.data.incidence.OAtom =
      Fintype.card start.data.incidence.OAtom + chain.length := by
  induction chain with
  | nil => simp [length]
  | snoc prior created ih =>
      rw [created.creation.card_oAtom_eq, ih]
      simp only [length]
      omega

/-- The copy in the final molecule of an atom already present initially. -/
def atomFromStart {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    start.data.incidence.Atom → target.data.incidence.Atom :=
  match chain with
  | .nil => id
  | .snoc prior created =>
      fun atom =>
        (created.creation.atomEquiv.symm (prior.atomFromStart atom)).1

@[simp]
theorem atomFromStart_nil {start : LabeledMolecule}
    (atom : start.data.incidence.Atom) :
    (LabeledOCreationChain.nil (start := start)).atomFromStart atom = atom :=
  rfl

@[simp]
theorem atomFromStart_snoc {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target)
    (atom : start.data.incidence.Atom) :
    (prior.snoc created).atomFromStart atom =
      (created.creation.atomEquiv.symm (prior.atomFromStart atom)).1 :=
  rfl

/-- Initial atoms retain their C/O kind throughout the creation chain. -/
theorem atomKind_atomFromStart {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (atom : start.data.incidence.Atom) :
    target.data.incidence.atomKind (chain.atomFromStart atom) =
      start.data.incidence.atomKind atom := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      exact (created.creation.atomKind_retained
        (prior.atomFromStart atom)).trans ih

/-- Cumulative transport embeds the initial atom carrier into the final atom
carrier. -/
theorem atomFromStart_injective {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    Function.Injective chain.atomFromStart := by
  induction chain with
  | nil => exact Function.injective_id
  | snoc prior created ih =>
      intro first second heq
      apply ih
      apply created.creation.atomEquiv.symm.injective
      exact Subtype.ext heq

/-- The finite set of atoms introduced by the steps of a creation chain,
transported to the final molecule. -/
noncomputable def insertedAtoms {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    Finset target.data.incidence.Atom :=
  match chain with
  | .nil => ∅
  | .snoc prior created => by
      classical
      exact insert created.creation.site.atom
        (prior.insertedAtoms.image fun atom =>
          (created.creation.atomEquiv.symm atom).1)

@[simp]
theorem insertedAtoms_nil {start : LabeledMolecule} :
    (LabeledOCreationChain.nil (start := start)).insertedAtoms = ∅ :=
  rfl

@[simp]
theorem insertedAtoms_snoc {start current target : LabeledMolecule}
    (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target) :
    (prior.snoc created).insertedAtoms =
      insert created.creation.site.atom
        (prior.insertedAtoms.image fun atom =>
          (created.creation.atomEquiv.symm atom).1) :=
  rfl

/-- Exact O-atom classification for a generic chain: every final O-atom is
either introduced by one trace step or is the transported copy of an
initial O-atom, and these are the only possibilities. -/
theorem atomKind_eq_O_iff_mem_insertedAtoms_or_fromStart
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (atom : target.data.incidence.Atom) :
    target.data.incidence.atomKind atom = .O ↔
      atom ∈ chain.insertedAtoms ∨
        ∃ startAtom : start.data.incidence.Atom,
          start.data.incidence.atomKind startAtom = .O ∧
            atom = chain.atomFromStart startAtom := by
  induction chain with
  | nil =>
      constructor
      · intro hO
        exact Or.inr ⟨atom, hO, rfl⟩
      · rintro (_ | ⟨startAtom, hO, rfl⟩)
        · simp at *
        · exact hO
  | @snoc current target prior created ih =>
      rw [created.creation.atomKind_eq_O_iff_inserted_or_retained]
      constructor
      · rintro (rfl | ⟨currentAtom, hO, rfl⟩)
        · exact Or.inl (by simp)
        · rcases (ih currentAtom).mp hO with hInserted | hInitial
          · exact Or.inl (by
              simp only [insertedAtoms_snoc, Finset.mem_insert,
                Finset.mem_image]
              exact Or.inr ⟨currentAtom, hInserted, rfl⟩)
          · rcases hInitial with ⟨startAtom, hStartO, hCurrent⟩
            exact Or.inr ⟨startAtom, hStartO, by
              simp only [atomFromStart_snoc]
              rw [hCurrent]⟩
      · intro h
        rcases h with hInserted | hInitial
        · simp only [insertedAtoms_snoc, Finset.mem_insert,
            Finset.mem_image] at hInserted
          rcases hInserted with hLast | ⟨currentAtom, hPrevious, hAtom⟩
          · exact Or.inl hLast
          · exact Or.inr ⟨currentAtom,
              (ih currentAtom).mpr (Or.inl hPrevious), hAtom.symm⟩
        · rcases hInitial with ⟨startAtom, hStartO, hAtom⟩
          exact Or.inr ⟨prior.atomFromStart startAtom,
            (ih (prior.atomFromStart startAtom)).mpr
              (Or.inr ⟨startAtom, hStartO, rfl⟩),
            by simpa only [atomFromStart_snoc] using hAtom⟩

/-- No atom already present initially is one of the atoms introduced by the
chain. -/
theorem atomFromStart_not_mem_insertedAtoms
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (atom : start.data.incidence.Atom) :
    chain.atomFromStart atom ∉ chain.insertedAtoms := by
  induction chain with
  | nil => simp
  | snoc prior created ih =>
      simp only [atomFromStart_snoc, insertedAtoms_snoc,
        Finset.mem_insert, Finset.mem_image, not_or]
      constructor
      · exact (created.creation.atomEquiv.symm
          (prior.atomFromStart atom)).2
      · rintro ⟨currentAtom, hCurrent, hEq⟩
        apply ih
        have hSubtype :
            created.creation.atomEquiv.symm currentAtom =
              created.creation.atomEquiv.symm
                (prior.atomFromStart atom) := by
          exact Subtype.ext hEq
        have hAtom : currentAtom = prior.atomFromStart atom :=
          created.creation.atomEquiv.symm.injective hSubtype
        simpa [hAtom] using hCurrent

/-- The inserted-atom set has one distinct member for every certified
creation in the chain. -/
theorem card_insertedAtoms_eq_length
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    chain.insertedAtoms.card = chain.length := by
  induction chain with
  | nil => rfl
  | @snoc current final prior created ih =>
      have hfresh : created.creation.site.atom ∉
          prior.insertedAtoms.image (fun atom =>
            (created.creation.atomEquiv.symm atom).1) := by
        intro hmem
        obtain ⟨atom, _, hmap⟩ := Finset.mem_image.mp hmem
        exact (created.creation.atomEquiv.symm atom).2 hmap
      have hinjective : Function.Injective (fun atom :
          current.data.incidence.Atom =>
            (created.creation.atomEquiv.symm atom).1) := by
        intro first second heq
        apply created.creation.atomEquiv.symm.injective
        exact Subtype.ext heq
      rw [insertedAtoms_snoc, Finset.card_insert_of_notMem hfresh,
        Finset.card_image_of_injective _ hinjective, ih]
      rfl

end LabeledOCreationChain

/-! ## A possible-overlap schedule and its ancestry certificates -/

/-- A chronological enumeration of a finite possible-overlap set.  The list
order records the sequence of actual creations.  It has no repeated overlap
and its underlying finite set is exactly `G`.

The chronological order is deliberately not required to equal the static
linear order on possible overlaps: Proposition 5.10 allows the parent-child
order of O-atoms on one ov-segment to be chosen separately. -/
structure Definition510OverlapSchedule {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base)) where
  orderedOverlaps : List (Definition510PossibleOverlap base)
  nodup : orderedOverlaps.Nodup
  toFinset_eq : orderedOverlaps.toFinset = G

namespace Definition510OverlapSchedule

/-- A canonical duplicate-free schedule obtained directly from the finite
possible-overlap set.  Its list order is an implementation enumeration; the
paper permits the chronological parent-child order to be chosen separately
from the static Penrose edge order. -/
def canonical {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base)) :
    Definition510OverlapSchedule base G where
  orderedOverlaps := G.toList
  nodup := G.nodup_toList
  toFinset_eq := G.toList_toFinset

@[simp]
theorem canonical_orderedOverlaps {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base)) :
    (canonical base G).orderedOverlaps = G.toList :=
  rfl

/-- In particular, every finite possible-overlap set admits a schedule;
only realization by certified O-creations remains an existence problem. -/
theorem nonempty {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base)) :
    Nonempty (Definition510OverlapSchedule base G) :=
  ⟨canonical base G⟩

/-- The number of scheduled steps is exactly the cardinality of `G`. -/
theorem length_eq_card {N ell : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    (schedule : Definition510OverlapSchedule base G) :
    schedule.orderedOverlaps.length = G.card := by
  rw [← List.toFinset_card_of_nodup schedule.nodup,
    schedule.toFinset_eq]

end Definition510OverlapSchedule

/-- A creation chain tagged by its chronological base-overlap list.  The
ancestry equations in `snoc` say that the two selected edges in the current
source molecule descend, through all earlier reverse-deletion maps, from
the two exact base edges of the overlap being created. -/
inductive Definition510TaggedCreationChain {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) :
    {target : LabeledMolecule} →
      LabeledOCreationChain (definition510BaseLabeledMolecule base) target →
      List (Definition510PossibleOverlap base) → Type
  | nil : Definition510TaggedCreationChain base
      (LabeledOCreationChain.nil
        (start := definition510BaseLabeledMolecule base)) []
  | snoc {current target : LabeledMolecule}
      {chain : LabeledOCreationChain
        (definition510BaseLabeledMolecule base) current}
      {orderedOverlaps : List (Definition510PossibleOverlap base)}
      (tagged : Definition510TaggedCreationChain base chain orderedOverlaps)
      (overlap : Definition510PossibleOverlap base)
      (created : LabeledOCreation current target)
      (firstAncestry :
        chain.edgeToStart created.creation.firstReplacement =
          overlap.firstEdge)
      (secondAncestry :
        chain.edgeToStart created.creation.secondReplacement =
          overlap.secondEdge) :
      Definition510TaggedCreationChain base (chain.snoc created)
        (orderedOverlaps ++ [overlap])

namespace Definition510TaggedCreationChain

/-- The number of creation certificates equals the length of the tag list. -/
theorem chain_length_eq_orderedOverlaps_length
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps) :
    chain.length = orderedOverlaps.length := by
  induction tagged with
  | nil => rfl
  | snoc tagged overlap created firstAncestry secondAncestry ih =>
      simp only [LabeledOCreationChain.length, List.length_append,
        List.length_cons, List.length_nil, ih]

/-- At a tagged step, cumulative cluster transport carries the first base
endpoint to the owner of the first selected current edge. -/
theorem firstSelected_deletedCluster
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {current target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (_tagged : Definition510TaggedCreationChain base chain orderedOverlaps)
    (overlap : Definition510PossibleOverlap base)
    (created : LabeledOCreation current target)
    (firstAncestry :
      chain.edgeToStart created.creation.firstReplacement =
        overlap.firstEdge) :
    chain.deletedClusterEquiv
        (base.1.data.incidence.deletedClusterOfEdge overlap.firstEdge) =
      current.data.incidence.deletedClusterOfEdge
        created.creation.firstReplacement := by
  exact chain.deletedClusterEquiv_deletedClusterOfEdge_of_edgeToStart_eq
    created.creation.firstReplacement overlap.firstEdge firstAncestry

/-- At a tagged step, cumulative cluster transport carries the second base
endpoint to the owner of the second selected current edge. -/
theorem secondSelected_deletedCluster
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {current target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (_tagged : Definition510TaggedCreationChain base chain orderedOverlaps)
    (overlap : Definition510PossibleOverlap base)
    (created : LabeledOCreation current target)
    (secondAncestry :
      chain.edgeToStart created.creation.secondReplacement =
        overlap.secondEdge) :
    chain.deletedClusterEquiv
        (base.1.data.incidence.deletedClusterOfEdge overlap.secondEdge) =
      current.data.incidence.deletedClusterOfEdge
        created.creation.secondReplacement := by
  exact chain.deletedClusterEquiv_deletedClusterOfEdge_of_edgeToStart_eq
    created.creation.secondReplacement overlap.secondEdge secondAncestry

/-- The inserted O-atom at a tagged step joins the cumulative images of the
two exact base deleted clusters named by its possible overlap. -/
theorem insertedOAtom_deletedClusterEndpoints
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {current target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps)
    (overlap : Definition510PossibleOverlap base)
    (created : LabeledOCreation current target)
    (firstAncestry :
      chain.edgeToStart created.creation.firstReplacement =
        overlap.firstEdge)
    (secondAncestry :
      chain.edgeToStart created.creation.secondReplacement =
        overlap.secondEdge) :
    target.data.incidence.deletedClusterEndpoints
        created.creation.target_wellFormed.atomsHaveTwoBottomPorts
        created.creation.insertedOAtom =
      Sym2.mk
        ((chain.snoc created).deletedClusterEquiv
          (base.1.data.incidence.deletedClusterOfEdge overlap.firstEdge))
        ((chain.snoc created).deletedClusterEquiv
          (base.1.data.incidence.deletedClusterOfEdge overlap.secondEdge)) := by
  have hFirstCurrent :=
    tagged.firstSelected_deletedCluster overlap created firstAncestry
  have hSecondCurrent :=
    tagged.secondSelected_deletedCluster overlap created secondAncestry
  have hFirst :
      created.creation.deletedClusterEquiv
          (current.data.incidence.deletedClusterOfEdge
            created.creation.firstReplacement) =
        (chain.snoc created).deletedClusterEquiv
          (base.1.data.incidence.deletedClusterOfEdge overlap.firstEdge) := by
    change created.deletedClusterEquiv
        (current.data.incidence.deletedClusterOfEdge
          created.creation.firstReplacement) =
      created.deletedClusterEquiv
        (chain.deletedClusterEquiv
          (base.1.data.incidence.deletedClusterOfEdge overlap.firstEdge))
    rw [hFirstCurrent]
  have hSecond :
      created.creation.deletedClusterEquiv
          (current.data.incidence.deletedClusterOfEdge
            created.creation.secondReplacement) =
        (chain.snoc created).deletedClusterEquiv
          (base.1.data.incidence.deletedClusterOfEdge overlap.secondEdge) := by
    change created.deletedClusterEquiv
        (current.data.incidence.deletedClusterOfEdge
          created.creation.secondReplacement) =
      created.deletedClusterEquiv
        (chain.deletedClusterEquiv
          (base.1.data.incidence.deletedClusterOfEdge overlap.secondEdge))
    rw [hSecondCurrent]
  rw [created.creation.deletedClusterEndpoints_insertedOAtom,
    hFirst, hSecond]

end Definition510TaggedCreationChain

/-! ## Exact traces realizing a finite set `G` -/

/-- A dependent realization trace for the molecule `M_G` of Proposition
5.10, relative to one explicit chronological schedule for `G`.

This structure packages only certificates; it does not assert that a target
or a sequence of O-creations exists for an arbitrary `G`. -/
structure Definition510CreationTrace {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base))
    (schedule : Definition510OverlapSchedule base G)
    (target : LabeledMolecule) where
  chain : LabeledOCreationChain
    (definition510BaseLabeledMolecule base) target
  tagged : Definition510TaggedCreationChain base chain
    schedule.orderedOverlaps

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- Every realized target remains in the fixed physical layer of the base
C-molecule. -/
theorem target_isSingleLayerAt
    (trace : Definition510CreationTrace base G schedule target) :
    Definition57IsSingleLayerAt ell target := by
  apply (trace.chain.isSingleLayerAt_iff ell).mpr
  exact ⟨base.1.lowestLayer_eq, base.1.highestLayer_eq⟩

/-- Every realized target retains the complete printed particle-label set
`[N]` of the base molecule. -/
theorem target_labelSet_eq_full
    (trace : Definition510CreationTrace base G schedule target) :
    target.labels.labelSet = Finset.Icc 1 N :=
  trace.chain.labelSet_eq_start.trans
    (definition510BaseLineLabeling_labelSet base)

/-- Root labels are preserved exactly from the base molecule.  The external
root subset `[s]` used by the rooted Penrose algorithm remains a separate
choice and is not conflated with this intrinsic molecule root set. -/
theorem target_rootLabelSet_eq_base
    (trace : Definition510CreationTrace base G schedule target) :
    target.labels.rootLabelSet target.data.layers =
      (definition510BaseLabeledMolecule base).labels.rootLabelSet
        (definition510BaseLabeledMolecule base).data.layers :=
  trace.chain.rootLabelSet_eq_start

/-- The cumulative reverse-deletion edge map from the realized target back
to the fixed base C-molecule. -/
def edgeToBase (trace : Definition510CreationTrace base G schedule target) :
    target.data.incidence.Edge → base.1.data.incidence.Edge :=
  trace.chain.edgeToStart

/-- The exact cumulative equivalence between deleted clusters of the base
C-molecule and deleted clusters of the realized target. -/
def deletedClusterEquiv
    (trace : Definition510CreationTrace base G schedule target) :
    base.1.data.incidence.DeletedCluster ≃
      target.data.incidence.DeletedCluster :=
  trace.chain.deletedClusterEquiv

/-- The cluster equivalence in the carrier used by the static possible-
overlap graph: base C-components correspond exactly to target clusters after
all target O-atoms are deleted. -/
def baseClusterEquivTargetDeletedCluster
    (trace : Definition510CreationTrace base G schedule target) :
    Definition510BaseCluster base ≃
      target.data.incidence.DeletedCluster :=
  (definition510BaseDeletedClusterEquiv base).symm.trans
    trace.deletedClusterEquiv

/-- The finite set of all trace-introduced atoms, viewed in the final target
carrier. -/
def insertedAtoms
    (trace : Definition510CreationTrace base G schedule target) :
    Finset target.data.incidence.Atom :=
  trace.chain.insertedAtoms

/-- The fixed base C-molecule has no O-atom identities. -/
theorem baseOAtomIsEmpty :
    IsEmpty
      (definition510BaseLabeledMolecule base).data.incidence.OAtom where
  false atom := by
    have hC := base.1.isCMolecule atom.1
    have hO := atom.2
    change base.1.data.incidence.atomKind atom.1 = .O at hO
    rw [hC] at hO
    cases hO

/-- Exact cumulative origin classification for target O-atoms.  Each
`Option.none` layer denotes the atom inserted at that trace step; the bottom
carrier denotes an O-atom inherited from the base. -/
def targetOAtomEquivHistory
    (trace : Definition510CreationTrace base G schedule target) :
    target.data.incidence.OAtom ≃ trace.chain.OAtomHistory :=
  trace.chain.oAtomEquivHistory

/-- No final O-atom history can reach an inherited base O-atom, because the
base is a C-molecule.  Thus every target O-atom is introduced at exactly one
level of the trace's nested one-step equivalence. -/
theorem targetOAtomHistory_has_no_base_origin
    (trace : Definition510CreationTrace base G schedule target)
    (atom : target.data.incidence.OAtom) :
    trace.chain.initialOAtom?
        (trace.targetOAtomEquivHistory atom) = none := by
  letI := baseOAtomIsEmpty (base := base)
  exact trace.chain.initialOAtom?_eq_none_of_isEmpty _

/-- Every base atom remains a C-atom in the target. -/
theorem atomFromBase_isC
    (trace : Definition510CreationTrace base G schedule target)
    (atom : base.1.data.incidence.Atom) :
    target.data.incidence.atomKind (trace.chain.atomFromStart atom) = .C := by
  rw [trace.chain.atomKind_atomFromStart]
  exact base.1.isCMolecule atom

/-- Exact classification for a Proposition-5.10 creation trace: because the
initial molecule is a C-molecule, the final O-atoms are precisely the atoms
introduced by the trace. -/
theorem target_atomKind_eq_O_iff_mem_insertedAtoms
    (trace : Definition510CreationTrace base G schedule target)
    (atom : target.data.incidence.Atom) :
    target.data.incidence.atomKind atom = .O ↔
      atom ∈ trace.insertedAtoms := by
  constructor
  · intro hO
    rcases (trace.chain.atomKind_eq_O_iff_mem_insertedAtoms_or_fromStart
      atom).mp hO with hInserted | ⟨baseAtom, hBaseO, _⟩
    · exact hInserted
    · change base.1.data.incidence.atomKind baseAtom = .O at hBaseO
      rw [base.1.isCMolecule baseAtom] at hBaseO
      contradiction
  · intro hInserted
    exact (trace.chain.atomKind_eq_O_iff_mem_insertedAtoms_or_fromStart
      atom).mpr (Or.inl hInserted)

/-- Finset form of the exact target O-atom classification. -/
theorem target_overlapAtoms_eq_insertedAtoms
    (trace : Definition510CreationTrace base G schedule target) :
    target.data.incidence.overlapAtoms = trace.insertedAtoms := by
  ext atom
  rw [target.data.incidence.mem_overlapAtoms,
    trace.target_atomKind_eq_O_iff_mem_insertedAtoms]

/-- The chain has exactly one certified creation for every member of `G`. -/
theorem chain_length_eq_card
    (trace : Definition510CreationTrace base G schedule target) :
    trace.chain.length = G.card :=
  trace.tagged.chain_length_eq_orderedOverlaps_length.trans
    schedule.length_eq_card

/-- O-atom carrier cardinality obtained by iterating the exact one-step
equivalence `OCreation.oAtomEquivOption`. -/
theorem card_targetOAtom_eq_card
    (trace : Definition510CreationTrace base G schedule target) :
    Fintype.card target.data.incidence.OAtom = G.card := by
  letI := baseOAtomIsEmpty (base := base)
  calc
    Fintype.card target.data.incidence.OAtom =
        Fintype.card
            (definition510BaseLabeledMolecule base).data.incidence.OAtom +
          trace.chain.length :=
      trace.chain.card_oAtom_eq_start_add_length
    _ = 0 + trace.chain.length := by rw [Fintype.card_eq_zero]
    _ = G.card := by rw [Nat.zero_add, trace.chain_length_eq_card]

/-- The final molecule contains exactly one distinct inserted atom for every
scheduled possible overlap. -/
theorem card_insertedAtoms_eq_card
    (trace : Definition510CreationTrace base G schedule target) :
    trace.insertedAtoms.card = G.card := by
  rw [← trace.target_overlapAtoms_eq_insertedAtoms,
    ← target.data.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
  exact trace.card_targetOAtom_eq_card

/-- Cardinal form of the exact O-atom classification. -/
theorem target_overlapAtomNumber_eq_card
    (trace : Definition510CreationTrace base G schedule target) :
    target.data.incidence.overlapAtomNumber = G.card := by
  rw [RawIncidence.overlapAtomNumber,
    ← target.data.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
  exact trace.card_targetOAtom_eq_card

end Definition510CreationTrace

/-! ## Carrier-exact realization of the selected graph -/

/-- The static possible-overlap multigraph restricted to exactly `G`.
This is the root-independent graph `Cl_G` used throughout proof parts 1 and
4 of Proposition 5.10. -/
def definition510PossibleOverlapGraphAt {N ell : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base)) :
    FiniteUndirectedMultigraph (Definition510BaseCluster base)
      {overlap : Definition510PossibleOverlap base // overlap ∈ G} where
  endpoints overlap :=
    (definition510PossibleOverlapGraph base).endpoints overlap.1

/-- The root-independent restriction is definitionally the graph used by
the rooted Penrose data, for every admissible external root set `[s]`. -/
theorem definition510PossibleOverlapGraphAt_eq_graphAt
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N) (G : Finset (Definition510PossibleOverlap base)) :
    definition510PossibleOverlapGraphAt base G =
      (definition510RootedTruncatedPenroseData base s_le_N).graphAt G :=
  rfl

/-- A packaged identity-level certificate identifying a concrete creation
trace with the static graph `Cl_G`.

Its endpoint law prevents an unjustified identification based only on equal
cardinalities, especially in the presence of parallel edges.  The later
chronological recursion constructs this package canonically from every
tagged trace, so it introduces no additional hypothesis.
-/
structure Definition510CreationGraphCertificate
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base G schedule target) where
  historyEquivSet : trace.chain.OAtomHistory ≃
    {overlap : Definition510PossibleOverlap base // overlap ∈ G}
  endpoints_map : ∀ history,
    (definition510PossibleOverlapGraphAt base G).endpoints
        (historyEquivSet history) =
      Sym2.map trace.baseClusterEquivTargetDeletedCluster.symm
        (target.data.incidence.deletedClusterEndpoints
          target.wellFormed.atomsHaveTwoBottomPorts
          (trace.targetOAtomEquivHistory.symm history))

namespace Definition510CreationGraphCertificate

open Boltzmann.Combinatorics

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base G schedule target}

/-- Every overlap identity selected by the history equivalence occurs in the
chronological schedule, because that schedule has underlying set exactly
`G`. -/
theorem historyEquivSet_mem_orderedOverlaps
    (certificate : Definition510CreationGraphCertificate trace)
    (history : trace.chain.OAtomHistory) :
    (certificate.historyEquivSet history).1 ∈
      schedule.orderedOverlaps := by
  have hmem : (certificate.historyEquivSet history).1 ∈
      schedule.orderedOverlaps.toFinset := by
    rw [schedule.toFinset_eq]
    exact (certificate.historyEquivSet history).2
  simpa using hmem

/-- Exact target-O-atom to selected-overlap identity equivalence. -/
def targetOAtomEquivSet
    (certificate : Definition510CreationGraphCertificate trace) :
    target.data.incidence.OAtom ≃
      {overlap : Definition510PossibleOverlap base // overlap ∈ G} :=
  trace.targetOAtomEquivHistory.trans certificate.historyEquivSet

@[simp]
theorem targetOAtomEquivSet_apply
    (certificate : Definition510CreationGraphCertificate trace)
    (atom : target.data.incidence.OAtom) :
    certificate.targetOAtomEquivSet atom =
      certificate.historyEquivSet
        (trace.targetOAtomEquivHistory atom) :=
  rfl

/-- Carrier-exact multigraph isomorphism between the concrete target's
all-O-deleted auxiliary graph and the static selected-overlap graph `Cl_G`.
Vertices use cumulative exact cluster transport, edges use the certified
O-atom-history/schedule equivalence, and parallel edges remain literal
identities. -/
def deletedClusterGraphIsoGraphAt
    (certificate : Definition510CreationGraphCertificate trace) :
    FiniteUndirectedMultigraphIso
      (target.data.incidence.deletedClusterGraph
        target.wellFormed.atomsHaveTwoBottomPorts)
      (definition510PossibleOverlapGraphAt base G) where
  vertexEquiv := trace.baseClusterEquivTargetDeletedCluster.symm
  edgeEquiv := certificate.targetOAtomEquivSet
  endpoints_map := by
    intro atom
    have hmap := certificate.endpoints_map
      (trace.targetOAtomEquivHistory atom)
    rw [trace.targetOAtomEquivHistory.symm_apply_apply] at hmap
    exact hmap

/-- Foresthood is transferred in both directions across the exact concrete
`M_G`/static-`Cl_G` multigraph isomorphism. -/
theorem deletedClusterGraph_isForest_iff_graphAt
    (certificate : Definition510CreationGraphCertificate trace) :
    (target.data.incidence.deletedClusterGraph
        target.wellFormed.atomsHaveTwoBottomPorts).IsForest ↔
      (definition510PossibleOverlapGraphAt base G).IsForest :=
  certificate.deletedClusterGraphIsoGraphAt.isForest_iff

/-- Rooted-data form of the same foresthood transfer. -/
theorem deletedClusterGraph_isForest_iff_rootedGraphAt
    {s : ℕ} (s_le_N : s ≤ N)
    (certificate : Definition510CreationGraphCertificate trace) :
    (target.data.incidence.deletedClusterGraph
        target.wellFormed.atomsHaveTwoBottomPorts).IsForest ↔
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G).IsForest := by
  rw [← definition510PossibleOverlapGraphAt_eq_graphAt
    base s_le_N G]
  exact certificate.deletedClusterGraph_isForest_iff_graphAt

end Definition510CreationGraphCertificate

/-! ## Canonical edge identities from the chronological schedule -/

namespace Definition510TaggedCreationChain

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}

/-- The final index of a `snoc` chain, transported across the exact chain-
length equation. -/
def finalCreationIndex
    {current target : LabeledMolecule}
    (prior : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current)
    (created : LabeledOCreation current target) :
    Fin (prior.snoc created).length :=
  Equiv.cast
    (congrArg Fin
      (LabeledOCreationChain.length.eq_2 current prior created).symm)
    (Fin.last prior.length)

/-- Embed a prior creation index into the extended chain index carrier. -/
def priorCreationIndex
    {current target : LabeledMolecule}
    (prior : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current)
    (created : LabeledOCreation current target)
    (index : Fin prior.length) : Fin (prior.snoc created).length :=
  Equiv.cast
    (congrArg Fin
      (LabeledOCreationChain.length.eq_2 current prior created).symm)
    index.castSucc

/-- Canonical exact equivalence from target O-atoms to chronological
creation indices.  The one-step `oAtomEquivOption` sends the new atom to
`none`; `finSuccEquivLast.symm` sends it to the final index. -/
noncomputable def oAtomEquivFin
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps) :
    target.data.incidence.OAtom ≃ Fin chain.length := by
  induction tagged with
  | nil =>
      letI : IsEmpty
          (definition510BaseLabeledMolecule base).data.incidence.OAtom :=
        Definition510CreationTrace.baseOAtomIsEmpty (base := base)
      let emptyEquiv :
          (definition510BaseLabeledMolecule base).data.incidence.OAtom ≃
            Fin 0 :=
        Equiv.equivOfIsEmpty _ _
      exact emptyEquiv.trans
        (Equiv.cast (congrArg Fin
          (LabeledOCreationChain.length.eq_1
            (start := definition510BaseLabeledMolecule base)).symm))
  | @snoc current target prior orderedOverlaps priorTagged overlap created
      firstAncestry secondAncestry ih =>
      let stepIndexEquiv : Option (Fin prior.length) ≃
          Fin (prior.snoc created).length :=
        (finSuccEquivLast (n := prior.length)).symm.trans
          (Equiv.cast (congrArg Fin
            (LabeledOCreationChain.length.eq_2 current prior created).symm))
      exact created.creation.oAtomEquivOption.trans
        ((Equiv.optionCongr ih).trans stepIndexEquiv)

@[simp]
theorem oAtomEquivFin_snoc_insertedOAtom
    {current target : LabeledMolecule}
    {prior : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (priorTagged : Definition510TaggedCreationChain base prior orderedOverlaps)
    (overlap : Definition510PossibleOverlap base)
    (created : LabeledOCreation current target)
    (firstAncestry :
      prior.edgeToStart created.creation.firstReplacement =
        overlap.firstEdge)
    (secondAncestry :
      prior.edgeToStart created.creation.secondReplacement =
        overlap.secondEdge) :
    (Definition510TaggedCreationChain.snoc priorTagged overlap created
      firstAncestry secondAncestry).oAtomEquivFin
        created.creation.insertedOAtom =
      finalCreationIndex prior created := by
  simp [oAtomEquivFin, finalCreationIndex]
  rfl

@[simp]
theorem oAtomEquivFin_snoc_retainedOAtom
    {current target : LabeledMolecule}
    {prior : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (priorTagged : Definition510TaggedCreationChain base prior orderedOverlaps)
    (overlap : Definition510PossibleOverlap base)
    (created : LabeledOCreation current target)
    (firstAncestry :
      prior.edgeToStart created.creation.firstReplacement =
        overlap.firstEdge)
    (secondAncestry :
      prior.edgeToStart created.creation.secondReplacement =
        overlap.secondEdge)
    (atom : current.data.incidence.OAtom) :
    (Definition510TaggedCreationChain.snoc priorTagged overlap created
      firstAncestry secondAncestry).oAtomEquivFin
        (created.creation.optionToOAtom (some atom)) =
      priorCreationIndex prior created (priorTagged.oAtomEquivFin atom) := by
  have hoption :
      created.creation.oAtomEquivOption
          (created.creation.optionToOAtom (some atom)) = some atom :=
    created.creation.oAtomEquivOption.apply_symm_apply (some atom)
  simp [oAtomEquivFin, priorCreationIndex, hoption]
  exact finSuccEquivLast_symm_some _

/-- Cast chronological indices to list indices using the exact equality
between chain length and schedule length. -/
def creationIndexEquivScheduleIndex
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps) :
    Fin chain.length ≃ Fin orderedOverlaps.length :=
  Equiv.cast (congrArg Fin
    tagged.chain_length_eq_orderedOverlaps_length)

/-- Duplicate-free chronological list lookup is an exact equivalence from
creation indices to literal scheduled overlap identities. -/
def creationIndexEquivOrderedOverlaps
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps)
    (hnodup : orderedOverlaps.Nodup) :
    Fin chain.length ≃
      {overlap : Definition510PossibleOverlap base //
        overlap ∈ orderedOverlaps} :=
  tagged.creationIndexEquivScheduleIndex.trans
    (List.Nodup.getEquiv orderedOverlaps hnodup)

@[simp]
theorem equivCastFin_val {first second : ℕ}
    (h : first = second) (index : Fin first) :
    ((Equiv.cast (congrArg Fin h)) index).1 = index.1 := by
  subst second
  rfl

@[simp]
theorem castCongrArgFin_val {first second : ℕ}
    (h : first = second) (index : Fin first) :
    (cast (congrArg Fin h) index).1 = index.1 := by
  subst second
  rfl

@[simp]
theorem finalCreationIndex_val
    {current target : LabeledMolecule}
    (prior : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current)
    (created : LabeledOCreation current target) :
    (finalCreationIndex prior created).1 = prior.length := by
  change ((Equiv.cast
      (congrArg Fin
        (LabeledOCreationChain.length.eq_2
          current prior created).symm)
      (Fin.last prior.length)).1 = prior.length)
  rw [equivCastFin_val]
  rfl
  exact (LabeledOCreationChain.length.eq_2
    current prior created).symm

@[simp]
theorem priorCreationIndex_val
    {current target : LabeledMolecule}
    (prior : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current)
    (created : LabeledOCreation current target)
    (index : Fin prior.length) :
    (priorCreationIndex prior created index).1 = index.1 := by
  change ((Equiv.cast
      (congrArg Fin
        (LabeledOCreationChain.length.eq_2
          current prior created).symm)
      index.castSucc).1 = index.1)
  rw [equivCastFin_val]
  rfl
  exact (LabeledOCreationChain.length.eq_2
    current prior created).symm

@[simp]
theorem creationIndexEquivScheduleIndex_val
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps)
    (index : Fin chain.length) :
    (tagged.creationIndexEquivScheduleIndex index).1 = index.1 := by
  exact equivCastFin_val
    tagged.chain_length_eq_orderedOverlaps_length index

theorem creationIndexEquivOrderedOverlaps_final
    {current target : LabeledMolecule}
    {prior : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (priorTagged : Definition510TaggedCreationChain base prior orderedOverlaps)
    (overlap : Definition510PossibleOverlap base)
    (created : LabeledOCreation current target)
    (firstAncestry :
      prior.edgeToStart created.creation.firstReplacement =
        overlap.firstEdge)
    (secondAncestry :
      prior.edgeToStart created.creation.secondReplacement =
        overlap.secondEdge)
    (hnodup : (orderedOverlaps ++ [overlap]).Nodup) :
    ((Definition510TaggedCreationChain.snoc priorTagged overlap created
        firstAncestry secondAncestry).creationIndexEquivOrderedOverlaps
          hnodup (finalCreationIndex prior created)).1 = overlap := by
  change (orderedOverlaps ++ [overlap]).get _ = overlap
  let finalScheduleIndex : Fin (orderedOverlaps ++ [overlap]).length :=
    (Definition510TaggedCreationChain.snoc priorTagged overlap created
      firstAncestry secondAncestry).creationIndexEquivScheduleIndex
        (finalCreationIndex prior created)
  have hval :
      finalScheduleIndex.1 = orderedOverlaps.length := by
    rw [creationIndexEquivScheduleIndex_val, finalCreationIndex_val,
      priorTagged.chain_length_eq_orderedOverlaps_length]
  let appendedLast : Fin (orderedOverlaps ++ [overlap]).length :=
    ⟨orderedOverlaps.length, by simp⟩
  have hindex : finalScheduleIndex = appendedLast := Fin.ext hval
  change (orderedOverlaps ++ [overlap]).get finalScheduleIndex = overlap
  rw [hindex, List.get_eq_getElem]
  simp [appendedLast]

theorem creationIndexEquivOrderedOverlaps_prior
    {current target : LabeledMolecule}
    {prior : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) current}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (priorTagged : Definition510TaggedCreationChain base prior orderedOverlaps)
    (overlap : Definition510PossibleOverlap base)
    (created : LabeledOCreation current target)
    (firstAncestry :
      prior.edgeToStart created.creation.firstReplacement =
        overlap.firstEdge)
    (secondAncestry :
      prior.edgeToStart created.creation.secondReplacement =
        overlap.secondEdge)
    (hnodup : (orderedOverlaps ++ [overlap]).Nodup)
    (index : Fin prior.length) :
    ((Definition510TaggedCreationChain.snoc priorTagged overlap created
        firstAncestry secondAncestry).creationIndexEquivOrderedOverlaps
          hnodup (priorCreationIndex prior created index)).1 =
      (priorTagged.creationIndexEquivOrderedOverlaps
        hnodup.of_append_left index).1 := by
  change (orderedOverlaps ++ [overlap]).get _ = orderedOverlaps.get _
  let extendedScheduleIndex : Fin (orderedOverlaps ++ [overlap]).length :=
    (Definition510TaggedCreationChain.snoc priorTagged overlap created
      firstAncestry secondAncestry).creationIndexEquivScheduleIndex
        (priorCreationIndex prior created index)
  let priorScheduleIndex : Fin orderedOverlaps.length :=
    priorTagged.creationIndexEquivScheduleIndex index
  have hval :
      extendedScheduleIndex.1 = priorScheduleIndex.1 := by
    simp [extendedScheduleIndex, priorScheduleIndex]
  let priorInExtended : Fin (orderedOverlaps ++ [overlap]).length :=
    ⟨priorScheduleIndex.1, by
      exact Nat.lt_of_lt_of_le priorScheduleIndex.2
        (by simp : orderedOverlaps.length ≤
          (orderedOverlaps ++ [overlap]).length)⟩
  have hindex : extendedScheduleIndex = priorInExtended := Fin.ext hval
  change (orderedOverlaps ++ [overlap]).get extendedScheduleIndex =
    orderedOverlaps.get priorScheduleIndex
  rw [hindex, List.get_eq_getElem, List.get_eq_getElem]
  simp [priorInExtended]

/-- The canonical chronological edge identity preserves the two exact
deleted-cluster endpoints.  This is the recursive core of the concrete
auxiliary-graph/static-graph identification. -/
theorem oAtomEquivFin_endpoints_map
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps)
    (hnodup : orderedOverlaps.Nodup)
    (atom : target.data.incidence.OAtom) :
    definition510PossibleOverlapEndpoints base
        ((tagged.creationIndexEquivOrderedOverlaps hnodup
          (tagged.oAtomEquivFin atom)).1) =
      Sym2.map
        (chain.deletedClusterEquiv.symm.trans
          (definition510BaseDeletedClusterEquiv base))
        (target.data.incidence.deletedClusterEndpoints
          target.wellFormed.atomsHaveTwoBottomPorts atom) := by
  induction tagged with
  | nil =>
      exact False.elim ((Definition510CreationTrace.baseOAtomIsEmpty
        (base := base)).false atom)
  | @snoc current final prior priorOverlaps priorTagged overlap created
      firstAncestry secondAncestry ih =>
      have priorNodup : priorOverlaps.Nodup := hnodup.of_append_left
      cases hoption : created.creation.oAtomEquivOption atom with
      | none =>
          have hatom : atom = created.creation.insertedOAtom := by
            apply created.creation.oAtomEquivOption.injective
            exact hoption.trans
              created.creation.oAtomEquivOption_insertedOAtom.symm
          subst atom
          rw [oAtomEquivFin_snoc_insertedOAtom,
            creationIndexEquivOrderedOverlaps_final]
          rw [priorTagged.insertedOAtom_deletedClusterEndpoints overlap
            created firstAncestry secondAncestry]
          change Sym2.mk
              (base.1.data.incidence.moleculeComponentOfEdge
                overlap.firstEdge)
              (base.1.data.incidence.moleculeComponentOfEdge
                overlap.secondEdge) =
            Sym2.map
              ((prior.snoc created).deletedClusterEquiv.symm.trans
                (definition510BaseDeletedClusterEquiv base))
              (Sym2.mk
                ((prior.snoc created).deletedClusterEquiv
                  (base.1.data.incidence.deletedClusterOfEdge
                    overlap.firstEdge))
                ((prior.snoc created).deletedClusterEquiv
                  (base.1.data.incidence.deletedClusterOfEdge
                    overlap.secondEdge)))
          rw [Sym2.map_mk]
          apply congrArg₂ Sym2.mk
          · change base.1.data.incidence.moleculeComponentOfEdge
                overlap.firstEdge =
              definition510BaseDeletedClusterEquiv base
                ((prior.snoc created).deletedClusterEquiv.symm
                  ((prior.snoc created).deletedClusterEquiv
                    (base.1.data.incidence.deletedClusterOfEdge
                      overlap.firstEdge)))
            rw [(prior.snoc created).deletedClusterEquiv.symm_apply_apply,
              definition510BaseDeletedClusterEquiv_apply_edge]
          · change base.1.data.incidence.moleculeComponentOfEdge
                overlap.secondEdge =
              definition510BaseDeletedClusterEquiv base
                ((prior.snoc created).deletedClusterEquiv.symm
                  ((prior.snoc created).deletedClusterEquiv
                    (base.1.data.incidence.deletedClusterOfEdge
                      overlap.secondEdge)))
            rw [(prior.snoc created).deletedClusterEquiv.symm_apply_apply,
              definition510BaseDeletedClusterEquiv_apply_edge]
      | some sourceAtom =>
          have hatom : atom =
              created.creation.optionToOAtom (some sourceAtom) := by
            apply created.creation.oAtomEquivOption.injective
            exact hoption.trans
              (created.creation.oAtomEquivOption.apply_symm_apply
                (some sourceAtom)).symm
          subst atom
          rw [oAtomEquivFin_snoc_retainedOAtom,
            creationIndexEquivOrderedOverlaps_prior]
          calc
            definition510PossibleOverlapEndpoints base
                ((priorTagged.creationIndexEquivOrderedOverlaps priorNodup
                  (priorTagged.oAtomEquivFin sourceAtom)).1) =
              Sym2.map
                (prior.deletedClusterEquiv.symm.trans
                  (definition510BaseDeletedClusterEquiv base))
                (current.data.incidence.deletedClusterEndpoints
                  current.wellFormed.atomsHaveTwoBottomPorts sourceAtom) :=
              ih priorNodup sourceAtom
            _ = Sym2.map
                (prior.deletedClusterEquiv.symm.trans
                  (definition510BaseDeletedClusterEquiv base))
                (Sym2.map created.creation.deletedClusterEquiv.symm
                  (final.data.incidence.deletedClusterEndpoints
                    final.wellFormed.atomsHaveTwoBottomPorts
                    (created.creation.optionToOAtom (some sourceAtom)))) := by
              rw [created.creation.map_deletedClusterEndpoints_retainedOAtom]
            _ = Sym2.map
                ((prior.snoc created).deletedClusterEquiv.symm.trans
                  (definition510BaseDeletedClusterEquiv base))
                (final.data.incidence.deletedClusterEndpoints
                  final.wellFormed.atomsHaveTwoBottomPorts
                  (created.creation.optionToOAtom (some sourceAtom))) := by
              rw [Sym2.map_map]
              apply Sym2.map_congr
              intro cluster _
              rfl

end Definition510TaggedCreationChain

namespace Definition510OverlapSchedule

/-- The chronological list subtype and its exact underlying finite-set
subtype carry the same literal overlap identities. -/
def orderedOverlapsEquivSet {N ell : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    (schedule : Definition510OverlapSchedule base G) :
    {overlap : Definition510PossibleOverlap base //
      overlap ∈ schedule.orderedOverlaps} ≃
      {overlap : Definition510PossibleOverlap base // overlap ∈ G} where
  toFun overlap := ⟨overlap.1, by
    have hmem : overlap.1 ∈ schedule.orderedOverlaps.toFinset := by
      simpa using overlap.2
    rwa [schedule.toFinset_eq] at hmem⟩
  invFun overlap := ⟨overlap.1, by
    have hmem : overlap.1 ∈ schedule.orderedOverlaps.toFinset := by
      rw [schedule.toFinset_eq]
      exact overlap.2
    simpa using hmem⟩
  left_inv overlap := Subtype.ext rfl
  right_inv overlap := Subtype.ext rfl

end Definition510OverlapSchedule

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- Canonical exact equivalence from the concrete target O-atoms to the
literal overlap identities of `G`, routed through chronological creation
indices and the duplicate-free schedule. -/
def canonicalTargetOAtomEquivSet
    (trace : Definition510CreationTrace base G schedule target) :
    target.data.incidence.OAtom ≃
      {overlap : Definition510PossibleOverlap base // overlap ∈ G} :=
  trace.tagged.oAtomEquivFin |>.trans
    ((trace.tagged.creationIndexEquivOrderedOverlaps schedule.nodup).trans
      schedule.orderedOverlapsEquivSet)

/-- Canonical O-atom-history/schedule equivalence underlying the concrete
edge map. -/
def canonicalHistoryEquivSet
    (trace : Definition510CreationTrace base G schedule target) :
    trace.chain.OAtomHistory ≃
      {overlap : Definition510PossibleOverlap base // overlap ∈ G} :=
  trace.targetOAtomEquivHistory.symm.trans
    trace.canonicalTargetOAtomEquivSet

@[simp]
theorem canonicalTargetOAtomEquivSet_val
    (trace : Definition510CreationTrace base G schedule target)
    (atom : target.data.incidence.OAtom) :
    (trace.canonicalTargetOAtomEquivSet atom).1 =
      ((trace.tagged.creationIndexEquivOrderedOverlaps schedule.nodup
        (trace.tagged.oAtomEquivFin atom)).1) :=
  rfl

/-- The canonical target-O-atom/scheduled-overlap equivalence commutes with
the exact deleted-cluster endpoint map. -/
theorem canonicalTargetOAtomEquivSet_endpoints_map
    (trace : Definition510CreationTrace base G schedule target)
    (atom : target.data.incidence.OAtom) :
    (definition510PossibleOverlapGraphAt base G).endpoints
        (trace.canonicalTargetOAtomEquivSet atom) =
      Sym2.map trace.baseClusterEquivTargetDeletedCluster.symm
        (target.data.incidence.deletedClusterEndpoints
          target.wellFormed.atomsHaveTwoBottomPorts atom) := by
  change definition510PossibleOverlapEndpoints base
      (trace.canonicalTargetOAtomEquivSet atom).1 = _
  rw [trace.canonicalTargetOAtomEquivSet_val]
  exact trace.tagged.oAtomEquivFin_endpoints_map schedule.nodup atom

/-- History-carrier form of the same canonical endpoint commutation law. -/
theorem canonicalHistoryEquivSet_endpoints_map
    (trace : Definition510CreationTrace base G schedule target)
    (history : trace.chain.OAtomHistory) :
    (definition510PossibleOverlapGraphAt base G).endpoints
        (trace.canonicalHistoryEquivSet history) =
      Sym2.map trace.baseClusterEquivTargetDeletedCluster.symm
        (target.data.incidence.deletedClusterEndpoints
          target.wellFormed.atomsHaveTwoBottomPorts
          (trace.targetOAtomEquivHistory.symm history)) := by
  exact trace.canonicalTargetOAtomEquivSet_endpoints_map
    (trace.targetOAtomEquivHistory.symm history)

/-- Every tagged trace canonically supplies the carrier-exact graph
certificate; no extra edge matching hypothesis is needed. -/
def graphCertificate
    (trace : Definition510CreationTrace base G schedule target) :
    Definition510CreationGraphCertificate trace where
  historyEquivSet := trace.canonicalHistoryEquivSet
  endpoints_map := trace.canonicalHistoryEquivSet_endpoints_map

/-- Unconditional carrier-exact multigraph isomorphism induced by a tagged
creation trace. -/
def deletedClusterGraphIsoGraphAt
    (trace : Definition510CreationTrace base G schedule target) :
    FiniteUndirectedMultigraphIso
      (target.data.incidence.deletedClusterGraph
        target.wellFormed.atomsHaveTwoBottomPorts)
      (definition510PossibleOverlapGraphAt base G) :=
  trace.graphCertificate.deletedClusterGraphIsoGraphAt

/-- A tagged creation trace realizes a forest auxiliary graph exactly when
its literal selected-overlap graph is a forest. -/
theorem deletedClusterGraph_isForest_iff_graphAt
    (trace : Definition510CreationTrace base G schedule target) :
    (target.data.incidence.deletedClusterGraph
        target.wellFormed.atomsHaveTwoBottomPorts).IsForest ↔
      (definition510PossibleOverlapGraphAt base G).IsForest :=
  trace.deletedClusterGraphIsoGraphAt.isForest_iff

/-- Rooted-data form of the unconditional foresthood transfer. -/
theorem deletedClusterGraph_isForest_iff_rootedGraphAt
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    (target.data.incidence.deletedClusterGraph
        target.wellFormed.atomsHaveTwoBottomPorts).IsForest ↔
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G).IsForest := by
  rw [← definition510PossibleOverlapGraphAt_eq_graphAt
    base s_le_N G]
  exact trace.deletedClusterGraph_isForest_iff_graphAt

end Definition510CreationTrace


end

end Boltzmann.HardSphere
