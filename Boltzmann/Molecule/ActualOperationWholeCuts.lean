module

public import Boltzmann.Molecule.ActualOperationCutSequence
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular
public import Boltzmann.Molecule.ODeletionOverlappingSiteClassification
public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# the paper's cutting sequences, and Lemma 8.5 for deletions

Locked source: arXiv:2408.07818v3, Definition 8.1 (p. 68: "the notion of
deleting an O-atom is already defined as part of Definition 3.10"),
Definition 8.3 (pp. 68–69), Lemma 8.5 (p. 69), Definition 8.10 (p. 70),
Proposition 8.18 (p. 74).

1. **Any cutting sequence of Definition 8.10 is an actual cutting phase.**
   A step of the paper cuts an arbitrary set `A` of atoms of the CURRENT
   molecule.  `cutDown A` is the schedule that cuts every block of the
   current actual tree by `A` (last block first); it is a `CutStaged`
   phase without splittings whose final tree is `graftAll tree A`
   (`finalTree_cutDown`), whose blocks are the in-place free-piece/fixed-
   remainder replacement of every block (`blocks_graftAll`), i.e. the same
   blocks as the simultaneous data-side cut `cutAll` (`blocks_cutAll_eq_graftAll`).
   `paperCuts As` concatenates the steps of a whole sequence
   (`finalTree_paperCuts`).  Hence (8.8) for the paper's cutting sequences
   is `cutting_sequence_actual_eq` / `cutting_sequence_actual_after_deletion_le`
   at `paperCuts As` (`paper_cutting_sequence_eq`,
   `paper_cutting_sequence_after_deletion_le`).
2. **Lemma 8.5, deletion half, on the actual data.**  Regularity
   (Definition 8.2, `RawIncidence.IsRegular`) is preserved by every
   certified O-deletion (`ODeletion.target_isRegular`) and by every
   deletion prefix (`ODeletionPrefix.target_isRegular`).  The cutting half is
   the existing `generalCutOutputData_isRegular`; `leafData_isRegular`
   extends it to every leaf molecule of every actual cut tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualCutTreeFinalComponentOrder MoleculeData.GeneralCutComponents
open ActualODeletionPrefixClockBlock NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## 1. Cutting a block by a set of atoms not contained in it -/

/-- Cutting a leaf by `A` is cutting it by the part of `A` in that leaf. -/
theorem graftLeaf_inter_leafAtoms {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom),
      graftLeaf tree leaf (A ∩ leafAtoms tree leaf) = graftLeaf tree leaf A
  | .leaf _ _, _, A => by
      rw [leafAtoms_leaf, Finset.inter_univ]
  | .cut selection free fixed, ℓ, A => by
      rcases ℓ with ℓ | ℓ
      · rw [leafAtoms_inl]
        have hsel : childSelection data wf selection true
            (A ∩ (leafAtoms free ℓ).map (outputAtomEmbedding data wf selection true)) =
            childSelection data wf selection true A ∩ leafAtoms free ℓ := by
          ext a
          simp only [childSelection, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, Finset.mem_map']
        show CutTree.cut selection (graftLeaf free ℓ (childSelection data wf selection true
            (A ∩ (leafAtoms free ℓ).map (outputAtomEmbedding data wf selection true)))) fixed =
          CutTree.cut selection (graftLeaf free ℓ (childSelection data wf selection true A)) fixed
        rw [hsel, graftLeaf_inter_leafAtoms free ℓ]
      · rw [leafAtoms_inr]
        have hsel : childSelection data wf selection false
            (A ∩ (leafAtoms fixed ℓ).map (outputAtomEmbedding data wf selection false)) =
            childSelection data wf selection false A ∩ leafAtoms fixed ℓ := by
          ext a
          simp only [childSelection, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter, Finset.mem_map']
        show CutTree.cut selection free (graftLeaf fixed ℓ (childSelection data wf selection false
            (A ∩ (leafAtoms fixed ℓ).map (outputAtomEmbedding data wf selection false)))) =
          CutTree.cut selection free (graftLeaf fixed ℓ (childSelection data wf selection false A))
        rw [hsel, graftLeaf_inter_leafAtoms fixed ℓ]

theorem blocks_getElem_blockLeaf {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (k : ℕ) (hk : k < (blocks tree).length) :
    (blocks tree)[k] = leafAtoms tree (blockLeaf tree k hk) :=
  Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (blocks_getElem?_blockLeaf tree k hk))

/-- Cutting a block by `A` is cutting it by `A ∩ block`. -/
theorem graftAt_inter_block {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (k : ℕ) (hk : k < (blocks tree).length)
    (A : Finset data.incidence.Atom) :
    graftAt tree k (A ∩ (blocks tree)[k]) = graftAt tree k A := by
  rw [graftAt_eq_graftLeaf tree k hk (A ∩ (blocks tree)[k]), graftAt_eq_graftLeaf tree k hk A,
    blocks_getElem_blockLeaf tree k hk, graftLeaf_inter_leafAtoms]

/-! ## 2. The schedule of one paper cut, and of a whole cutting sequence -/

/-- Cut the first `m` blocks of the current tree by `A`, last block first. -/
def cutDown {data : MoleculeData} {wf : data.WellFormed} (A : Finset data.incidence.Atom) :
    (m : ℕ) → (tree : CutTree data wf) → m ≤ (blocks tree).length → CutStaged d tree
  | 0, _, _ => .leaf
  | m + 1, tree, hm =>
      .cut m hm (A ∩ (blocks tree)[m]) Finset.inter_subset_right
        (cutDown A m (graftLeaf tree (blockLeaf tree m hm) (A ∩ (blocks tree)[m])) (by
          rw [← graftAt_eq_graftLeaf tree m hm, graftAt_inter_block tree m hm,
            blocks_graftAt tree m A hm]
          simp only [List.length_append, List.length_take]
          omega))

theorem noSplit_cutDown {data : MoleculeData} {wf : data.WellFormed}
    (A : Finset data.incidence.Atom) :
    ∀ (m : ℕ) (tree : CutTree data wf) (hm : m ≤ (blocks tree).length),
      (cutDown (d := d) A m tree hm).NoSplit
  | 0, _, _ => trivial
  | m + 1, _, _ => noSplit_cutDown A m _ _

/-- The final tree of `cutDown` is the schedule's block-by-block cut. -/
theorem finalTree_cutDown {data : MoleculeData} {wf : data.WellFormed}
    (A : Finset data.incidence.Atom) :
    ∀ (m : ℕ) (tree : CutTree data wf) (hm : m ≤ (blocks tree).length),
      CutStaged.finalTree (CutStaged.cuttingBranch (cutDown (d := d) A m tree hm)
        (noSplit_cutDown A m tree hm)) =
        (List.range m).foldr (fun k t => graftAt t k A) tree
  | 0, _, _ => rfl
  | m + 1, tree, hm => by
      show CutStaged.finalTree (CutStaged.cuttingBranch
          (cutDown (d := d) A m (graftLeaf tree (blockLeaf tree m hm) (A ∩ (blocks tree)[m])) _)
          _) = _
      rw [finalTree_cutDown A m, List.range_succ, List.foldr_append]
      show (List.range m).foldr (fun k t => graftAt t k A)
          (graftLeaf tree (blockLeaf tree m hm) (A ∩ (blocks tree)[m])) =
        (List.range m).foldr (fun k t => graftAt t k A) (graftAt tree m A)
      rw [← graftAt_eq_graftLeaf tree m hm, graftAt_inter_block tree m hm]

/-- **One paper cut** (Definition 8.3 on the whole current molecule) as an
actual cutting phase: its final tree is `graftAll tree A`. -/
theorem finalTree_cutDown_all {data : MoleculeData} {wf : data.WellFormed}
    (A : Finset data.incidence.Atom) (tree : CutTree data wf) :
    CutStaged.finalTree (CutStaged.cuttingBranch (cutDown (d := d) A (blocks tree).length tree le_rfl)
      (noSplit_cutDown A _ tree le_rfl)) = graftAll tree A :=
  finalTree_cutDown A _ tree le_rfl

namespace CutStaged

variable {data : MoleculeData} {wf : data.WellFormed}

/-- Continue a cutting phase without splittings by a further phase on its
final tree. -/
def thenCut : {tree : CutTree data wf} → (cs : CutStaged d tree) → (h : cs.NoSplit) →
    CutStaged d (finalTree (cuttingBranch cs h)) → CutStaged d tree
  | _, .leaf, _, rest => rest
  | _, .cut k hk A hA next, h, rest => .cut k hk A hA (thenCut next h rest)
  | _, .split _ _ _ _ _, h, _ => False.elim h

theorem noSplit_thenCut :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree) (h : cs.NoSplit)
      (rest : CutStaged d (finalTree (cuttingBranch cs h))), rest.NoSplit →
      (thenCut cs h rest).NoSplit
  | _, .leaf, _, _, hrest => hrest
  | _, .cut _ _ _ _ next, h, rest, hrest => noSplit_thenCut next h rest hrest
  | _, .split _ _ _ _ _, h, _, _ => False.elim h

theorem finalTree_thenCut :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree) (h : cs.NoSplit)
      (rest : CutStaged d (finalTree (cuttingBranch cs h))) (hrest : rest.NoSplit),
      finalTree (cuttingBranch (thenCut cs h rest) (noSplit_thenCut cs h rest hrest)) =
        finalTree (cuttingBranch rest hrest)
  | _, .leaf, _, _, _ => rfl
  | _, .cut _ _ _ _ next, h, rest, hrest => finalTree_thenCut next h rest hrest
  | _, .split _ _ _ _ _, h, _, _ => False.elim h

end CutStaged

/-- **A whole cutting sequence of the paper** (Definition 8.10 without
splittings): the successive cuts of the atom sets `As` of the current
molecule, as one actual cutting phase without splittings. -/
def paperCuts {data : MoleculeData} {wf : data.WellFormed} :
    (As : List (Finset data.incidence.Atom)) → (tree : CutTree data wf) → CutStaged d tree
  | [], _ => .leaf
  | A :: rest, tree =>
      CutStaged.thenCut (cutDown A (blocks tree).length tree le_rfl)
        (noSplit_cutDown A _ tree le_rfl)
        (paperCuts rest (CutStaged.finalTree (CutStaged.cuttingBranch
          (cutDown A (blocks tree).length tree le_rfl) (noSplit_cutDown A _ tree le_rfl))))

theorem noSplit_paperCuts {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (As : List (Finset data.incidence.Atom)) (tree : CutTree data wf),
      (paperCuts (d := d) As tree).NoSplit
  | [], _ => trivial
  | _ :: rest, _ =>
      CutStaged.noSplit_thenCut _ _ _ (noSplit_paperCuts rest _)

/-- The final tree of a paper cutting sequence is the iterated block-by-block
cut of the current tree. -/
theorem finalTree_paperCuts {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (As : List (Finset data.incidence.Atom)) (tree : CutTree data wf),
      CutStaged.finalTree (CutStaged.cuttingBranch (paperCuts (d := d) As tree)
        (noSplit_paperCuts As tree)) = As.foldl graftAll tree
  | [], _ => rfl
  | A :: rest, tree => by
      show CutStaged.finalTree (CutStaged.cuttingBranch
        (CutStaged.thenCut (cutDown A (blocks tree).length tree le_rfl) _ (paperCuts rest _)) _) = _
      rw [CutStaged.finalTree_thenCut _ _ _ (noSplit_paperCuts rest _), finalTree_paperCuts rest,
        finalTree_cutDown_all]
      rfl

/-! ## 3. (8.8) for the paper's cutting sequences -/

/-- **(8.8), no deletion, as an equality**, for the paper's cutting sequence
`As` (each step cutting a set of atoms of the whole current molecule): the
tree built is `As.foldl graftAll (.leaf data wf)`. -/
theorem paper_cutting_sequence_eq {data : MoleculeData} (wf : data.WellFormed)
    (As : List (Finset data.incidence.Atom))
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    let literalQ := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator (fun input => ENNReal.ofReal (literalQ input))) =
      ∫⁻ joint, event.indicator (fun input => ENNReal.ofReal (literalQ input)) joint.1
        ∂terminalDistributionMeasure (As.foldl graftAll (CutTree.leaf data wf))
          schedule presentations hd hepsilon vectorProfiles radialProfiles
          vectorNonnegative radialNonnegative vectorCompact radialCompact
          vectorMass radialMass := by
  intro literalQ
  have key := cutting_sequence_actual_eq wf (paperCuts As (CutTree.leaf data wf))
    (noSplit_paperCuts As _) schedule presentations hd hepsilon vectorProfiles radialProfiles
    vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass
    hfull lowest labels tau fA initialLinks event hevent
  rw [finalTree_paperCuts] at key
  exact key

/-- **(8.8) after deletions** for the paper's cutting sequence `As` on the
deleted molecule (Proposition 8.13 inequality with the target's literal input). -/
theorem paper_cutting_sequence_after_deletion_le {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (As : List (Finset target.incidence.Atom)) :
    let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
      by simpa only [← trace.bounds_eq] using lowest
    let targetLabels := trace.transportNormalizedLineLabeling labels
    let targetLinks :=
      trace.definition73TransportAdmissibleInitialLinkFactor labels epsilon initialLinks
    let targetQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (trace.target_isFull hfull)
        targetLowest targetLabels tau fA targetLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)) ≤
      ∫⁻ joint, targetQ joint.1
        ∂terminalDistributionMeasure
          (As.foldl graftAll (CutTree.leaf target trace.target_wellFormed))
          targetSchedule targetPresentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass := by
  intro targetLowest targetLabels targetLinks targetQ
  have key := cutting_sequence_actual_after_deletion_le trace hfull lowest labels tau fA
    initialLinks sourceSchedule targetSchedule sourcePresentations targetPresentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass
    (paperCuts As (CutTree.leaf target trace.target_wellFormed)) (noSplit_paperCuts As _)
  rw [finalTree_paperCuts] at key
  exact key

/-! ## 4. Lemma 8.5: regularity is preserved by deletion (actual data) -/

section Regular

variable {source target : MoleculeData}

/-- A nonempty end incident to a retained atom is not a removed edge. -/
theorem not_mem_removedEdges_of_end_at (deletion : ODeletion source target)
    {a : source.incidence.Atom} (ha : a ≠ deletion.site.atom) {f : source.incidence.Edge}
    {status : EndStatus} (hf : source.incidence.edgeForm f = .nonemptyEnd status)
    {q : source.incidence.Port} (hqa : source.incidence.portAtom q = a)
    (hqf : source.incidence.portEdge q = f) : f ∉ deletion.site.removedEdges := by
  intro hmem
  obtain ⟨side, hside⟩ :=
    (deletion.site.mem_removedEdges_iff_exists_edgeAtAtomOnSide f).mp hmem
  obtain ⟨r, hra, -, hrf⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp hside
  have hqr : q = r :=
    source.incidence.nonemptyEnd_unique_port deletion.sourceWellFormed.linePathWellFormed hf hqf hrf
  exact ha (hqa.symm.trans (hqr ▸ hra))

/-- Incidence at a retained atom transports to the target. -/
theorem edgeAtAtomOnSide_target (deletion : ODeletion source target)
    {a : source.incidence.Atom} (ha : a ≠ deletion.site.atom) {side : Side}
    {f : source.incidence.Edge} (h : source.incidence.EdgeAtAtomOnSide a side f) :
    target.incidence.EdgeAtAtomOnSide (deletion.atomEquiv ⟨a, ha⟩) side (deletion.edgeMap f) := by
  obtain ⟨q, hqa, hqs, hqf⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp h
  have hq : source.incidence.portAtom q ≠ deletion.site.atom := hqa ▸ ha
  refine (target.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨deletion.portEquiv ⟨q, hq⟩, ?_, ?_, ?_⟩
  · rw [deletion.portAtom_map]
    exact congrArg deletion.atomEquiv (Subtype.ext hqa)
  · rw [deletion.portSide_map]
    exact hqs
  · rw [deletion.portEdge_map]
    exact congrArg deletion.edgeMap hqf

theorem serialAt_target (deletion : ODeletion source target)
    {a : source.incidence.Atom} (ha : a ≠ deletion.site.atom) {x y : source.incidence.Edge}
    (h : source.incidence.SerialAt a x y) :
    target.incidence.SerialAt (deletion.atomEquiv ⟨a, ha⟩) (deletion.edgeMap x)
      (deletion.edgeMap y) :=
  ⟨edgeAtAtomOnSide_target deletion ha h.1, edgeAtAtomOnSide_target deletion ha h.2.1, by
    rw [deletion.lineOfEdge_map, deletion.lineOfEdge_map, h.2.2]⟩

/-- **Lemma 8.5, deletion half.**  Regularity (Definition 8.2) is preserved
by every certified O-deletion: a fixed end of the target is a retained fixed
end of the source at a retained O atom, whose serial free partner is a
retained nonempty end (an end incident to a retained atom is never one of
the four removed edges), and incidence, sides and lines transport. -/
theorem ODeletion.target_isRegular (deletion : ODeletion source target)
    (hreg : source.incidence.IsRegular) : target.incidence.IsRegular := by
  intro a' hO' e' hfixed'
  obtain ⟨hmem, hform⟩ := hfixed'
  obtain ⟨p', hp'a, hp'e⟩ := (target.incidence.mem_edgesAtAtom a' e').mp hmem
  obtain ⟨p, rfl⟩ := deletion.portEquiv.surjective p'
  set e := source.incidence.portEdge p.1 with he
  have hedge : e' = deletion.edgeMap e := by
    rw [← hp'e, deletion.portEdge_map]
  by_cases hremoved : e ∈ deletion.site.removedEdges
  · exfalso
    rw [ODeletionSite.mem_removedEdges_iff] at hremoved
    rw [hedge] at hform
    rcases hremoved with h | h | h | h
    · rw [h, deletion.edgeMap_first_lower] at hform
      rcases deletion.firstReplacement_form_cases with h' | h' | h' <;>
        rw [h'] at hform <;> cases hform
    · rw [h, deletion.edgeMap_first_upper] at hform
      rcases deletion.firstReplacement_form_cases with h' | h' | h' <;>
        rw [h'] at hform <;> cases hform
    · rw [h, deletion.edgeMap_second_lower] at hform
      rcases deletion.secondReplacement_form_cases with h' | h' | h' <;>
        rw [h'] at hform <;> cases hform
    · rw [h, deletion.edgeMap_second_upper] at hform
      rcases deletion.secondReplacement_form_cases with h' | h' | h' <;>
        rw [h'] at hform <;> cases hform
  · have hsrcform : source.incidence.edgeForm e = .nonemptyEnd .fixed := by
      rw [← deletion.survivingEdgeForm_map ⟨e, hremoved⟩, ← hedge]
      exact hform
    set a := source.incidence.portAtom p.1 with ha
    have ha' : a' = deletion.atomEquiv ⟨a, p.2⟩ := by
      rw [← hp'a, deletion.portAtom_map]
    have hO : source.incidence.atomKind a = .O := by
      rw [← deletion.atomKind_map ⟨a, p.2⟩, ← ha']
      exact hO'
    have hfixedSrc : source.incidence.IsFixedEndAt a e :=
      ⟨(source.incidence.mem_edgesAtAtom a e).mpr ⟨p.1, rfl, rfl⟩, hsrcform⟩
    obtain ⟨f, -, hfree, hserial⟩ := hreg a hO e hfixedSrc
    have hfq : ∃ q : source.incidence.Port,
        source.incidence.portAtom q = a ∧ source.incidence.portEdge q = f := by
      rcases hserial with h | h
      · obtain ⟨q, hqa, -, hqf⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp h.2.1
        exact ⟨q, hqa, hqf⟩
      · obtain ⟨q, hqa, -, hqf⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp h.1
        exact ⟨q, hqa, hqf⟩
    obtain ⟨q, hqa, hqf⟩ := hfq
    have hfret : f ∉ deletion.site.removedEdges :=
      not_mem_removedEdges_of_end_at deletion p.2 hfree hqa hqf
    refine ⟨deletion.edgeMap f, hform, ?_, ?_⟩
    · rw [deletion.survivingEdgeForm_map ⟨f, hfret⟩]
      exact hfree
    · rw [ha', hedge]
      rcases hserial with h | h
      · exact Or.inl (serialAt_target deletion p.2 h)
      · exact Or.inr (serialAt_target deletion p.2 h)

/-- Lemma 8.5 along a whole deletion prefix. -/
theorem ODeletionPrefix.target_isRegular :
    ∀ {source target : MoleculeData} (_ : ODeletionPrefix source target),
      source.incidence.IsRegular → target.incidence.IsRegular
  | _, _, .done _ _, hreg => hreg
  | _, _, .step first rest, hreg =>
      ODeletionPrefix.target_isRegular rest (ODeletion.target_isRegular first hreg)

/-- Lemma 8.5, cutting half, on every leaf molecule of every actual cut
tree (from the existing `generalCutOutputData_isRegular`). -/
theorem leafData_isRegular {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf), data.incidence.IsRegular →
      ∀ leaf : LeafIndex tree, (leafData tree leaf).incidence.IsRegular
  | .leaf _ _, hreg, _ => hreg
  | .cut selection free fixed, hreg, ℓ => by
      rcases ℓ with ℓ | ℓ
      · exact leafData_isRegular free
          (GeneralCutOutputRegular.generalCutOutputData_isRegular data wf selection hreg true) ℓ
      · exact leafData_isRegular fixed
          (GeneralCutOutputRegular.generalCutOutputData_isRegular data wf selection hreg false) ℓ

end Regular

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
