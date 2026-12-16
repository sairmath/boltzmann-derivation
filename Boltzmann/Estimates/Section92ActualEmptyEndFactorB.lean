module

public import Boltzmann.Estimates.Section92ActualLinkDeficitAbsorptionB
public import Boltzmann.Estimates.Section92ActualEmptyEndCutEquivarianceB

/-!
# The restored Gaussian test factorizes in the atom-free empty ends (B chain)

Locked arXiv:2408.07818v3: Definition 8.3 (cutting; empty ends are free,
printed p. 68), Proposition 8.13 (the deletion restoration, p. 72),
Proposition 9.2(3) (the initial-link gain of an empty end with its partner
held fixed, p. 77), the payment (9.67)–(9.71) and (9.75) (pp. 88–89).

The restored Gaussian test `G = coveredSpeedGaussianGraphRestoredTestB` of the
second (9.75) payment is read at a state `s` of the leaf target through the
actual deletion restoration (`restoredObservable_eq_indicator`):
`G s = 1_{prefixContactSupport} s · 1_{allEdgeCellCore} x · sectorSpeedGaussianTestB (0, x)`
with `x = prefixContactExpansion s`. Let `E` be a finset of atom-free source
empty ends of the leaf target (`AtomFreeSourceEmptyB`: bottom ends which are
empty ends of the target and whose source bottom end is an empty end, i.e. an
atom-free line of the source). Their coordinates `s.1 e` enter `G` only through
one factor per edge, EXCEPT through the leaf cell, which is kept as an
explicit indicator.

## What is proved

* Deletion prefix: `prefix_edgeMap_emptyEnd` (a source empty end stays an empty
  end and no other source edge is identified with it) and
  `prefixContactExpansion_agree` (target states agreeing off images of source
  empty ends have the same restored clocks and the same restoration support).
* `parameterReaderB_substEmptyB`: the extended parameter reader does not read
  empty ends (`freeReader_substEmptyB` and head readers on port edges).
* `coveredWeightedPlusPayload_ne_zero_iffF`: the payload mask is the clock
  domain, the regular contact and two nonvanishing bottom factors (the gain and
  the link factor are positive, in both families, `linkValue_posF`).
* `sector_condition_iffF`, `sector_factorF`: the sector test at the restored
  state is the rest factor times the per-edge factors; the terminal product is
  read by the published `word_terminal_signed_gaussian_product_coSpineB`.
* **Main**: `coveredSpeedGaussian_eq_factorB`:
  `G s = 1_{allEdgeCellCore} (prefixContactExpansion s) · emptyEndRestB s ·
    ∏_{e ∈ E} emptyEndFactorB e (s.1 e)`,
  with `emptyEndRestB` measurable (`measurable_emptyEndRestB`) and invariant
  under `substSetB _ (· ∈ E)` (`emptyEndRestB_substSetB`), and
  `emptyEndFactorB e` measurable, finite, and at most one for `0 ≤ β`;
  the corollary `coveredSpeedGaussian_le_factorB` (`G ≤ G' · ∏ g`) and the
  existential form `coveredSpeedGaussian_factor_atomFreeB`.
* The factor at `e ∈ E` with source bottom end `b`:
  `1[‖v‖ ≤ |log ε|^Cv, PLUS lattice cell of α b, f^A ≠ 0, Covered factor ≠ 0] ·
    e^{−(β/40)‖v‖²} · e^{−(β/10)‖v‖²}`.

## Nonclaims

The leaf-cell indicator is NOT factorized: the cells of a word are arbitrary
measurable sets (`LegalWord`, `SplitWellFormed`), so it genuinely couples the
empty-end coordinates with the others; it is kept as an explicit indicator
`≤ 1`. No integral, Tonelli swap or link-factor payment is performed here; the
initial-link factor is not part of `G` (it lives in the weighted payload).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEmptyEndFactorB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualProfileCutTree
open MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB)
open ActualODeletionPrefixClockBlock ActualODeletionContactReconstruction
open ActualODeletionZeroExpansion
open Section92ActualWordReadbackB Section92ActualSelectedAtomsB
open Section92ActualEmptyEndCutEquivarianceB
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open Section92ActualCoveredWordGaussianAmplitude Section92ActualCoveredOriginalPlusSpatialBox
open Section92ActualCoveredOriginalPlusSource Section92ActualCoveredWordSpeedGaussianB
open Section92ActualCanonicalPrefixJointB2 Section92ActualLinkWeightedPaymentB
open Section92ActualWordGaussianAllocationB Section92ActualLinkMajorantB
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

/-! ## Empty ends through a deletion prefix -/

section Deletion

/-- The four edges removed by an O-deletion are port edges, hence never empty
ends. -/
theorem notMem_removedEdges_of_emptyEnd {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (site : ODeletionSite M) {e : M.Edge} (empty : M.edgeForm e = .emptyEnd) :
    e ∉ site.removedEdges := by
  have portEdge_ne : ∀ port : M.Port, M.portEdge port ≠ e := fun port same =>
    M.portEdge_ne_emptyEnd hpath port (same ▸ empty)
  intro member
  rw [ODeletionSite.mem_removedEdges_iff] at member
  rcases member with h | h | h | h
  · obtain ⟨port, -, hport⟩ := site.first.serial.1
    exact portEdge_ne port (hport.trans h.symm)
  · obtain ⟨port, -, hport⟩ := site.first.serial.2.1
    exact portEdge_ne port (hport.trans h.symm)
  · obtain ⟨port, -, hport⟩ := site.second.serial.1
    exact portEdge_ne port (hport.trans h.symm)
  · obtain ⟨port, -, hport⟩ := site.second.serial.2.1
    exact portEdge_ne port (hport.trans h.symm)

theorem notMem_strandEdges_of_emptyEnd {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} (strand : OStrandAt M atom) {e : M.Edge}
    (empty : M.edgeForm e = .emptyEnd) : e ∉ strand.edges := by
  have portEdge_ne : ∀ port : M.Port, M.portEdge port ≠ e := fun port same =>
    M.portEdge_ne_emptyEnd hpath port (same ▸ empty)
  intro member
  simp only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with h | h
  · obtain ⟨port, -, hport⟩ := strand.serial.1
    exact portEdge_ne port (hport.trans h.symm)
  · obtain ⟨port, -, hport⟩ := strand.serial.2.1
    exact portEdge_ne port (hport.trans h.symm)

/-- One O-deletion keeps an empty end an empty end. -/
theorem deletion_edgeMap_emptyEnd {source target : MoleculeData}
    (deletion : ODeletion source target) {e : source.incidence.Edge}
    (empty : source.incidence.edgeForm e = .emptyEnd) :
    target.incidence.edgeForm (deletion.edgeMap e) = .emptyEnd :=
  (deletion.survivingEdgeForm_map ⟨e, notMem_removedEdges_of_emptyEnd
    deletion.sourceWellFormed.linePathWellFormed deletion.site empty⟩).trans empty

/-- One O-deletion identifies no other edge with an empty end. -/
theorem deletion_eq_of_edgeMap_eq_emptyEnd {source target : MoleculeData}
    (deletion : ODeletion source target) {e : source.incidence.Edge}
    (empty : source.incidence.edgeForm e = .emptyEnd) {f : source.incidence.Edge}
    (same : deletion.edgeMap f = deletion.edgeMap e) : f = e := by
  have hpath := deletion.sourceWellFormed.linePathWellFormed
  rcases (deletion.edgeMap_eq_iff f e).mp same with equal | ⟨-, inFirst⟩ | ⟨-, inSecond⟩
  · exact equal
  · exact absurd inFirst (notMem_strandEdges_of_emptyEnd hpath deletion.site.first empty)
  · exact absurd inSecond (notMem_strandEdges_of_emptyEnd hpath deletion.site.second empty)

/-- **A deletion prefix keeps a source empty end an empty end and
identifies no other source edge with it.** -/
theorem prefix_edgeMap_emptyEnd {S T : MoleculeData} (trace : ODeletionPrefix S T) :
    ∀ e : S.incidence.Edge, S.incidence.edgeForm e = .emptyEnd →
      T.incidence.edgeForm (trace.edgeMap e) = .emptyEnd ∧
        ∀ f, trace.edgeMap f = trace.edgeMap e → f = e := by
  induction trace with
  | done _ _ => exact fun e empty => ⟨empty, fun _ same => same⟩
  | step first rest ih =>
      intro e empty
      obtain ⟨image, injective⟩ := ih (first.edgeMap e) (deletion_edgeMap_emptyEnd first empty)
      exact ⟨image, fun f same => deletion_eq_of_edgeMap_eq_emptyEnd first empty (injective _ same)⟩

/-- The literal contact reconstruction of one deletion. -/
theorem contactExpansion_eq {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    contactExpansion deletion presentations epsilon state =
      ((zeroExpansion deletion state).1,
        Function.update (zeroExpansion deletion state).2 deletion.site.atom
          (incomingContactTime d (epsilon, (presentations deletion.site.atom).incomingPhasePair
            (zeroExpansion deletion state).1))) := rfl

theorem mem_deletionContactSupport_iff {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    state ∈ deletionContactSupport deletion presentations epsilon ↔
      (epsilon, (presentations deletion.site.atom).incomingPhasePair
        (zeroExpansion deletion state).1) ∈ incomingContactSupport d := Iff.rfl

/-- **States agreeing off target empty ends that are images of source empty
ends have the same restored clocks and the same restoration support.** -/
theorem prefixContactExpansion_agree {d : ℕ} {S T : MoleculeData}
    (trace : ODeletionPrefix S T) (epsilon : ℝ) :
    ∀ (P : T.incidence.Edge → Prop),
      (∀ e, P e → ∃ e₀, S.incidence.edgeForm e₀ = .emptyEnd ∧ trace.edgeMap e₀ = e) →
      ∀ (presentations : S.incidence.Definition73AtomBranchPresentationFamily)
        (s s' : Definition73AllEdgeRealAssociatedVariables d T.incidence),
        s.2 = s'.2 → (∀ e, ¬ P e → s.1 e = s'.1 e) →
        (prefixContactExpansion trace presentations epsilon s).2 =
            (prefixContactExpansion trace presentations epsilon s').2 ∧
          (s ∈ prefixContactSupport trace presentations epsilon ↔
            s' ∈ prefixContactSupport trace presentations epsilon) := by
  induction trace with
  | done _ _ =>
      intro P _ presentations s s' clocks _
      exact ⟨clocks, by simp only [prefixContactSupport, Set.mem_univ]⟩
  | @step S M T first rest ih =>
      intro P hP presentations s s' clocks phases
      have hP' : ∀ e, P e → ∃ e₁, M.incidence.edgeForm e₁ = .emptyEnd ∧ rest.edgeMap e₁ = e := by
        intro e member
        obtain ⟨e₀, empty, image⟩ := hP e member
        exact ⟨first.edgeMap e₀, deletion_edgeMap_emptyEnd first empty, image⟩
      let middle := first.targetWellFormed.definition73AtomBranchPresentationFamily
      obtain ⟨restClocks, restSupport⟩ := ih P hP' middle s s' clocks phases
      have ports : ∀ port : S.incidence.Port,
          (prefixContactExpansion rest middle epsilon s).1
              (first.edgeMap (S.incidence.portEdge port)) =
            (prefixContactExpansion rest middle epsilon s').1
              (first.edgeMap (S.incidence.portEdge port)) := by
        intro port
        rw [prefixContactExpansion_phase, prefixContactExpansion_phase]
        apply phases
        intro member
        obtain ⟨e₀, empty, image⟩ := hP _ member
        have same := (prefix_edgeMap_emptyEnd (.step first rest) e₀ empty).2
          (S.incidence.portEdge port) image.symm
        exact S.incidence.portEdge_ne_emptyEnd first.sourceWellFormed.linePathWellFormed port
          (same ▸ empty)
      have pair : (presentations first.site.atom).incomingPhasePair
            (zeroExpansion first (prefixContactExpansion rest middle epsilon s)).1 =
          (presentations first.site.atom).incomingPhasePair
            (zeroExpansion first (prefixContactExpansion rest middle epsilon s')).1 :=
        Prod.ext (ports _) (ports _)
      have zeroClocks : (zeroExpansion first (prefixContactExpansion rest middle epsilon s)).2 =
          (zeroExpansion first (prefixContactExpansion rest middle epsilon s')).2 := by
        funext atom
        simp only [zeroExpansion, restClocks]
      constructor
      · change (contactExpansion first presentations epsilon
            (prefixContactExpansion rest middle epsilon s)).2 =
          (contactExpansion first presentations epsilon
            (prefixContactExpansion rest middle epsilon s')).2
        rw [contactExpansion_eq, contactExpansion_eq]
        simp only [zeroClocks, pair]
      · change s ∈ prefixContactSupport rest middle epsilon ∩
            prefixContactExpansion rest middle epsilon ⁻¹'
              deletionContactSupport first presentations epsilon ↔
          s' ∈ prefixContactSupport rest middle epsilon ∩
            prefixContactExpansion rest middle epsilon ⁻¹'
              deletionContactSupport first presentations epsilon
        rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
          mem_deletionContactSupport_iff, mem_deletionContactSupport_iff, pair, restSupport]

end Deletion

/-! ## The parameter reader does not read empty ends -/

section Reader

theorem incomingPhasePair_substEmptyB {d : ℕ} {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (x : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d) :
    presentation.incomingPhasePair (substEmptyB M x ζ).1 = presentation.incomingPhasePair x.1 :=
  Prod.ext (substEmptyB_fst_of_ne M x ζ (M.portEdge_ne_emptyEnd hpath _))
    (substEmptyB_fst_of_ne M x ζ (M.portEdge_ne_emptyEnd hpath _))

theorem outgoingPhasePair_substEmptyB {d : ℕ} {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} (presentation : M.Definition73AtomBranchPresentation atom)
    (x : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d) :
    presentation.outgoingPhasePair (substEmptyB M x ζ).1 = presentation.outgoingPhasePair x.1 :=
  Prod.ext (substEmptyB_fst_of_ne M x ζ (M.portEdge_ne_emptyEnd hpath _))
    (substEmptyB_fst_of_ne M x ζ (M.portEdge_ne_emptyEnd hpath _))

theorem oHeadParameterReader_substEmptyB (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (swapped : Bool) (d : ℕ)
    (x : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (ζ : data.incidence.Edge → PhasePoint d) :
    ActualMixedParameterReader.oHeadParameterReader data wf site swapped d
        (substEmptyB data.incidence x ζ) =
      ActualMixedParameterReader.oHeadParameterReader data wf site swapped d x := by
  unfold ActualMixedParameterReader.oHeadParameterReader
  rw [incomingPhasePair_substEmptyB wf.linePathWellFormed]

theorem cHeadParameterReader_substEmptyB (source : MoleculeData) (wf : source.WellFormed)
    (site : source.incidence.Atom) (full : source.IsFull)
    (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry source site) (d : ℕ) (epsilon : ℝ)
    (x : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (ζ : source.incidence.Edge → PhasePoint d) :
    ActualMixedParameterReader.cHeadParameterReader source wf site full kind shape geometry d
        epsilon (substEmptyB source.incidence x ζ) =
      ActualMixedParameterReader.cHeadParameterReader source wf site full kind shape geometry d
        epsilon x := by
  cases geometry with
  | inl first =>
      simp only [ActualMixedParameterReader.cHeadParameterReader,
        outgoingPhasePair_substEmptyB wf.linePathWellFormed]
  | inr last =>
      simp only [ActualMixedParameterReader.cHeadParameterReader,
        incomingPhasePair_substEmptyB wf.linePathWellFormed]

/-- **The extended parameter reader does not read the empty ends.** -/
theorem parameterReaderB_substEmptyB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    ∀ (choices : ChoicesB spine) (orientations : OrientationsB spine)
      (full : data.IsFull) (epsilon : ℝ)
      (x : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (ζ : data.incidence.Edge → PhasePoint d),
      parameterReaderB spine choices orientations full d epsilon (substEmptyB data.incidence x ζ) =
        parameterReaderB spine choices orientations full d epsilon x := by
  induction spine with
  | leaf _ _ => intro _ _ _ _ _ _; rfl
  | @kept data wf selection step free next ih =>
      intro choices orientations full epsilon x ζ
      simp only [parameterReaderB]
      rw [freeReader_substEmptyB data wf selection full x ζ]
      exact ih _ _ _ _ _ _
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro choices orientations full epsilon x ζ
      simp only [parameterReaderB]
      rw [freeReader_substEmptyB data wf selection full x ζ]
      exact ih _ _ _ _ _ _
  | normalSelect deletion shape free next ih =>
      intro choices orientations full epsilon x ζ
      simp only [parameterReaderB]
      rw [oHeadParameterReader_substEmptyB,
        freeReader_substEmptyB _ deletion.sourceWellFormed _ full x ζ, ih]
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations full epsilon x ζ
      simp only [parameterReaderB]
      rw [cHeadParameterReader_substEmptyB, freeReader_substEmptyB _ path _ full x ζ, ih]

end Reader


/-! ## Atom-free source empty ends of a leaf target -/

section AtomFree

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **An atom-free source empty end of the leaf target**: a bottom end of the
leaf target which is an empty end there and whose source bottom end (through
the actual deletion prefix) is an empty end of the source. -/
def AtomFreeSourceEmptyB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (e : (output.word.target leaf.1).incidence.Edge) : Prop :=
  ∃ he : (output.word.target leaf.1).incidence.IsBottomEnd e,
    (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
    source.molecule.data.incidence.edgeForm
      ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩).1 = .emptyEnd

/-- The source bottom end of a target bottom end is sent back to it. -/
theorem edgeMap_bottomEndEquiv_symm (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (e : (output.word.target leaf.1).incidence.Edge)
    (he : (output.word.target leaf.1).incidence.IsBottomEnd e) :
    (output.word.trace leaf.1).edgeMap
      ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩).1 = e :=
  (q1218_actual_prefix_bottomEndEdge (output.word.trace leaf.1) _).symm.trans
    (congrArg Subtype.val (Equiv.apply_symm_apply _ _))

/-- A source bottom end is the source bottom end of its image. -/
theorem bottomEndEquiv_symm_edgeMap (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (b : source.molecule.data.incidence.BottomEnd)
    (he : (output.word.target leaf.1).incidence.IsBottomEnd
      ((output.word.trace leaf.1).edgeMap b.1)) :
    (q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm
      ⟨(output.word.trace leaf.1).edgeMap b.1, he⟩ = b :=
  (Equiv.symm_apply_eq _).mpr
    (Subtype.ext (q1218_actual_prefix_bottomEndEdge (output.word.trace leaf.1) b).symm)

theorem isBottomEnd_edgeMap (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (b : source.molecule.data.incidence.BottomEnd) :
    (output.word.target leaf.1).incidence.IsBottomEnd ((output.word.trace leaf.1).edgeMap b.1) :=
  (q1218_actual_prefix_bottomEndEdge (output.word.trace leaf.1) b) ▸
    (q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1) b).property

theorem AtomFreeSourceEmptyB.source_image {output : PerLeafCore constants input}
    {leaf : Leaf output.word} {e : (output.word.target leaf.1).incidence.Edge}
    (atomFree : AtomFreeSourceEmptyB output leaf e) :
    ∃ e₀, source.molecule.data.incidence.edgeForm e₀ = .emptyEnd ∧
      (output.word.trace leaf.1).edgeMap e₀ = e := by
  obtain ⟨he, -, empty⟩ := atomFree
  exact ⟨_, empty, edgeMap_bottomEndEquiv_symm output leaf e he⟩

variable {output : PerLeafCore constants input} {leaf : Leaf output.word}
  {E : Finset (output.word.target leaf.1).incidence.Edge}

/-- No source port edge is sent into a set of atom-free source empty ends. -/
theorem edgeMap_portEdge_notMem (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (port : source.molecule.data.incidence.Port) :
    (output.word.trace leaf.1).edgeMap (source.molecule.data.incidence.portEdge port) ∉ E := by
  intro member
  obtain ⟨e₀, empty, image⟩ := (atomFree _ member).source_image
  have same := (prefix_edgeMap_emptyEnd (output.word.trace leaf.1) e₀ empty).2 _ image.symm
  exact source.molecule.data.incidence.portEdge_ne_emptyEnd
    source.molecule.wellFormed.linePathWellFormed port (same ▸ empty)

/-- An edge of `E` has exactly one source edge. -/
theorem eq_of_edgeMap_eq_of_mem (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    {f f' : source.molecule.data.incidence.Edge}
    (member : (output.word.trace leaf.1).edgeMap f ∈ E)
    (same : (output.word.trace leaf.1).edgeMap f' = (output.word.trace leaf.1).edgeMap f) :
    f' = f := by
  obtain ⟨e₀, empty, image⟩ := (atomFree _ member).source_image
  have injective := (prefix_edgeMap_emptyEnd (output.word.trace leaf.1) e₀ empty).2
  exact (injective f' (same.trans image.symm)).trans (injective f image.symm).symm

/-- Every edge of `E` is the image of a source empty end. -/
theorem atomFree_hP (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e) :
    ∀ e, e ∈ E → ∃ e₀, source.molecule.data.incidence.edgeForm e₀ = .emptyEnd ∧
      (output.word.trace leaf.1).edgeMap e₀ = e :=
  fun e member => (atomFree e member).source_image

/-- A source sum over a finset containing all source empty ends: its part
sent into `E` is the target sum over `E`. -/
theorem sum_filter_edgeMap_mem (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (A : Finset source.molecule.data.incidence.Edge)
    (hA : ∀ f, source.molecule.data.incidence.edgeForm f = .emptyEnd → f ∈ A)
    (h : (output.word.target leaf.1).incidence.Edge → ℝ) :
    ∑ f ∈ A.filter (fun f => (output.word.trace leaf.1).edgeMap f ∈ E),
        h ((output.word.trace leaf.1).edgeMap f) = ∑ e ∈ E, h e := by
  have image : (A.filter (fun f => (output.word.trace leaf.1).edgeMap f ∈ E)).image
      (output.word.trace leaf.1).edgeMap = E := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨f, ⟨-, hf⟩, rfl⟩
      exact hf
    · intro he
      obtain ⟨e₀, empty, img⟩ := (atomFree e he).source_image
      exact ⟨e₀, ⟨hA e₀ empty, img ▸ he⟩, img⟩
  have injective : Set.InjOn (output.word.trace leaf.1).edgeMap
      (A.filter (fun f => (output.word.trace leaf.1).edgeMap f ∈ E) : Set _) := by
    intro f hf f' _ same
    exact (eq_of_edgeMap_eq_of_mem atomFree (Finset.mem_filter.mp hf).2 same.symm).symm
  calc
    _ = ∑ e ∈ (A.filter (fun f => (output.word.trace leaf.1).edgeMap f ∈ E)).image
        (output.word.trace leaf.1).edgeMap, h e := (Finset.sum_image injective).symm
    _ = _ := by rw [image]

end AtomFree

/-! ## The leaf-level factors -/

section Leaf

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

-- copy of the private `bottom_earlier` in `Section92ActualCoveredOriginalPlusSource`
private theorem bottom_earlierF (input : QualifiedSourceInput source family d p.epsilon)
    (ell : ℕ) (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (edge : source.molecule.data.incidence.BottomEnd) :
    (source.molecule.data.layers.startLayerOfBottomEnd edge).1 - 1 < ell := by
  have positive : 1 ≤ (source.molecule.data.layers.startLayerOfBottomEnd edge).1 :=
    input.lowest.trans (AtomLayer.lower_le _)
  have bounded : (source.molecule.data.layers.startLayerOfBottomEnd edge).1 ≤ ell :=
    (AtomLayer.le_upper _).trans highest
  omega

-- copy of the private `cappedSector` in `Section92ActualCoveredWordSpeedGaussianB`
private def cappedSectorF
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | raw ∈ plusBottomCellSector input alpha ∧
    ∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

/-- The link factor of a qualified source is positive, in both families. -/
theorem linkValue_posF {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    (positive : 0 < epsilon)
    (z : Boltzmann.Configuration d source.molecule.data.incidence.lineCount) :
    0 < input.linkValue z := by
  cases family with
  | regular =>
      unfold QualifiedSourceInput.linkValue
      exact Finset.prod_pos fun link _ =>
        Section10.initialLinkRelaxedFactor_pos (input.initialLinks link) positive
  | error =>
      change 0 < input.initialLinks.value z
      exact (input.initialLinks.satisfies z).pos positive

/-- **The per-bottom-end condition** of the (9.75) Gaussian test at a source
bottom end `b` with phase `z`: the velocity cap, the PLUS lattice cell, the
nonvanishing `f^A` factor of the original support and the nonvanishing
Covered factor of the payload. -/
def bottomEndConditionB (input : QualifiedSourceInput source family d p.epsilon)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (b : source.molecule.data.incidence.BottomEnd) (z : PhasePoint d) : Prop :=
  ‖z.2‖ ≤ |Real.log p.epsilon| ^ Cv ∧
    freeTransport (definition73BottomEndStartTime input.lowest input.tau b) z ∈
      latticeCell d (alpha b) ∧
    input.fA (definition73BottomEndStartTime input.lowest input.tau b)
      (freeTransport (definition73BottomEndStartTime input.lowest input.tau b) z) ≠ 0 ∧
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
      ((source.molecule.data.layers.startLayerOfBottomEnd b).1 - 1)).1
      (freeTransport (definition73BottomEndStartTime input.lowest input.tau b) z) ≠ 0

theorem measurableSet_bottomEndConditionB (input : QualifiedSourceInput source family d p.epsilon)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (b : source.molecule.data.incidence.BottomEnd) :
    MeasurableSet {z : PhasePoint d | bottomEndConditionB p hd two f0 finite input alpha Cv b z} := by
  have transport := measurable_freeTransport (d := d)
    (definition73BottomEndStartTime input.lowest input.tau b : ℝ)
  have cap : MeasurableSet {z : PhasePoint d | ‖z.2‖ ≤ |Real.log p.epsilon| ^ Cv} :=
    measurableSet_le (by fun_prop) measurable_const
  have lattice : MeasurableSet {z : PhasePoint d |
      freeTransport (definition73BottomEndStartTime input.lowest input.tau b) z ∈
        latticeCell d (alpha b)} := by
    change MeasurableSet {z : PhasePoint d |
      ‖(freeTransport (definition73BottomEndStartTime input.lowest input.tau b) z).1 -
        latticePosition (alpha b)‖ ≤ Real.sqrt (d : ℝ)}
    exact measurableSet_le ((transport.fst.sub_const _).norm) measurable_const
  have density : MeasurableSet {z : PhasePoint d |
      input.fA (definition73BottomEndStartTime input.lowest input.tau b)
        (freeTransport (definition73BottomEndStartTime input.lowest input.tau b) z) ≠ 0} :=
    (measurableSet_eq_fun ((input.fA.measurable_phase _).comp transport) measurable_const).compl
  have covered : MeasurableSet {z : PhasePoint d |
      (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
        ((source.molecule.data.layers.startLayerOfBottomEnd b).1 - 1)).1
        (freeTransport (definition73BottomEndStartTime input.lowest input.tau b) z) ≠ 0} :=
    (measurableSet_eq_fun ((before.measurable _ (bottom_earlierF p input ell highest b)).comp
      transport) measurable_const).compl
  exact cap.inter (lattice.inter (density.inter covered))

/-- **The per-edge factor** at an edge `e` of the leaf target: at a bottom
end, the indicator of the condition of its source bottom end times the two
Gaussian factors of the reserved end energy and of the terminal bottom
energy; `1` elsewhere. -/
def emptyEndFactorB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (beta : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (e : (output.word.target leaf.1).incidence.Edge) (z : PhasePoint d) : ℝ≥0∞ :=
  if he : (output.word.target leaf.1).incidence.IsBottomEnd e then
    (if bottomEndConditionB p hd two f0 finite input alpha Cv
        ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩) z
      then 1 else 0) *
      (ENNReal.ofReal (Real.exp (-(beta / 40) * ‖z.2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) * ‖z.2‖ ^ 2)))
  else 1

theorem measurable_emptyEndFactorB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (e : (output.word.target leaf.1).incidence.Edge) :
    Measurable (emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e) := by
  by_cases he : (output.word.target leaf.1).incidence.IsBottomEnd e
  · have eq : emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e = fun z =>
        (if bottomEndConditionB p hd two f0 finite input alpha Cv
            ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩) z
          then 1 else 0) *
          (ENNReal.ofReal (Real.exp (-(beta / 40) * ‖z.2‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-(beta / 10) * ‖z.2‖ ^ 2))) :=
      funext fun z => dite_eq_left he
    rw [eq]
    exact (measurable_const.ite (measurableSet_bottomEndConditionB p hd two f0 finite input alpha
      Cv beta q ell before highest _) measurable_const).mul
        ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          (ENNReal.measurable_ofReal.comp (by fun_prop)))
  · have eq : emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e = fun _ => 1 :=
      funext fun _ => dite_eq_right he
    rw [eq]
    exact measurable_const

theorem emptyEndFactorB_ne_top (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (e : (output.word.target leaf.1).incidence.Edge) (z : PhasePoint d) :
    emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e z ≠ ⊤ := by
  unfold emptyEndFactorB
  split_ifs
  · exact ENNReal.mul_ne_top ENNReal.one_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  · exact ENNReal.mul_ne_top ENNReal.zero_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  · exact ENNReal.one_ne_top

/-- **The condition of the rest factor** on an original state: the readback
graph, the original clock domain, the bottom-end conditions and the velocity
caps at every source edge NOT sent into `E`. -/
def restConditionB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (E : Finset (output.word.target leaf.1).incidence.Edge)
    (x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) : Prop :=
  (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, x) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations ∧
    x.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau ∧
    (∀ b : source.molecule.data.incidence.BottomEnd,
      (output.word.trace leaf.1).edgeMap b.1 ∉ E →
        bottomEndConditionB p hd two f0 finite input alpha Cv b (x.1 b.1)) ∧
    ∀ f, (output.word.trace leaf.1).edgeMap f ∉ E → ‖(x.1 f).2‖ ≤ |Real.log p.epsilon| ^ Cv

/-- **The value of the rest factor**: the constant of the reserved Gaussian,
the two Gaussians restricted to the source edges NOT sent into `E`, and the
unpaid speed denominator. -/
def restValueB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq : ℝ) (E : Finset (output.word.target leaf.1).incidence.Edge)
    (x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) : ℝ≥0∞ :=
  ENNReal.ofReal (source.gain.factor d p.epsilon *
      (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
    ENNReal.ofReal (Real.exp (-(beta / 40) *
      ∑ f ∈ source.molecule.data.incidence.endEdges.filter
        (fun f => (output.word.trace leaf.1).edgeMap f ∉ E), ‖(x.1 f).2‖ ^ 2)) *
    ENNReal.ofReal (Real.exp (-(beta / 10) *
      ∑ f ∈ source.molecule.data.incidence.bottomEndEdges.filter
        (fun f => (output.word.trace leaf.1).edgeMap f ∉ E), ‖(x.1 f).2‖ ^ 2)) /
    ENNReal.ofReal (remainingSpeedB p output leaf select noTwo x)

/-- **The rest factor** `G'` of the restored Gaussian test: the restoration
support times the rest condition and value at the restored original state. -/
def emptyEndRestB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (E : Finset (output.word.target leaf.1).incidence.Edge)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    ℝ≥0∞ :=
  (prefixContactSupport (output.word.trace leaf.1) input.presentations p.epsilon).indicator
      (fun _ => 1) s *
    if restConditionB p hd two f0 finite output leaf select noTwo choices orientations theta
        alpha Cv E (prefixContactExpansion (output.word.trace leaf.1) input.presentations
          p.epsilon s) then
      restValueB p output leaf select noTwo beta Bq E
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s)
    else 0

end Leaf


/-! ## The decomposition of the Gaussian test -/

section Decomposition

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

theorem mem_regular_congr {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    {x x' : Definition73AllEdgeRealAssociatedVariables d M} (clocks : x.2 = x'.2)
    (ports : ∀ port, x.1 (M.portEdge port) = x'.1 (M.portEdge port)) :
    x ∈ presentation.definition73RegularContactStateSet epsilon ↔
      x' ∈ presentation.definition73RegularContactStateSet epsilon := by
  have incoming : presentation.incomingPhasePair x.1 = presentation.incomingPhasePair x'.1 :=
    Prod.ext (ports _) (ports _)
  have outgoing : presentation.outgoingPhasePair x.1 = presentation.outgoingPhasePair x'.1 :=
    Prod.ext (ports _) (ports _)
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, incoming, outgoing, clocks]

theorem mem_plusBottomCellSector_iff
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    x ∈ plusBottomCellSector input alpha ↔ ∀ b : source.molecule.data.incidence.BottomEnd,
      freeTransport (definition73BottomEndStartTime input.lowest input.tau b) (x.1 b.1) ∈
        latticeCell d (alpha b) := Iff.rfl

theorem mem_cappedSectorF_iff
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    x ∈ cappedSectorF p (input := input) alpha Cv ↔
      x ∈ plusBottomCellSector input alpha ∧
        ∀ edge, ‖(x.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv := Iff.rfl

/-- The nonzero mask of the weighted payload: the clock domain, the regular
contact and the two nonvanishing bottom factors (the gain and the link factor
are positive). -/
theorem coveredWeightedPlusPayload_ne_zero_iffF
    (input : QualifiedSourceInput source family d p.epsilon) (beta : ℝ)
    (x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    coveredWeightedPlusPayload p hd two f0 finite input beta x ≠ 0 ↔
      x.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau ∧
        (∀ atom, x ∈ (input.presentations atom).definition73RegularContactStateSet p.epsilon) ∧
        ∀ b : source.molecule.data.incidence.BottomEnd,
          input.fA (definition73BottomEndStartTime input.lowest input.tau b)
              (freeTransport (definition73BottomEndStartTime input.lowest input.tau b)
                (x.1 b.1)) ≠ 0 ∧
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
              ((source.molecule.data.layers.startLayerOfBottomEnd b).1 - 1)).1
              (freeTransport (definition73BottomEndStartTime input.lowest input.tau b)
                (x.1 b.1)) ≠ 0 := by
  have gain : 0 < source.gain.factor d p.epsilon := source.gain.factor_pos d p.epsilon_positive
  have link := linkValue_posF input p.epsilon_positive
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      source.molecule.wellFormed.lineEndWellFormed input.labels d
      (definition73BottomEndPhaseRestriction x.1))
  have weight : ENNReal.ofReal (Real.exp ((beta / 5) *
      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(x.1 edge).2‖ ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have original : input.originalPlusQ
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm x) ≠ 0 ↔
      x.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau ∧
        ∀ b : source.molecule.data.incidence.BottomEnd,
          input.fA (definition73BottomEndStartTime input.lowest input.tau b)
            (freeTransport (definition73BottomEndStartTime input.lowest input.tau b)
              (x.1 b.1)) ≠ 0 := by
    unfold QualifiedSourceInput.originalPlusQ QualifiedSourceInput.bottomWeight
    rw [(definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).apply_symm_apply]
    split_ifs with time
    · constructor
      · intro nonzero
        refine ⟨time, fun b => ?_⟩
        have product := right_ne_zero_of_mul (right_ne_zero_of_mul nonzero)
        exact abs_ne_zero.mp (Finset.prod_ne_zero_iff.mp product b (Finset.mem_univ b))
      · rintro ⟨-, factors⟩
        exact mul_ne_zero gain.ne' (mul_ne_zero link.ne'
          (Finset.prod_ne_zero_iff.mpr fun b _ => abs_ne_zero.mpr (factors b)))
    · constructor
      · intro nonzero
        exact absurd (mul_zero _) nonzero
      · rintro ⟨time', -⟩
        exact absurd time' time
  have covered : ENNReal.ofReal (coveredPlusQ p hd two f0 finite input x) ≠ 0 ↔
      x.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau ∧
        ∀ b : source.molecule.data.incidence.BottomEnd,
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite
            ((source.molecule.data.layers.startLayerOfBottomEnd b).1 - 1)).1
            (freeTransport (definition73BottomEndStartTime input.lowest input.tau b)
              (x.1 b.1)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    unfold coveredPlusQ coveredBottomProduct
    split_ifs with time
    · constructor
      · intro positive
        refine ⟨time, fun b => ?_⟩
        have product := right_ne_zero_of_mul (right_ne_zero_of_mul positive.ne')
        exact abs_ne_zero.mp (Finset.prod_ne_zero_iff.mp product b (Finset.mem_univ b))
      · rintro ⟨-, factors⟩
        exact mul_pos gain (mul_pos link (Finset.prod_pos fun b _ => abs_pos.mpr (factors b)))
    · constructor
      · intro positive
        rw [mul_zero] at positive
        exact absurd positive (lt_irrefl 0)
      · rintro ⟨time', -⟩
        exact absurd time' time
  have support : (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm x ∈
      input.support ↔ input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm x) ≠ 0 ∧
        ∀ atom, x ∈ (input.presentations atom).definition73RegularContactStateSet p.epsilon := by
    change (input.originalPlusQ _ ≠ 0 ∧ ∀ atom,
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full)
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm x) ∈
          (input.presentations atom).definition73RegularContactStateSet p.epsilon) ↔ _
    rw [(definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).apply_symm_apply]
  rw [show coveredWeightedPlusPayload p hd two f0 finite input beta x =
      coveredPlusPayload p hd two f0 finite input x *
        ENNReal.ofReal (Real.exp ((beta / 5) *
          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(x.1 edge).2‖ ^ 2)) from rfl,
    mul_ne_zero_iff, and_iff_left weight]
  rw [show coveredPlusPayload p hd two f0 finite input x =
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
        input.support).indicator
          (fun raw => ENNReal.ofReal (coveredPlusQ p hd two f0 finite input raw)) x from rfl]
  rw [Set.indicator_apply_ne_zero, Set.mem_inter_iff, Set.mem_preimage, Function.mem_support,
    support, original, covered]
  constructor
  · rintro ⟨⟨⟨time, densities⟩, regular⟩, -, factors⟩
    exact ⟨time, regular, fun b => ⟨densities b, factors b⟩⟩
  · rintro ⟨time, regular, both⟩
    exact ⟨⟨⟨time, fun b => (both b).1⟩, regular⟩, time, fun b => (both b).2⟩

variable {output : PerLeafCore constants input} {leaf : Leaf output.word}
  {E : Finset (output.word.target leaf.1).incidence.Edge}

/-- **The mask of the Gaussian test splits** into the rest condition and the
per-edge conditions at the edges of `E`. -/
theorem sector_condition_iffF (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    ((parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
          prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations ∧
      prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s ∈
        cappedSectorF p (input := input) alpha Cv ∧
      coveredWeightedPlusPayload p hd two f0 finite input beta
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) ≠ 0) ↔
      restConditionB p hd two f0 finite output leaf select noTwo choices orientations theta
          alpha Cv E
          (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) ∧
        ∀ e ∈ E, ∀ he : (output.word.target leaf.1).incidence.IsBottomEnd e,
          bottomEndConditionB p hd two f0 finite input alpha Cv
            ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩)
            (s.1 e) := by
  have phase : ∀ f, (prefixContactExpansion (output.word.trace leaf.1) input.presentations
      p.epsilon s).1 f = s.1 ((output.word.trace leaf.1).edgeMap f) := fun f =>
    prefixContactExpansion_phase _ _ _ _ _
  rw [coveredWeightedPlusPayload_ne_zero_iffF, mem_cappedSectorF_iff,
    mem_plusBottomCellSector_iff]
  constructor
  · rintro ⟨graph, ⟨lattice, caps⟩, time, -, factors⟩
    have full : ∀ b : source.molecule.data.incidence.BottomEnd,
        bottomEndConditionB p hd two f0 finite input alpha Cv b
          ((prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon s).1 b.1) :=
      fun b => ⟨caps b.1, lattice b, factors b⟩
    refine ⟨⟨graph, time, fun b _ => full b, fun f _ => caps f⟩, fun e _ he => ?_⟩
    have read := full ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩)
    rwa [phase, edgeMap_bottomEndEquiv_symm] at read
  · rintro ⟨⟨graph, time, rest, restCaps⟩, edges⟩
    have full : ∀ b : source.molecule.data.incidence.BottomEnd,
        bottomEndConditionB p hd two f0 finite input alpha Cv b
          ((prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon s).1 b.1) := by
      intro b
      by_cases member : (output.word.trace leaf.1).edgeMap b.1 ∈ E
      · have read := edges _ member (isBottomEnd_edgeMap output leaf b)
        rwa [bottomEndEquiv_symm_edgeMap, ← phase] at read
      · exact rest b member
    have caps : ∀ f, ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
        p.epsilon s).1 f).2‖ ≤ |Real.log p.epsilon| ^ Cv := by
      intro f
      by_cases member : (output.word.trace leaf.1).edgeMap f ∈ E
      · obtain ⟨he, -, -⟩ := atomFree _ member
        have read := (edges _ member he).1
        rwa [← phase] at read
      · exact restCaps f member
    exact ⟨graph, ⟨fun b => (full b).2.1, caps⟩, time, graph.1, fun b => (full b).2.2⟩

attribute [local irreducible] outputCoSpineBCore in
/-- On the readback graph (original regular contact), the reserved Gaussian is
the constant times the original end Gaussian times the original bottom
Gaussian (the published signed terminal product). -/
theorem reservedGaussianB_eq_sourceF (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (beta Bq : ℝ)
    (x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (regular : ∀ atom, x ∈ (input.presentations atom).definition73RegularContactStateSet p.epsilon) :
    reservedGaussianB p output leaf select noTwo beta Bq x =
      ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 40) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(x.1 edge).2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) *
          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(x.1 edge).2‖ ^ 2)) := by
  have terminal := word_terminal_signed_gaussian_product_coSpineB output leaf select noTwo
    input.presentations x regular (beta / 10)
  dsimp only at terminal
  rw [reservedGaussianB_eq_expandedB p output leaf select noTwo beta Bq x,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), terminal]

/-- A source Gaussian over a finset containing all source empty ends splits
into its part off `E` and one factor per edge of `E`. -/
theorem gaussian_splitF (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (A : Finset source.molecule.data.incidence.Edge)
    (hA : ∀ f, source.molecule.data.incidence.edgeForm f = .emptyEnd → f ∈ A) (c : ℝ)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    ENNReal.ofReal (Real.exp (-c * ∑ f ∈ A, ‖((prefixContactExpansion (output.word.trace leaf.1)
        input.presentations p.epsilon s).1 f).2‖ ^ 2)) =
      ENNReal.ofReal (Real.exp (-c * ∑ f ∈ A.filter
        (fun f => (output.word.trace leaf.1).edgeMap f ∉ E),
          ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon s).1 f).2‖ ^ 2)) *
        ∏ e ∈ E, ENNReal.ofReal (Real.exp (-c * ‖(s.1 e).2‖ ^ 2)) := by
  have phase : ∀ f, (prefixContactExpansion (output.word.trace leaf.1) input.presentations
      p.epsilon s).1 f = s.1 ((output.word.trace leaf.1).edgeMap f) := fun f =>
    prefixContactExpansion_phase _ _ _ _ _
  have split : ∑ f ∈ A, ‖((prefixContactExpansion (output.word.trace leaf.1)
        input.presentations p.epsilon s).1 f).2‖ ^ 2 =
      ∑ f ∈ A.filter (fun f => (output.word.trace leaf.1).edgeMap f ∉ E),
          ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon s).1 f).2‖ ^ 2 +
        ∑ e ∈ E, ‖(s.1 e).2‖ ^ 2 := by
    calc
      _ = ∑ f ∈ A.filter (fun f => (output.word.trace leaf.1).edgeMap f ∉ E),
            ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
              p.epsilon s).1 f).2‖ ^ 2 +
          ∑ f ∈ A.filter (fun f => (output.word.trace leaf.1).edgeMap f ∈ E),
            ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
              p.epsilon s).1 f).2‖ ^ 2 :=
        (Finset.sum_filter_not_add_sum_filter A
          (fun f => (output.word.trace leaf.1).edgeMap f ∈ E) _).symm
      _ = _ := by
        congr 1
        rw [← sum_filter_edgeMap_mem atomFree A hA (fun e => ‖(s.1 e).2‖ ^ 2)]
        exact Finset.sum_congr rfl fun f _ => by rw [phase]
  rw [split, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

theorem prod_emptyEndFactorB_of_forall (beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (edges : ∀ e ∈ E, ∀ he : (output.word.target leaf.1).incidence.IsBottomEnd e,
      bottomEndConditionB p hd two f0 finite input alpha Cv
        ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩) (s.1 e)) :
    ∏ e ∈ E, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e (s.1 e) =
      ∏ e ∈ E, (ENNReal.ofReal (Real.exp (-(beta / 40) * ‖(s.1 e).2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) * ‖(s.1 e).2‖ ^ 2))) := by
  refine Finset.prod_congr rfl fun e member => ?_
  obtain ⟨he, -, -⟩ := atomFree e member
  unfold emptyEndFactorB
  rw [dite_eq_left he, ite_eq_left (edges e member he), one_mul]

theorem prod_emptyEndFactorB_eq_zero (beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (fails : ¬ ∀ e ∈ E, ∀ he : (output.word.target leaf.1).incidence.IsBottomEnd e,
      bottomEndConditionB p hd two f0 finite input alpha Cv
        ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩) (s.1 e)) :
    ∏ e ∈ E, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e (s.1 e) = 0 := by
  simp only [not_forall] at fails
  obtain ⟨e, member, he, failure⟩ := fails
  refine Finset.prod_eq_zero member ?_
  unfold emptyEndFactorB
  rw [dite_eq_left he, ite_eq_right failure, zero_mul]

attribute [local irreducible] outputCoSpineBCore in
/-- **The Gaussian test of the sector, read at the restored state, is the
rest factor times the per-edge factors.** -/
theorem sector_factorF (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv
        (0, prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) =
      (if restConditionB p hd two f0 finite output leaf select noTwo choices orientations theta
          alpha Cv E
          (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) then
        restValueB p output leaf select noTwo beta Bq E
          (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s)
      else 0) *
        ∏ e ∈ E, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e (s.1 e) := by
  have sectorEq : sectorSpeedGaussianTestB p hd two f0 finite output leaf select noTwo choices
      orientations theta beta Bq alpha Cv
      (0, prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) =
      if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
            prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations ∧
        prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s ∈
          cappedSectorF p (input := input) alpha Cv ∧
        coveredWeightedPlusPayload p hd two f0 finite input beta
          (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) ≠ 0
      then
        reservedGaussianB p output leaf select noTwo beta Bq
            (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) /
          ENNReal.ofReal (remainingSpeedB p output leaf select noTwo
            (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s))
      else 0 := rfl
  have iff := sector_condition_iffF p hd two f0 finite select noTwo choices orientations theta
    beta alpha Cv atomFree s
  rw [sectorEq]
  by_cases rest : restConditionB p hd two f0 finite output leaf select noTwo choices orientations
      theta alpha Cv E
      (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s)
  · by_cases edges : ∀ e ∈ E, ∀ he : (output.word.target leaf.1).incidence.IsBottomEnd e,
        bottomEndConditionB p hd two f0 finite input alpha Cv
          ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩) (s.1 e)
    · have endMember : ∀ f, source.molecule.data.incidence.edgeForm f = .emptyEnd →
          f ∈ source.molecule.data.incidence.endEdges := fun f empty =>
        (source.molecule.data.incidence.mem_endEdges f).mpr (Or.inr (Or.inr empty))
      have bottomMember : ∀ f, source.molecule.data.incidence.edgeForm f = .emptyEnd →
          f ∈ source.molecule.data.incidence.bottomEndEdges := fun f empty =>
        (source.molecule.data.incidence.mem_bottomEndEdges f).mpr ⟨endMember f empty, Or.inl empty⟩
      rw [ite_eq_left (iff.mpr ⟨rest, edges⟩), ite_eq_left rest,
        prod_emptyEndFactorB_of_forall p hd two f0 finite beta alpha Cv atomFree s edges,
        reservedGaussianB_eq_sourceF p output leaf select noTwo beta Bq _ rest.1.1,
        gaussian_splitF p atomFree _ endMember (beta / 40) s,
        gaussian_splitF p atomFree _ bottomMember (beta / 10) s]
      unfold restValueB
      rw [Finset.prod_mul_distrib]
      simp only [div_eq_mul_inv]
      ac_rfl
    · rw [ite_eq_right (fun h => edges (iff.mp h).2),
        prod_emptyEndFactorB_eq_zero p hd two f0 finite beta alpha Cv s edges, mul_zero]
  · rw [ite_eq_right (fun h => rest (iff.mp h).1), ite_eq_right rest, zero_mul]

end Decomposition


/-! ## Measurability, invariance and the factorization -/

section Factorization

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

theorem measurable_remainingSpeedF (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Measurable (remainingSpeedB p output leaf select noTwo) := by
  have eq : remainingSpeedB p output leaf select noTwo = fun x =>
      ∏ atom ∈ Finset.univ \ sourceSelectedAtomsB output leaf select noTwo,
        atomOriginalSpeedB input.presentations x atom := rfl
  rw [eq]
  exact Finset.measurable_prod _ fun atom _ => by unfold atomOriginalSpeedB; fun_prop

theorem measurableSet_restConditionB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (E : Finset (output.word.target leaf.1).incidence.Edge)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    MeasurableSet {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
      restConditionB p hd two f0 finite output leaf select noTwo choices orientations theta
        alpha Cv E x} := by
  have graph : MeasurableSet
      {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, x) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  have time : MeasurableSet
      {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        x.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain source.molecule.data.layers
      input.tau).preimage measurable_snd
  have bottoms : MeasurableSet
      {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        ∀ b : source.molecule.data.incidence.BottomEnd,
          (output.word.trace leaf.1).edgeMap b.1 ∉ E →
            bottomEndConditionB p hd two f0 finite input alpha Cv b (x.1 b.1)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun b => ?_
    by_cases member : (output.word.trace leaf.1).edgeMap b.1 ∈ E
    · have eq : {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
          (output.word.trace leaf.1).edgeMap b.1 ∉ E →
            bottomEndConditionB p hd two f0 finite input alpha Cv b (x.1 b.1)} = Set.univ :=
        Set.eq_univ_of_forall fun _ notMember => absurd member notMember
      rw [eq]
      exact MeasurableSet.univ
    · have eq : {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
          (output.word.trace leaf.1).edgeMap b.1 ∉ E →
            bottomEndConditionB p hd two f0 finite input alpha Cv b (x.1 b.1)} =
          (fun x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
            x.1 b.1) ⁻¹' {z | bottomEndConditionB p hd two f0 finite input alpha Cv b z} :=
        Set.ext fun _ => ⟨fun h => h member, fun h _ => h⟩
      rw [eq]
      exact (measurableSet_bottomEndConditionB p hd two f0 finite input alpha Cv beta q ell
        before highest b).preimage ((measurable_pi_apply b.1).comp measurable_fst)
  have caps : MeasurableSet
      {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        ∀ f, (output.word.trace leaf.1).edgeMap f ∉ E →
          ‖(x.1 f).2‖ ≤ |Real.log p.epsilon| ^ Cv} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun f => ?_
    by_cases member : (output.word.trace leaf.1).edgeMap f ∈ E
    · have eq : {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
          (output.word.trace leaf.1).edgeMap f ∉ E →
            ‖(x.1 f).2‖ ≤ |Real.log p.epsilon| ^ Cv} = Set.univ :=
        Set.eq_univ_of_forall fun _ notMember => absurd member notMember
      rw [eq]
      exact MeasurableSet.univ
    · have eq : {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
          (output.word.trace leaf.1).edgeMap f ∉ E →
            ‖(x.1 f).2‖ ≤ |Real.log p.epsilon| ^ Cv} =
          {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
            ‖(x.1 f).2‖ ≤ |Real.log p.epsilon| ^ Cv} :=
        Set.ext fun _ => ⟨fun h => h member, fun h _ => h⟩
      rw [eq]
      exact measurableSet_le (by fun_prop) measurable_const
  have eq : {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
      restConditionB p hd two f0 finite output leaf select noTwo choices orientations theta
        alpha Cv E x} =
      {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, x) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} ∩
      ({x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        x.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau} ∩
      ({x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        ∀ b : source.molecule.data.incidence.BottomEnd,
          (output.word.trace leaf.1).edgeMap b.1 ∉ E →
            bottomEndConditionB p hd two f0 finite input alpha Cv b (x.1 b.1)} ∩
      {x : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        ∀ f, (output.word.trace leaf.1).edgeMap f ∉ E →
          ‖(x.1 f).2‖ ≤ |Real.log p.epsilon| ^ Cv})) :=
    Set.ext fun _ => Iff.rfl
  rw [eq]
  exact graph.inter (time.inter (bottoms.inter caps))

theorem measurable_restValueB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (beta Bq : ℝ)
    (E : Finset (output.word.target leaf.1).incidence.Edge) :
    Measurable (restValueB p output leaf select noTwo beta Bq E) := by
  have gaussian : ∀ (c : ℝ) (A : Finset source.molecule.data.incidence.Edge),
      Measurable (fun x : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence =>
        ENNReal.ofReal (Real.exp (-c * ∑ f ∈ A, ‖(x.1 f).2‖ ^ 2))) := fun c A =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun f _ => by fun_prop)))
  exact ((measurable_const.mul (gaussian _ _)).mul (gaussian _ _)).div
    (ENNReal.measurable_ofReal.comp (measurable_remainingSpeedF p output leaf select noTwo))

/-- **`G'` is measurable.** -/
theorem measurable_emptyEndRestB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (E : Finset (output.word.target leaf.1).incidence.Edge)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations
      theta beta Bq alpha Cv E) := by
  have expansion := measurable_prefixContactExpansion (d := d) (output.word.trace leaf.1)
    input.presentations p.epsilon
  have support := measurableSet_prefixContactSupport (d := d) (output.word.trace leaf.1)
    input.presentations p.epsilon
  have condition := (measurableSet_restConditionB p hd two f0 finite output leaf select noTwo
    choices orientations theta alpha Cv E beta q ell before highest).preimage expansion
  have value := (measurable_restValueB p output leaf select noTwo beta Bq E).comp expansion
  exact (measurable_const.indicator support).mul (value.ite condition measurable_const)

/-- `G'` only depends on the coordinates off `E`, through the clocks, the
phases off `E` and the parameter reader of the target state. -/
theorem emptyEndRestB_congr (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    {E : Finset (output.word.target leaf.1).incidence.Edge}
    (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (s s' : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (clocks : s.2 = s'.2) (phases : ∀ e, e ∉ E → s.1 e = s'.1 e)
    (reader : parameterReaderB (outputCoSpineBCore output leaf select noTwo).2 choices orientations
        (targetFullCore output leaf) d p.epsilon s =
      parameterReaderB (outputCoSpineBCore output leaf select noTwo).2 choices orientations
        (targetFullCore output leaf) d p.epsilon s') :
    emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
        alpha Cv E s =
      emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
        alpha Cv E s' := by
  obtain ⟨clocks', support⟩ := prefixContactExpansion_agree (output.word.trace leaf.1) p.epsilon
    (· ∈ E) (atomFree_hP atomFree) input.presentations s s' clocks phases
  have off : ∀ f, (output.word.trace leaf.1).edgeMap f ∉ E →
      (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s).1 f =
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s').1 f :=
    fun f member => by
      rw [prefixContactExpansion_phase, prefixContactExpansion_phase]
      exact phases _ member
  have ports : ∀ port,
      (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s).1
          (source.molecule.data.incidence.portEdge port) =
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s').1
          (source.molecule.data.incidence.portEdge port) :=
    fun port => off _ (edgeMap_portEdge_notMem atomFree port)
  have regular : ∀ atom,
      prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s ∈
          (input.presentations atom).definition73RegularContactStateSet p.epsilon ↔
        prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s' ∈
          (input.presentations atom).definition73RegularContactStateSet p.epsilon :=
    fun atom => mem_regular_congr (input.presentations atom) p.epsilon clocks' ports
  have graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
        prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations ↔
      (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
        prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s') ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations := by
    simp only [wordReadbackGraphB, Set.mem_ofPred_eq, stateTransport_prefixContactExpansion,
      reader, regular]
  have condition : restConditionB p hd two f0 finite output leaf select noTwo choices orientations
        theta alpha Cv E
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) ↔
      restConditionB p hd two f0 finite output leaf select noTwo choices orientations
        theta alpha Cv E
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s') := by
    unfold restConditionB
    rw [graph, clocks']
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
    · exact forall_congr' fun b => imp_congr_right fun member => by rw [off b.1 member]
    · exact forall_congr' fun f => imp_congr_right fun member => by rw [off f member]
  have value : restValueB p output leaf select noTwo beta Bq E
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) =
      restValueB p output leaf select noTwo beta Bq E
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s') := by
    have speed : remainingSpeedB p output leaf select noTwo
          (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) =
        remainingSpeedB p output leaf select noTwo
          (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s') := by
      change ∏ atom ∈ Finset.univ \ sourceSelectedAtomsB output leaf select noTwo,
          atomOriginalSpeedB input.presentations
            (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s)
            atom =
        ∏ atom ∈ Finset.univ \ sourceSelectedAtomsB output leaf select noTwo,
          atomOriginalSpeedB input.presentations
            (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s')
            atom
      refine Finset.prod_congr rfl fun atom _ => ?_
      unfold atomOriginalSpeedB RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot
      rw [ports, ports]
    have ends : ∑ f ∈ source.molecule.data.incidence.endEdges.filter
          (fun f => (output.word.trace leaf.1).edgeMap f ∉ E),
          ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon s).1 f).2‖ ^ 2 =
        ∑ f ∈ source.molecule.data.incidence.endEdges.filter
          (fun f => (output.word.trace leaf.1).edgeMap f ∉ E),
          ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon s').1 f).2‖ ^ 2 :=
      Finset.sum_congr rfl fun f member => by rw [off f (Finset.mem_filter.mp member).2]
    have bottoms : ∑ f ∈ source.molecule.data.incidence.bottomEndEdges.filter
          (fun f => (output.word.trace leaf.1).edgeMap f ∉ E),
          ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon s).1 f).2‖ ^ 2 =
        ∑ f ∈ source.molecule.data.incidence.bottomEndEdges.filter
          (fun f => (output.word.trace leaf.1).edgeMap f ∉ E),
          ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon s').1 f).2‖ ^ 2 :=
      Finset.sum_congr rfl fun f member => by rw [off f (Finset.mem_filter.mp member).2]
    unfold restValueB
    rw [ends, bottoms, speed]
  have indicator : (prefixContactSupport (output.word.trace leaf.1) input.presentations
        p.epsilon).indicator (fun _ => (1 : ℝ≥0∞)) s =
      (prefixContactSupport (output.word.trace leaf.1) input.presentations
        p.epsilon).indicator (fun _ => (1 : ℝ≥0∞)) s' := by
    by_cases member : s ∈ prefixContactSupport (output.word.trace leaf.1) input.presentations
        p.epsilon
    · rw [Set.indicator_of_mem member, Set.indicator_of_mem (support.mp member)]
    · rw [Set.indicator_of_notMem member,
        Set.indicator_of_notMem (fun other => member (support.mpr other))]
  unfold emptyEndRestB
  rw [indicator]
  by_cases holds : restConditionB p hd two f0 finite output leaf select noTwo choices
      orientations theta alpha Cv E
      (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s)
  · rw [ite_eq_left holds, ite_eq_left (condition.mp holds), value]
  · rw [ite_eq_right holds, ite_eq_right (fun other => holds (condition.mpr other))]

/-- **`G'` is invariant under every substitution of the coordinates of `E`.** -/
theorem emptyEndRestB_substSetB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    {E : Finset (output.word.target leaf.1).incidence.Edge}
    (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (ζ : (output.word.target leaf.1).incidence.Edge → PhasePoint d) :
    emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
        alpha Cv E (substSetB _ (· ∈ E) s ζ) =
      emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
        alpha Cv E s := by
  have onEmpty : ∀ e, e ∈ E → (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd :=
    fun e member => by
      obtain ⟨-, empty, -⟩ := atomFree e member
      exact empty
  refine emptyEndRestB_congr p hd two f0 finite output leaf select noTwo choices orientations
    theta beta Bq alpha Cv atomFree _ _ rfl (fun e member => ite_eq_right member) ?_
  rw [substSetB_eq_substEmptyB _ _ onEmpty s ζ]
  exact parameterReaderB_substEmptyB _ d _ _ _ _ _ _

-- copy of the private `measurable_speed_gaussian_original_testB` in
-- `Section92ActualCanonicalPrefixJointB2`
private theorem measurable_speed_gaussian_original_testF (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredSpeedGaussianGraphOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta Bq alpha Cv) := by
  have paid := (measurable_sector_testsB p hd two f0 finite output leaf select noTwo choices
    orientations theta beta Bq alpha Cv q ell before highest).2
  exact (paid.comp (measurable_const.prodMk measurable_id)).indicator
    (measurableSet_allEdgeCellCore output leaf)

/-- **The factorization of the restored Gaussian test** in the atom-free
source empty ends `E`: the leaf-cell indicator at the restored original state,
times `G'`, times one factor per edge of `E` read at that edge's phase. -/
theorem coveredSpeedGaussian_eq_factorB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (E : Finset (output.word.target leaf.1).incidence.Edge)
    (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv s =
      (allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
          (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) *
        emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta
          Bq alpha Cv E s *
        ∏ e ∈ E, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e (s.1 e) := by
  have measurableTest := measurable_speed_gaussian_original_testF p hd two f0 finite output leaf
    select noTwo choices orientations theta beta Bq alpha Cv q ell before highest
  unfold coveredSpeedGaussianGraphRestoredTestB emptyEndRestB
  rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ measurableTest]
  by_cases support : s ∈ prefixContactSupport (output.word.trace leaf.1) input.presentations
      p.epsilon
  · rw [Set.indicator_of_mem support, Set.indicator_of_mem support, one_mul]
    unfold coveredSpeedGaussianGraphOriginalTestB
    by_cases cell : prefixContactExpansion (output.word.trace leaf.1) input.presentations
        p.epsilon s ∈ allEdgeCellCore output leaf
    · rw [Set.indicator_of_mem cell, Set.indicator_of_mem cell, one_mul]
      exact sector_factorF p hd two f0 finite select noTwo choices orientations theta beta Bq
        alpha Cv atomFree s
    · rw [Set.indicator_of_notMem cell, Set.indicator_of_notMem cell, zero_mul, zero_mul]
  · rw [Set.indicator_of_notMem support, Set.indicator_of_notMem support, zero_mul, mul_zero,
      zero_mul]

/-- **The corollary for the fold**: the restored Gaussian test is at most
`G'` times the per-edge factors (the leaf-cell indicator is at most one). -/
theorem coveredSpeedGaussian_le_factorB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (E : Finset (output.word.target leaf.1).incidence.Edge)
    (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e)
    (s : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv s ≤
      emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta
          Bq alpha Cv E s *
        ∏ e ∈ E, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e (s.1 e) := by
  rw [coveredSpeedGaussian_eq_factorB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest E atomFree s]
  have cell : (allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
      (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon s) ≤ 1 := by
    by_cases member : prefixContactExpansion (output.word.trace leaf.1) input.presentations
        p.epsilon s ∈ allEdgeCellCore output leaf
    · exact (Set.indicator_of_mem member _).le
    · exact (Set.indicator_of_notMem member _).le.trans zero_le_one
  calc
    _ ≤ 1 * emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta
          beta Bq alpha Cv E s *
        ∏ e ∈ E, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e (s.1 e) :=
      mul_le_mul' (mul_le_mul' cell le_rfl) le_rfl
    _ = _ := by rw [one_mul]

/-- With `0 ≤ β` every per-edge factor is at most one. -/
theorem emptyEndFactorB_le_one (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (beta : ℝ) (nonnegative : 0 ≤ beta)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (e : (output.word.target leaf.1).incidence.Edge) (z : PhasePoint d) :
    emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e z ≤ 1 := by
  have gaussian : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal (Real.exp (-c * ‖z.2‖ ^ 2)) ≤ 1 :=
    fun c hc => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_iff.mpr (Or.inr ⟨neg_nonpos.mpr hc, sq_nonneg _⟩)))
  unfold emptyEndFactorB
  split_ifs
  · rw [one_mul]
    exact mul_le_one' (gaussian _ (div_nonneg nonnegative (by norm_num)))
      (gaussian _ (div_nonneg nonnegative (by norm_num)))
  · rw [zero_mul]
    exact zero_le_one
  · exact le_rfl

/-- **The factorization (existential form).** For a finset `E` of atom-free
source empty ends of the leaf target there are a measurable `G'`, invariant
under every substitution of the coordinates of `E`, and measurable finite
per-edge factors `g e` with
`G s = 1_cell (prefixContactExpansion s) · G' s · ∏_{e ∈ E} g e (s.1 e)`. -/
theorem coveredSpeedGaussian_factor_atomFreeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (E : Finset (output.word.target leaf.1).incidence.Edge)
    (atomFree : ∀ e ∈ E, AtomFreeSourceEmptyB output leaf e) :
    ∃ (G' : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
        ℝ≥0∞)
      (g : (output.word.target leaf.1).incidence.Edge → PhasePoint d → ℝ≥0∞),
      Measurable G' ∧ (∀ e, Measurable (g e)) ∧ (∀ e z, g e z ≠ ⊤) ∧
      (∀ original ζ, G' (substSetB _ (· ∈ E) original ζ) = G' original) ∧
      ∀ original, coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta beta Bq alpha Cv original =
        (allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
            (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon
              original) *
          G' original * ∏ e ∈ E, g e (original.1 e) :=
  ⟨emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
      alpha Cv E,
    emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv,
    measurable_emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations
      theta beta Bq alpha Cv E q ell before highest,
    measurable_emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv q ell before highest,
    emptyEndFactorB_ne_top p hd two f0 finite output leaf beta alpha Cv,
    emptyEndRestB_substSetB p hd two f0 finite output leaf select noTwo choices orientations
      theta beta Bq alpha Cv atomFree,
    coveredSpeedGaussian_eq_factorB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq alpha Cv q ell before highest E atomFree⟩

end Factorization

end

end Boltzmann.Estimates.Section92ActualEmptyEndFactorB
