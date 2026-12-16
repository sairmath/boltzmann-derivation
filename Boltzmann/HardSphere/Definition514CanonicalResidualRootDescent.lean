module

public import Boltzmann.HardSphere.Definition514CanonicalComponentRegularity

/-!
# The canonical residual as a Definition-5.14 qualified object

For the canonical residual of an exact one-layer regular representative, this
module proves the missing structural statement used on printed pages 51--52:
the residual roots descend into the previous literal label set.  The printed
premise that the previous labels are particle labels of the source is retained
exactly.  In fact, it is equivalent to the corresponding containment for the
residual, because every source line bearing a previous label is retained.

The proof includes a label-preserving equivalence between the actual source
and residual line carriers over the previous labels.  Thus labels are not used
as line identities, and no relabeling or cardinality-only surrogate occurs.
It also records the exact retained-root image and reuses the canonical theorem
classifying discarded components as those with one root and no previous-label
line.  No trajectory integral or Proposition-5.16 recurrence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

private theorem canonicalResidual_owner_mem_iff
    (source : LabeledMolecule) (Hprev : Finset ℕ)
    (line : source.data.incidence.Line) :
    definition57ExactComponentOfLine source line ∈
        definition514CanonicalResidualComponents source Hprev ↔
      (∃ other ∈ source.labels.linesLabeledBy Hprev,
        definition57ExactComponentOfLine source other =
          definition57ExactComponentOfLine source line) ∨
      2 ≤ (source.data.layers.rootLines.filter fun root ↦
        definition57ExactComponentOfLine source root =
          definition57ExactComponentOfLine source line).card := by
  classical
  simp only [definition514CanonicalResidualComponents, Finset.mem_filter]
  exact and_iff_right (Finset.mem_image.mpr
    ⟨line, source.data.incidence.mem_lineFinset line, rfl⟩)

private theorem canonicalResidual_restriction_share_component
    {ell : ℕ} (source : LabeledMolecule)
    (hsingle : Definition57IsSingleLayerAt ell source)
    (components : Finset source.data.incidence.MoleculeComponent)
    (first second : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components)
    (hsame : definition57ExactComponentOfLine source first.1 =
      definition57ExactComponentOfLine source second.1) :
    let R := canonicalComponentRestrictionLabeledMolecule source components
    let realization := canonicalComponentRestrictionRealization
      source.wellFormed components
    Definition514LinesShareComponent R.data
      (realization.lineEquiv first) (realization.lineEquiv second) := by
  classical
  let R := canonicalComponentRestrictionLabeledMolecule source components
  let realization := canonicalComponentRestrictionRealization
    source.wellFormed components
  have hsingleR : Definition57IsSingleLayerAt ell R := hsingle
  have hsource : source.data.incidence.SameMoleculeComponent
      (source.wellFormed.lineEndWellFormed.bottomEndOf first.1).1
      (source.wellFormed.lineEndWellFormed.bottomEndOf second.1).1 :=
    (source.data.incidence.moleculeComponentOfEdge_eq_iff _ _).mp hsame
  have hfirst := (source.data.mem_edgesInMoleculeComponents_iff components
    (first.bottomEnd source.wellFormed).1.1).mpr
      (first.bottomEnd source.wellFormed).2
  have hsecond := (source.data.mem_edgesInMoleculeComponents_iff components
    (second.bottomEnd source.wellFormed).1.1).mpr
      (second.bottomEnd source.wellFormed).2
  have hmapped := realization.sameMoleculeComponent_map hfirst hsecond hsource
  have htarget : R.data.incidence.SameMoleculeComponent
      (R.wellFormed.lineEndWellFormed.bottomEndOf
        (realization.lineEquiv first)).1
      (R.wellFormed.lineEndWellFormed.bottomEndOf
        (realization.lineEquiv second)).1 := by
    rw [realization.bottomEndOf_map, realization.bottomEndOf_map,
      realization.bottomEndEquiv_edge, realization.bottomEndEquiv_edge]
    exact hmapped
  have howners : definition57ExactComponentOfLine R
      (realization.lineEquiv first) = definition57ExactComponentOfLine R
      (realization.lineEquiv second) :=
    (R.data.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr htarget
  have h := (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
    hsingleR _ _).mp howners
  simpa only [Definition514LinesShareComponent,
    definition57320_atomsAt_top_eq_atomFinset hsingleR] using h

private theorem canonicalResidual_mem_of_previousLine
    (source : LabeledMolecule) (Hprev : Finset ℕ)
    (line : source.data.incidence.Line)
    (hline : line ∈ source.labels.linesLabeledBy Hprev) :
    definition57ExactComponentOfLine source line ∈
      definition514CanonicalResidualComponents source Hprev := by
  apply (canonicalResidual_owner_mem_iff source Hprev line).mpr
  exact Or.inl ⟨line, hline, rfl⟩

/-- The literal previous-label line carrier of the source is equivalent to
the literal previous-label line carrier of the canonical residual.  The map
is the actual canonical restriction naming, restricted to precisely those
lines whose physical labels lie in `Hprev`. -/
def definition514CanonicalResidualPreviousLineEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    {line : M.1.data.incidence.Line //
        line ∈ M.1.labels.linesLabeledBy Hprev} ≃
      {line : (canonicalComponentRestrictionLabeledMolecule M.1
          (definition514CanonicalResidualComponents M.1 Hprev)).data.incidence.Line //
        line ∈ (canonicalComponentRestrictionLabeledMolecule M.1
          (definition514CanonicalResidualComponents M.1 Hprev)).labels.linesLabeledBy
            Hprev} := by
  let source := M.1
  let components := definition514CanonicalResidualComponents source Hprev
  let R := canonicalComponentRestrictionLabeledMolecule source components
  let realization := canonicalComponentRestrictionRealization
    source.wellFormed components
  refine
    { toFun := fun line ↦ by
        let retained : ComponentRestrictionLine source.data
            source.wellFormed.lineEndWellFormed components :=
          ⟨line.1, (source.data.mem_linesInMoleculeComponents_iff
            source.wellFormed.lineEndWellFormed components line.1).mpr
              (canonicalResidual_mem_of_previousLine source Hprev line.1 line.2)⟩
        have hname : R.labels (realization.lineEquiv retained) =
            source.labels retained.1 :=
          componentRestrictionLabeling_naming source components retained
        exact ⟨realization.lineEquiv retained,
          (R.labels.mem_linesLabeledBy Hprev _).mpr (by
            rw [hname]
            exact (source.labels.mem_linesLabeledBy Hprev line.1).mp line.2)⟩
      invFun := fun line ↦ by
        let retained := realization.lineEquiv.symm line.1
        have hname : R.labels (realization.lineEquiv retained) =
            source.labels retained.1 :=
          componentRestrictionLabeling_naming source components retained
        exact ⟨retained.1,
          (source.labels.mem_linesLabeledBy Hprev retained.1).mpr (by
            have htarget := (R.labels.mem_linesLabeledBy Hprev line.1).mp line.2
            rw [← hname, realization.lineEquiv.apply_symm_apply]
            exact htarget)⟩
      left_inv := by
        intro line
        apply Subtype.ext
        let retained : ComponentRestrictionLine source.data
            source.wellFormed.lineEndWellFormed components :=
          ⟨line.1, (source.data.mem_linesInMoleculeComponents_iff
            source.wellFormed.lineEndWellFormed components line.1).mpr
              (canonicalResidual_mem_of_previousLine source Hprev line.1 line.2)⟩
        change (realization.lineEquiv.symm
          (realization.lineEquiv retained)).1 = line.1
        exact congrArg Subtype.val
          (realization.lineEquiv.symm_apply_apply retained)
      right_inv := by
        intro line
        apply Subtype.ext
        let retained := realization.lineEquiv.symm line.1
        change realization.lineEquiv retained = line.1
        exact realization.lineEquiv.apply_symm_apply line.1 }

/-- The previous-line carrier equivalence preserves the literal physical
label on the nose.  This is the representation bridge between source lines
and the independently named residual line carrier. -/
@[simp]
theorem definition514CanonicalResidualPreviousLineEquiv_apply_label
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (line : {line : M.1.data.incidence.Line //
      line ∈ M.1.labels.linesLabeledBy Hprev}) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    R.labels ((definition514CanonicalResidualPreviousLineEquiv M Hprev line).1) =
      M.1.labels line.1 := by
  let components := definition514CanonicalResidualComponents M.1 Hprev
  let R := canonicalComponentRestrictionLabeledMolecule M.1 components
  let realization := canonicalComponentRestrictionRealization
    M.1.wellFormed components
  let retained : ComponentRestrictionLine M.1.data
      M.1.wellFormed.lineEndWellFormed components :=
    ⟨line.1, (M.1.data.mem_linesInMoleculeComponents_iff
      M.1.wellFormed.lineEndWellFormed components line.1).mpr
        (canonicalResidual_mem_of_previousLine M.1 Hprev line.1 line.2)⟩
  change R.labels (realization.lineEquiv retained) = M.1.labels line.1
  exact componentRestrictionLabeling_naming M.1 components retained

/-- The printed previous-label containment holds for the canonical residual
exactly when it holds for the source.  The forward implication reflects the
inherited naming; the reverse implication uses that every previous-label
source line is retained. -/
theorem definition514CanonicalResidual_previousLabels_subset_iff
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    Hprev ⊆ R.labels.labelSet ↔ Hprev ⊆ M.1.labels.labelSet := by
  let components := definition514CanonicalResidualComponents M.1 Hprev
  let R := canonicalComponentRestrictionLabeledMolecule M.1 components
  let realization := canonicalComponentRestrictionRealization
    M.1.wellFormed components
  constructor
  · intro hresidual label hlabel
    obtain ⟨line, hline⟩ := (R.labels.mem_labelSet label).mp (hresidual hlabel)
    obtain ⟨sourceLine, rfl⟩ := realization.lineEquiv.surjective line
    exact (M.1.labels.mem_labelSet label).mpr
      ⟨sourceLine.1,
        (componentRestrictionLabeling_naming M.1 components sourceLine).symm.trans
          hline⟩
  · intro hsource label hlabel
    obtain ⟨line, hline⟩ := (M.1.labels.mem_labelSet label).mp (hsource hlabel)
    have hlinePrevious : line ∈ M.1.labels.linesLabeledBy Hprev :=
      (M.1.labels.mem_linesLabeledBy Hprev line).mpr (hline ▸ hlabel)
    let target := definition514CanonicalResidualPreviousLineEquiv M Hprev
      ⟨line, hlinePrevious⟩
    exact (R.labels.mem_labelSet label).mpr
      ⟨target.1,
        (definition514CanonicalResidualPreviousLineEquiv_apply_label
          M Hprev ⟨line, hlinePrevious⟩).trans hline⟩

/-- Independently of label-set containment, every root of the canonical
residual satisfies the raw line-carrier part of Definition 5.14.  A retained
component either meets a previous-label line or contains two source roots;
canonical restriction transports the corresponding complete-component
connection. -/
theorem definition514CanonicalResidual_rootDescends_raw
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    let components := definition514CanonicalResidualComponents M.1 Hprev
    let R := canonicalComponentRestrictionLabeledMolecule M.1 components
    Definition514RootDescendsInto R.data
      (R.labels.linesLabeledBy Hprev) := by
  classical
  let source := M.1
  let components := definition514CanonicalResidualComponents source Hprev
  let R := canonicalComponentRestrictionLabeledMolecule source components
  let realization := canonicalComponentRestrictionRealization
    source.wellFormed components
  let e := realization.lineEquiv
  have hsingle : Definition57IsSingleLayerAt ell source := M.2.1.2.1
  have hselected (line : source.data.incidence.Line) :
      line ∈ source.data.linesInMoleculeComponents
          source.wellFormed.lineEndWellFormed components ↔
        definition57ExactComponentOfLine source line ∈ components :=
    source.data.mem_linesInMoleculeComponents_iff
      source.wellFormed.lineEndWellFormed components line
  have hlabel (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
      R.labels (e line) = source.labels line.1 :=
    componentRestrictionLabeling_naming source components line
  have hroot (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
      R.data.layers.IsRootLine (e line) ↔ source.data.layers.IsRootLine line.1 :=
    realization.isRootLine_iff line
  change Definition514RootDescendsInto R.data
    (R.labels.linesLabeledBy Hprev)
  intro root _hrootMem
  obtain ⟨line, rfl⟩ := e.surjective root
  have hkeep := (hselected line.1).mp line.2
  rcases (canonicalResidual_owner_mem_iff source Hprev line.1).mp hkeep with
    hhit | htwo
  · obtain ⟨other, hother, howner⟩ := hhit
    have hotherKeep : definition57ExactComponentOfLine source other ∈
        components := howner ▸ hkeep
    let kept : ComponentRestrictionLine source.data
        source.wellFormed.lineEndWellFormed components :=
      ⟨other, (hselected other).mpr hotherKeep⟩
    right
    refine ⟨e kept, ?_, ?_⟩
    · apply (R.labels.mem_linesLabeledBy Hprev _).mpr
      rw [hlabel kept]
      exact (source.labels.mem_linesLabeledBy Hprev other).mp hother
    · exact canonicalResidual_restriction_share_component source hsingle
        components line kept howner.symm
  · obtain ⟨first, hfirst, second, hsecond, hne⟩ :=
      Finset.one_lt_card.mp htwo
    have hex : ∃ other, other ∈ source.data.layers.rootLines ∧
        definition57ExactComponentOfLine source other =
          definition57ExactComponentOfLine source line.1 ∧ other ≠ line.1 := by
      by_cases hfirstEq : first = line.1
      · exact ⟨second, (Finset.mem_filter.mp hsecond).1,
          (Finset.mem_filter.mp hsecond).2,
          fun h ↦ hne (hfirstEq.trans h.symm)⟩
      · exact ⟨first, (Finset.mem_filter.mp hfirst).1,
          (Finset.mem_filter.mp hfirst).2, hfirstEq⟩
    obtain ⟨other, hotherRoot, howner, hotherNe⟩ := hex
    have hotherKeep : definition57ExactComponentOfLine source other ∈
        components := howner ▸ hkeep
    let kept : ComponentRestrictionLine source.data
        source.wellFormed.lineEndWellFormed components :=
      ⟨other, (hselected other).mpr hotherKeep⟩
    have htargetNe : e kept ≠ e line := fun h ↦
      hotherNe (congrArg Subtype.val (e.injective h))
    have hshare := canonicalResidual_restriction_share_component source hsingle
      components line kept howner.symm
    left
    refine ⟨e kept, ?_, htargetNe, ?_⟩
    · exact (R.data.layers.mem_rootLines _).mpr
        ((hroot kept).mpr
          ((source.data.layers.mem_rootLines _).mp hotherRoot))
    · exact hshare.resolve_left (fun h ↦ htargetNe h.symm)

/-- The residual root-label set is precisely the image of source roots whose
complete components were retained.  This includes atom-free roots and does
not normalize or freshen labels. -/
theorem definition514CanonicalResidual_rootLabelSet_eq_retained
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    let components := definition514CanonicalResidualComponents M.1 Hprev
    let R := canonicalComponentRestrictionLabeledMolecule M.1 components
    R.labels.rootLabelSet R.data.layers =
      (M.1.data.layers.rootLines.filter fun root ↦
        definition57ExactComponentOfLine M.1 root ∈ components).image
          M.1.labels := by
  classical
  let source := M.1
  let components := definition514CanonicalResidualComponents source Hprev
  let R := canonicalComponentRestrictionLabeledMolecule source components
  let realization := canonicalComponentRestrictionRealization
    source.wellFormed components
  let e := realization.lineEquiv
  have hselected (line : source.data.incidence.Line) :
      line ∈ source.data.linesInMoleculeComponents
          source.wellFormed.lineEndWellFormed components ↔
        definition57ExactComponentOfLine source line ∈ components :=
    source.data.mem_linesInMoleculeComponents_iff
      source.wellFormed.lineEndWellFormed components line
  have hlabel (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
      R.labels (e line) = source.labels line.1 :=
    componentRestrictionLabeling_naming source components line
  have hroot (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
      R.data.layers.IsRootLine (e line) ↔ source.data.layers.IsRootLine line.1 :=
    realization.isRootLine_iff line
  ext label
  constructor
  · intro hmem
    obtain ⟨root, hrootSource, hrootLabel⟩ :=
      (R.labels.mem_rootLabelSet R.data.layers label).mp hmem
    obtain ⟨line, rfl⟩ := e.surjective root
    apply Finset.mem_image.mpr
    refine ⟨line.1, Finset.mem_filter.mpr ⟨?_, (hselected line.1).mp line.2⟩,
      ?_⟩
    · exact (source.data.layers.mem_rootLines _).mpr
        ((hroot line).mp hrootSource)
    · exact (hlabel line).symm.trans hrootLabel
  · intro hmem
    obtain ⟨root, hrootMem, hrootLabel⟩ := Finset.mem_image.mp hmem
    let kept : ComponentRestrictionLine source.data
        source.wellFormed.lineEndWellFormed components :=
      ⟨root, (hselected root).mpr (Finset.mem_filter.mp hrootMem).2⟩
    apply (R.labels.mem_rootLabelSet R.data.layers label).mpr
    refine ⟨e kept, ?_, (hlabel kept).trans hrootLabel⟩
    exact (hroot kept).mpr
      ((source.data.layers.mem_rootLines _).mp
        (Finset.mem_filter.mp hrootMem).1)

/-- The label-level Definition-5.14 statement for the canonical residual is
equivalent to the paper's original previous-label containment premise on the
source.  The raw descent part introduces no further hypothesis. -/
theorem definition514CanonicalResidual_rootDescendsIntoLabels_iff
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    Definition514RootDescendsIntoLabels R Hprev ↔
      Hprev ⊆ M.1.labels.labelSet := by
  let R := canonicalComponentRestrictionLabeledMolecule M.1
    (definition514CanonicalResidualComponents M.1 Hprev)
  change (Hprev ⊆ R.labels.labelSet ∧
    Definition514RootDescendsInto R.data (R.labels.linesLabeledBy Hprev)) ↔
      Hprev ⊆ M.1.labels.labelSet
  constructor
  · exact fun h ↦
      (definition514CanonicalResidual_previousLabels_subset_iff M Hprev).mp h.1
  · intro hsource
    exact ⟨
      (definition514CanonicalResidual_previousLabels_subset_iff M Hprev).mpr
        hsource,
      definition514CanonicalResidual_rootDescends_raw M Hprev⟩

/-- A single proposition packages the exact regular residual, its literal
Definition-5.14 qualification, the retained-root image, and the exact
discarded-single classification.  Every field refers to the actual canonical
restriction carrier. -/
structure Definition514CanonicalResidualPaperQualification
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q)
    (Hprev : Finset ℕ) : Prop where
  exactRegular :
    let components := definition514CanonicalResidualComponents M.1 Hprev
    let R := canonicalComponentRestrictionLabeledMolecule M.1 components
    Definition57ExactIsFRepresentativeAtRoot parameters ell
      (R.labels.rootLabelSet R.data.layers) R
  rootDescent :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    Definition514RootDescendsIntoLabels R Hprev
  retainedRootLabels :
    let components := definition514CanonicalResidualComponents M.1 Hprev
    let R := canonicalComponentRestrictionLabeledMolecule M.1 components
    R.labels.rootLabelSet R.data.layers =
      (M.1.data.layers.rootLines.filter fun root ↦
        definition57ExactComponentOfLine M.1 root ∈ components).image M.1.labels
  discardedComponents :
    ∀ component : Definition57ExactComponent M.1,
      component ∉ definition514CanonicalResidualComponents M.1 Hprev ↔
        (∀ line : M.1.data.incidence.Line,
          definition57ExactComponentOfLine M.1 line = component →
            M.1.labels line ∉ Hprev) ∧
        ∃! root : M.1.data.incidence.Line,
          M.1.data.layers.IsRootLine root ∧
            definition57ExactComponentOfLine M.1 root = component

/-- The canonical residual is paper-qualified under exactly the printed
source containment premise. -/
theorem definition514CanonicalResidualPaperQualification_iff
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Definition514CanonicalResidualPaperQualification M Hprev ↔
      Hprev ⊆ M.1.labels.labelSet := by
  constructor
  · intro qualified
    exact (definition514CanonicalResidual_rootDescendsIntoLabels_iff
      M Hprev).mp qualified.rootDescent
  · intro hsource
    refine ⟨
      definition57ExactFAtRoot_canonicalComponentRestriction M
        (definition514CanonicalResidualComponents M.1 Hprev),
      (definition514CanonicalResidual_rootDescendsIntoLabels_iff
        M Hprev).mpr hsource,
      definition514CanonicalResidual_rootLabelSet_eq_retained M Hprev,
      ?_⟩
    intro component
    exact definition514CanonicalResidual_discarded_iff_single
      M Hprev component

end

end Boltzmann.HardSphere
