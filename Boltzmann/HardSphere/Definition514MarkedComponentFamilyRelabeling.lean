module

public import Boltzmann.HardSphere.Definition514RetainedClassEligibility

/-!
# Marked component-family relabeling for Definition 5.14

The forward component package of Definition 5.14 is initially indexed by a
chosen marked exact-`F` representative.  This module records the
exact covariance data needed before that package can be descended.  It keeps
the literal previous-label marking, the retained marked class, every
single-root `T` class, and the genuine nonroot-label block carriers.

The statements below do not construct an inverse assembly, equation (5.61),
or Proposition 5.16.  In particular, block carrier equivalences are retained
and are never replaced by cardinality equalities.

The final representative-independent quotient contains only canonical
families obtained from an ambient marked representative.  It is not the
larger sigma/product of arbitrarily and independently chosen retained
classes, single-root classes, and allocations; constructing and identifying
that carrier still requires the converse assembly and canonical-recovery
theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

namespace Definition514MarkedExactFAtRootIso

/-- The literal retained root-label set is invariant under a simultaneous
marked Definition-3.3 relabeling. -/
theorem canonicalRetainedRootLabels_eq
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    definition514CanonicalRetainedRootLabels source =
      definition514CanonicalRetainedRootLabels target := by
  exact rootLabelSet_eq_of_labeledMoleculeIso
    iso.canonicalResidualRestrictionIso

/-- The intrinsic discarded-root equivalence preserves its literal root
label. -/
@[simp]
theorem singleRootEquiv_label
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (root : Definition514SingleRoot source.molecule source.previousLabels) :
    target.molecule.1.labels (iso.singleRootEquiv root).1 =
      source.molecule.1.labels root.1 := by
  exact iso.moleculeIso.rootLabel_map root.1 root.2.1

/-- The literal discarded-root label finset is invariant.  This is stronger
than equality of the numbers of discarded roots. -/
theorem canonicalSingleRootLabelSet_eq
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    definition514CanonicalSingleRootLabelSet source =
      definition514CanonicalSingleRootLabelSet target := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨root, _, hroot⟩ := Finset.mem_image.mp hlabel
    exact Finset.mem_image.mpr
      ⟨iso.singleRootEquiv root, Finset.mem_univ _,
        (iso.singleRootEquiv_label root).trans hroot⟩
  · intro hlabel
    obtain ⟨root, _, hroot⟩ := Finset.mem_image.mp hlabel
    let sourceRoot := iso.singleRootEquiv.symm root
    refine Finset.mem_image.mpr
      ⟨sourceRoot, Finset.mem_univ _, ?_⟩
    have hmap : iso.singleRootEquiv sourceRoot = root :=
      iso.singleRootEquiv.apply_symm_apply root
    have hlabelMap := iso.singleRootEquiv_label sourceRoot
    rw [hmap] at hlabelMap
    exact hlabelMap.symm.trans hroot

/-- Exact equivalence of the literal previous-label carriers under an
arbitrary marked Definition-3.3 isomorphism.  It factors through the unique lines
carrying those labels and therefore does not require the finer order premise
from Definition 5.7(2c). -/
noncomputable def previousLabelEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    {label : ℕ // label ∈ source.previousLabels} ≃
      {label : ℕ // label ∈ target.previousLabels} := by
  let sourceLines :=
    {line : source.molecule.1.data.incidence.Line //
      line ∈ source.molecule.1.labels.linesLabeledBy source.previousLabels}
  let targetLines :=
    {line : target.molecule.1.data.incidence.Line //
      line ∈ target.molecule.1.labels.linesLabeledBy target.previousLabels}
  let lineEquiv : sourceLines ≃ targetLines :=
    { toFun := fun line =>
        ⟨iso.moleculeIso.dataIso.incidenceIso.lineEquiv line.1,
          (target.molecule.1.labels.mem_linesLabeledBy
            target.previousLabels _).mpr
            ((iso.previous_mem_map line.1).mpr
              ((source.molecule.1.labels.mem_linesLabeledBy
                source.previousLabels line.1).mp line.2))⟩
      invFun := fun line =>
        ⟨iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm line.1,
          (source.molecule.1.labels.mem_linesLabeledBy
            source.previousLabels _).mpr (by
            have htarget :=
              (target.molecule.1.labels.mem_linesLabeledBy
                target.previousLabels line.1).mp line.2
            let sourceLine :=
              iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm line.1
            have hmap :
                iso.moleculeIso.dataIso.incidenceIso.lineEquiv sourceLine =
                  line.1 :=
              iso.moleculeIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply
                line.1
            exact (iso.previous_mem_map sourceLine).mp (by
              simpa [sourceLine, hmap] using htarget))⟩
      left_inv := by
        intro line
        apply Subtype.ext
        simp
      right_inv := by
        intro line
        apply Subtype.ext
        simp }
  exact
    (source.molecule.1.labels.linesLabeledByEquiv source.previousLabels
      source.previousLabels_subset).symm |>.trans
      (lineEquiv.trans
        (target.molecule.1.labels.linesLabeledByEquiv target.previousLabels
          target.previousLabels_subset))

/-- The target label chosen by `previousLabelEquiv` is carried by exactly the
ambient transport of the source line carrying the input label. -/
@[simp]
theorem lineOfPreviousLabel_previousLabelEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (label : {label : ℕ // label ∈ source.previousLabels}) :
    definition514MarkedLineOfPreviousLabel target
        (iso.previousLabelEquiv label) =
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (definition514MarkedLineOfPreviousLabel source label) := by
  apply target.molecule.1.labels.injective
  rw [definition514MarkedLineOfPreviousLabel_label]
  unfold previousLabelEquiv
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  rfl

/-- Representative-independent literal discarded-root labels, transported
by the identity on their natural-number values. -/
def singleRootLabelEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    {label : ℕ // label ∈ definition514CanonicalSingleRootLabelSet source} ≃
      {label : ℕ // label ∈ definition514CanonicalSingleRootLabelSet target} where
  toFun label := ⟨label.1, by
    rw [← iso.canonicalSingleRootLabelSet_eq]
    exact label.2⟩
  invFun label := ⟨label.1, by
    rw [iso.canonicalSingleRootLabelSet_eq]
    exact label.2⟩
  left_inv label := Subtype.ext rfl
  right_inv label := Subtype.ext rfl

@[simp]
theorem singleRootLabelEquiv_apply_val
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (label : {label : ℕ //
      label ∈ definition514CanonicalSingleRootLabelSet source}) :
    (iso.singleRootLabelEquiv label).1 = label.1 :=
  rfl

/-- The intrinsic-root-to-literal-label squares commute exactly. -/
theorem singleRootEquiv_trans_labelEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    iso.singleRootEquiv.trans
        (definition514CanonicalSingleRootEquivLabelSet target) =
      (definition514CanonicalSingleRootEquivLabelSet source).trans
        iso.singleRootLabelEquiv := by
  ext root
  exact iso.singleRootEquiv_label root

/-- Component slots are transported by fixing the retained `none` slot and
using the exact discarded-root equivalence on every `some` slot. -/
def componentIndexEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Option (Definition514SingleRoot source.molecule source.previousLabels) ≃
      Option (Definition514SingleRoot target.molecule target.previousLabels) :=
  Equiv.optionCongr iso.singleRootEquiv

@[simp]
theorem componentIndexEquiv_none
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    iso.componentIndexEquiv none = none :=
  rfl

@[simp]
theorem componentIndexEquiv_some
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (root : Definition514SingleRoot source.molecule source.previousLabels) :
    iso.componentIndexEquiv (some root) = some (iso.singleRootEquiv root) :=
  rfl

/-- Exact equivalence between the physical nonroot-label carriers of
corresponding actual components.  It factors through the actual nonroot-line
carrier and the marked component-restriction isomorphism. -/
def actualComponentNonrootLabelEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (part : Option
      (Definition514SingleRoot source.molecule source.previousLabels)) :
    {label : ℕ // label ∈ definition514ActualComponentNonrootLabelSet
      source.molecule source.previousLabels part} ≃
      {label : ℕ // label ∈ definition514ActualComponentNonrootLabelSet
        target.molecule target.previousLabels (iso.componentIndexEquiv part)} :=
  (nonrootLineEquivNonrootLabelSet
      (definition514ComponentPart source.molecule source.previousLabels part)).symm
    |>.trans
      ((iso.componentPartIso part).dataIso.nonrootLineEquiv.trans
        (nonrootLineEquivNonrootLabelSet
          (definition514ComponentPart target.molecule target.previousLabels
            (iso.componentIndexEquiv part))))

/-- The component nonroot-label equivalence transports the exact ambient
line represented by a component label.  The two displayed labels may be
different natural numbers, as permitted by Definition 3.3. -/
theorem actualComponentNonrootLabelEquiv_ambientLine
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (part : Option
      (Definition514SingleRoot source.molecule source.previousLabels))
    (label : {label : ℕ //
      label ∈ definition514ActualComponentNonrootLabelSet
        source.molecule source.previousLabels part}) :
    let sourceLine :=
      (nonrootLineEquivNonrootLabelSet
        (definition514ComponentPart source.molecule source.previousLabels part)).symm
          label
    let targetLine :=
      (nonrootLineEquivNonrootLabelSet
        (definition514ComponentPart target.molecule target.previousLabels
          (iso.componentIndexEquiv part))).symm
            (iso.actualComponentNonrootLabelEquiv part label)
    definition514ComponentLineEmbedding target.molecule target.previousLabels
        (iso.componentIndexEquiv part) targetLine.1 =
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (definition514ComponentLineEmbedding source.molecule
          source.previousLabels part sourceLine.1) := by
  dsimp only
  have hfamily := iso.componentLineFamilyEquiv_decoder
    ⟨part,
      ((nonrootLineEquivNonrootLabelSet
        (definition514ComponentPart source.molecule source.previousLabels part)).symm
          label).1⟩
  change
    definition514ComponentLineEmbedding target.molecule target.previousLabels
        (iso.componentIndexEquiv part)
        (((nonrootLineEquivNonrootLabelSet
            (definition514ComponentPart target.molecule target.previousLabels
              (iso.componentIndexEquiv part))).symm
          ((nonrootLineEquivNonrootLabelSet
              (definition514ComponentPart target.molecule target.previousLabels
                (iso.componentIndexEquiv part)))
            ((iso.componentPartIso part).dataIso.nonrootLineEquiv
              ((nonrootLineEquivNonrootLabelSet
                (definition514ComponentPart source.molecule
                  source.previousLabels part)).symm label)))).1) = _
  rw [Equiv.symm_apply_apply]
  exact hfamily

/-- The exact dependent sigma of all component nonroot-label carriers is
covariant under a marked relabeling. -/
def actualComponentNonrootLabelFamilyEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    (Σ part : Option
        (Definition514SingleRoot source.molecule source.previousLabels),
      {label : ℕ // label ∈ definition514ActualComponentNonrootLabelSet
        source.molecule source.previousLabels part}) ≃
      (Σ part : Option
          (Definition514SingleRoot target.molecule target.previousLabels),
        {label : ℕ // label ∈ definition514ActualComponentNonrootLabelSet
          target.molecule target.previousLabels part}) :=
  Equiv.sigmaCongr iso.componentIndexEquiv fun part =>
    iso.actualComponentNonrootLabelEquiv part

/-- The ambient nonroot-label carrier equivalence induced by the exact
component-family transport.  This definition makes the representative-level forward
decomposition square commute by construction, while the preceding
fiberwise theorem identifies its action on actual component lines. -/
def ambientNonrootLabelEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    {label : ℕ // label ∈ source.molecule.1.labels.nonrootLabelSet
      source.molecule.1.data.layers} ≃
      {label : ℕ // label ∈ target.molecule.1.labels.nonrootLabelSet
        target.molecule.1.data.layers} :=
  (definition514AmbientNonrootLabelEquivComponentLabels
      source.molecule source.previousLabels).trans
    (iso.actualComponentNonrootLabelFamilyEquiv.trans
      (definition514AmbientNonrootLabelEquivComponentLabels
        target.molecule target.previousLabels).symm)

/-- Exact covariance square for the reversible ambient-to-component
nonroot-label decomposition. -/
theorem ambientNonrootLabelEquiv_componentDecomposition
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (label : {label : ℕ //
      label ∈ source.molecule.1.labels.nonrootLabelSet
        source.molecule.1.data.layers}) :
    definition514AmbientNonrootLabelEquivComponentLabels
        target.molecule target.previousLabels
        (iso.ambientNonrootLabelEquiv label) =
      iso.actualComponentNonrootLabelFamilyEquiv
        (definition514AmbientNonrootLabelEquivComponentLabels
          source.molecule source.previousLabels label) := by
  change
    (definition514AmbientNonrootLabelEquivComponentLabels
      target.molecule target.previousLabels)
        ((definition514AmbientNonrootLabelEquivComponentLabels
          target.molecule target.previousLabels).symm
            (iso.actualComponentNonrootLabelFamilyEquiv
              (definition514AmbientNonrootLabelEquivComponentLabels
                source.molecule source.previousLabels label))) = _
  exact (definition514AmbientNonrootLabelEquivComponentLabels
    target.molecule target.previousLabels).apply_symm_apply _

/-- Extend the exact finite ambient nonroot-label equivalence to a
permutation of all natural labels.  Only its action on the source nonroot
label finset is used below. -/
def ambientNonrootLabelPermutation
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Equiv.Perm ℕ :=
  iso.ambientNonrootLabelEquiv.extendSubtype

/-- On every actual source nonroot label, the extended permutation agrees
with the carrier equivalence from the commuting decomposition square. -/
theorem ambientNonrootLabelPermutation_apply
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (label : {label : ℕ //
      label ∈ source.molecule.1.labels.nonrootLabelSet
        source.molecule.1.data.layers}) :
    iso.ambientNonrootLabelPermutation label.1 =
      (iso.ambientNonrootLabelEquiv label).1 := by
  exact Equiv.extendSubtype_apply_of_mem
    iso.ambientNonrootLabelEquiv label.1 label.2

/-- The induced ambient permutation sends the complete source nonroot-label
finset onto the complete target nonroot-label finset. -/
theorem ambientNonrootLabelSet_image
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    (source.molecule.1.labels.nonrootLabelSet
        source.molecule.1.data.layers).image
        iso.ambientNonrootLabelPermutation =
      target.molecule.1.labels.nonrootLabelSet
        target.molecule.1.data.layers := by
  apply Finset.eq_of_subset_of_card_le
  · intro label hlabel
    obtain ⟨sourceLabel, hsource, rfl⟩ := Finset.mem_image.mp hlabel
    exact Equiv.extendSubtype_mem iso.ambientNonrootLabelEquiv
      sourceLabel hsource
  · rw [Finset.card_image_of_injective _
      iso.ambientNonrootLabelPermutation.injective]
    have hcard := Fintype.card_congr iso.ambientNonrootLabelEquiv
    simpa only [Fintype.card_coe] using hcard.symm.le

/-- Each literal actual component block is sent onto the corresponding
target block by the same ambient permutation.  Thus the partition transport
is globally coherent, not a collection of unrelated equicardinality facts. -/
theorem actualComponentNonrootLabelSet_image
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (part : Option
      (Definition514SingleRoot source.molecule source.previousLabels)) :
    (definition514ActualComponentNonrootLabelSet source.molecule
        source.previousLabels part).image iso.ambientNonrootLabelPermutation =
      definition514ActualComponentNonrootLabelSet target.molecule
        target.previousLabels (iso.componentIndexEquiv part) := by
  apply Finset.eq_of_subset_of_card_le
  · intro targetLabel htargetLabel
    obtain ⟨sourceLabel, hsourceLabel, rfl⟩ :=
      Finset.mem_image.mp htargetLabel
    let componentLabel : {label : ℕ //
        label ∈ definition514ActualComponentNonrootLabelSet source.molecule
          source.previousLabels part} :=
      ⟨sourceLabel, hsourceLabel⟩
    let sourceAmbient : {label : ℕ //
        label ∈ source.molecule.1.labels.nonrootLabelSet
          source.molecule.1.data.layers} :=
      ⟨sourceLabel,
        definition514ActualComponentNonrootLabelSet_subset source.molecule
          source.previousLabels part hsourceLabel⟩
    let sourceEntry :
        Σ sourcePart : Option
            (Definition514SingleRoot source.molecule source.previousLabels),
          {label : ℕ // label ∈
            definition514ActualComponentNonrootLabelSet source.molecule
              source.previousLabels sourcePart} :=
      ⟨part, componentLabel⟩
    have hsourceAmbient : sourceAmbient =
        (definition514AmbientNonrootLabelEquivComponentLabels
          source.molecule source.previousLabels).symm sourceEntry := by
      apply Subtype.ext
      exact (definition514AmbientNonrootLabelEquivComponentLabels_symm_apply_val
        source.molecule source.previousLabels sourceEntry).symm
    have hsourceDecomposition :
        definition514AmbientNonrootLabelEquivComponentLabels source.molecule
            source.previousLabels sourceAmbient = sourceEntry := by
      rw [hsourceAmbient]
      exact (definition514AmbientNonrootLabelEquivComponentLabels
        source.molecule source.previousLabels).apply_symm_apply sourceEntry
    let targetEntry := iso.actualComponentNonrootLabelFamilyEquiv sourceEntry
    have hnatural := iso.ambientNonrootLabelEquiv_componentDecomposition
      sourceAmbient
    rw [hsourceDecomposition] at hnatural
    have htargetAmbient := congrArg
      (definition514AmbientNonrootLabelEquivComponentLabels target.molecule
        target.previousLabels).symm hnatural
    simp only [Equiv.symm_apply_apply] at htargetAmbient
    have htargetValue :=
      definition514AmbientNonrootLabelEquivComponentLabels_symm_apply_val
        target.molecule target.previousLabels targetEntry
    have hpermutation := iso.ambientNonrootLabelPermutation_apply sourceAmbient
    have hvalue : iso.ambientNonrootLabelPermutation sourceLabel =
        targetEntry.2.1 := by
      calc
        iso.ambientNonrootLabelPermutation sourceLabel =
            (iso.ambientNonrootLabelEquiv sourceAmbient).1 := hpermutation
        _ = ((definition514AmbientNonrootLabelEquivComponentLabels
              target.molecule target.previousLabels).symm targetEntry).1 :=
          congrArg Subtype.val htargetAmbient
        _ = targetEntry.2.1 := htargetValue
    rw [hvalue]
    exact targetEntry.2.2
  · rw [Finset.card_image_of_injective _
      iso.ambientNonrootLabelPermutation.injective]
    have hcard := Fintype.card_congr
      (iso.actualComponentNonrootLabelEquiv part)
    simpa only [Fintype.card_coe] using hcard.symm.le

/-! ### Exact transport of the recursive ordered allocation -/

/-- Transport a genuine recursive ordered label allocation through an
ambient permutation carrying the source label finset onto the target. -/
private noncomputable def c618MapOrderedLabelAllocation
    (sigma : Equiv.Perm ℕ) {sourceLabels targetLabels : Finset ℕ}
    {sizes : List ℕ} (hlabels : sourceLabels.image sigma = targetLabels) :
    Proposition516OrderedLabelAllocation sourceLabels sizes →
      Proposition516OrderedLabelAllocation targetLabels sizes := by
  induction sizes generalizing sourceLabels targetLabels with
  | nil =>
      intro allocation
      have hsource : sourceLabels = ∅ := allocation.down.down
      have htarget : targetLabels = ∅ := by
        rw [← hlabels, hsource]
        simp
      exact ULift.up (PLift.up htarget)
  | cons size sizes ih =>
      intro allocation
      let sourceChosen : Finset ℕ := allocation.1.1
      have hsourceChosen := Finset.mem_powersetCard.mp allocation.1.2
      let targetChosenFinset : Finset ℕ := sourceChosen.image sigma
      have htargetSubset : targetChosenFinset ⊆ targetLabels := by
        intro label hlabel
        obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hlabel
        rw [← hlabels]
        exact Finset.mem_image.mpr
          ⟨source, hsourceChosen.1 hsource, rfl⟩
      have htargetCard : targetChosenFinset.card = size := by
        change (sourceChosen.image sigma).card = size
        rw [Finset.card_image_of_injective _ sigma.injective]
        exact hsourceChosen.2
      let targetChosen : targetLabels.powersetCard size :=
        ⟨targetChosenFinset,
          Finset.mem_powersetCard.mpr ⟨htargetSubset, htargetCard⟩⟩
      have hremaining :
          (sourceLabels \ sourceChosen).image sigma =
            targetLabels \ targetChosen.1 := by
        rw [Finset.image_sdiff sourceLabels sourceChosen sigma.injective,
          hlabels]
      exact ⟨targetChosen, ih hremaining allocation.2⟩

/-- The transported allocation exposes exactly the source blocks imaged by
the ambient permutation, in the same displayed order. -/
private theorem c618MapOrderedLabelAllocation_blocks
    (sigma : Equiv.Perm ℕ) {sourceLabels targetLabels : Finset ℕ}
    {sizes : List ℕ} (hlabels : sourceLabels.image sigma = targetLabels)
    (allocation : Proposition516OrderedLabelAllocation sourceLabels sizes) :
    (c618MapOrderedLabelAllocation sigma hlabels allocation).blocks =
      allocation.blocks.map (Finset.image sigma) := by
  induction sizes generalizing sourceLabels targetLabels with
  | nil => rfl
  | cons size sizes ih =>
      let sourceChosen : Finset ℕ := allocation.1.1
      let targetChosenFinset : Finset ℕ := sourceChosen.image sigma
      have hsourceChosen := Finset.mem_powersetCard.mp allocation.1.2
      have htargetSubset : targetChosenFinset ⊆ targetLabels := by
        intro label hlabel
        obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hlabel
        rw [← hlabels]
        exact Finset.mem_image.mpr
          ⟨source, hsourceChosen.1 hsource, rfl⟩
      have htargetCard : targetChosenFinset.card = size := by
        change (sourceChosen.image sigma).card = size
        rw [Finset.card_image_of_injective _ sigma.injective]
        exact hsourceChosen.2
      let targetChosen : targetLabels.powersetCard size :=
        ⟨targetChosenFinset,
          Finset.mem_powersetCard.mpr ⟨htargetSubset, htargetCard⟩⟩
      have hremaining :
          (sourceLabels \ sourceChosen).image sigma =
            targetLabels \ targetChosen.1 := by
        rw [Finset.image_sdiff sourceLabels sourceChosen sigma.injective,
          hlabels]
      change targetChosen.1 ::
          (c618MapOrderedLabelAllocation sigma hremaining allocation.2).blocks =
        sourceChosen.image sigma ::
          allocation.2.blocks.map (Finset.image sigma)
      apply List.cons_eq_cons.mpr
      exact ⟨rfl, ih hremaining allocation.2⟩

/-- The recursive canonical allocation transported to the target ambient label
finset.  Its size vector retains the source component order; the next theorem
identifies every displayed target block in that transported order. -/
noncomputable def transportedCanonicalOrderedNonrootLabelAllocation
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Proposition516OrderedLabelAllocation
      (target.molecule.1.labels.nonrootLabelSet target.molecule.1.data.layers)
      (((Finset.univ : Finset (Option
          (Definition514SingleRoot source.molecule source.previousLabels))).toList.map
        (definition514ActualComponentNonrootLabelSet source.molecule
          source.previousLabels)).map Finset.card) :=
  c618MapOrderedLabelAllocation iso.ambientNonrootLabelPermutation
    iso.ambientNonrootLabelSet_image
    (definition514CanonicalOrderedNonrootLabelAllocation source.molecule
      source.previousLabels)

/-- The exact target component order obtained by transporting the source
implementation order.  It is intentionally distinguished from the target's
independently chosen `Finset.toList` order. -/
def transportedComponentIndexList
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    List (Option
      (Definition514SingleRoot target.molecule target.previousLabels)) :=
  (Finset.univ : Finset (Option
    (Definition514SingleRoot source.molecule source.previousLabels))).toList.map
      iso.componentIndexEquiv

/-- The transported component order has no repetitions. -/
theorem transportedComponentIndexList_nodup
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    iso.transportedComponentIndexList.Nodup := by
  apply List.Nodup.map iso.componentIndexEquiv.injective
  exact Finset.nodup_toList _

/-- The transported order contains every target component slot exactly once. -/
theorem transportedComponentIndexList_toFinset
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    iso.transportedComponentIndexList.toFinset = Finset.univ := by
  ext targetPart
  constructor
  · intro _
    exact Finset.mem_univ targetPart
  · intro _
    let sourcePart := iso.componentIndexEquiv.symm targetPart
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr
      ⟨sourcePart, Finset.mem_toList.mpr (Finset.mem_univ sourcePart), by
        simp [sourcePart]⟩

/-- Exact block list of the transported recursive allocation.  The target
component slots occur in the transported source order, avoiding any false
naturality claim about the implementation choice `Finset.toList`. -/
theorem transportedCanonicalOrderedNonrootLabelAllocation_blocks
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    iso.transportedCanonicalOrderedNonrootLabelAllocation.blocks =
      (Finset.univ : Finset (Option
        (Definition514SingleRoot source.molecule source.previousLabels))).toList.map
        (fun part => definition514ActualComponentNonrootLabelSet target.molecule
          target.previousLabels (iso.componentIndexEquiv part)) := by
  rw [transportedCanonicalOrderedNonrootLabelAllocation,
    c618MapOrderedLabelAllocation_blocks,
    definition514CanonicalOrderedNonrootLabelAllocation_blocks,
    List.map_map]
  apply List.map_congr_left
  intro part _
  exact iso.actualComponentNonrootLabelSet_image part

/-- Equivalent formulation: the transported allocation's literal blocks
are the target component blocks read in the transported target index order. -/
theorem transportedCanonicalOrderedNonrootLabelAllocation_blocks_indexList
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    iso.transportedCanonicalOrderedNonrootLabelAllocation.blocks =
      iso.transportedComponentIndexList.map
        (definition514ActualComponentNonrootLabelSet target.molecule
          target.previousLabels) := by
  rw [iso.transportedCanonicalOrderedNonrootLabelAllocation_blocks,
    transportedComponentIndexList, List.map_map]
  rfl

/-! ## Covariance of the retained and discarded quotient classes -/

/-- Previous-label membership on the canonical retained restriction is
transported by the canonical restriction isomorphism. -/
theorem canonicalResidualRestriction_previous_mem_map
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (line : (definition514ComponentPart source.molecule
      source.previousLabels none).data.incidence.Line) :
    (definition514ComponentPart target.molecule target.previousLabels none).labels
          (iso.canonicalResidualRestrictionIso.dataIso.incidenceIso.lineEquiv
            line) ∈ target.previousLabels ↔
      (definition514ComponentPart source.molecule source.previousLabels none).labels
          line ∈ source.previousLabels := by
  have hdecoder := iso.componentLineFamilyEquiv_decoder ⟨none, line⟩
  rw [iso.componentLineFamilyEquiv_none line] at hdecoder
  have hsourceLabel := definition514ComponentLineEmbedding_label
    source.molecule source.previousLabels none line
  have htargetLabel := definition514ComponentLineEmbedding_label
    target.molecule target.previousLabels none
      (iso.canonicalResidualRestrictionIso.dataIso.incidenceIso.lineEquiv line)
  rw [← htargetLabel, ← hsourceLabel]
  change
    target.molecule.1.labels
        (definition514ComponentLinesEquiv target.molecule target.previousLabels
          ⟨none,
            iso.canonicalResidualRestrictionIso.dataIso.incidenceIso.lineEquiv
              line⟩) ∈ target.previousLabels ↔
      source.molecule.1.labels
        (definition514ComponentLinesEquiv source.molecule source.previousLabels
          ⟨none, line⟩) ∈ source.previousLabels
  rw [hdecoder]
  exact iso.previous_mem_map
    (definition514ComponentLineEmbedding source.molecule
      source.previousLabels none line)

/-! ### A root-varying marked quotient for the retained component -/

/-- A marked exact-`F` representative whose literal root finset is stored as
part of the object.  This is the sigma carrier required because the retained
root set varies with the component decomposition. -/
structure Definition514AnyRootMarkedExactF
    (parameters : Definition57Parameters) (ell : ℕ) where
  rootLabels : Finset ℕ
  marked : Definition514MarkedExactFAtRoot parameters ell rootLabels

/-- Definition-3.3 relabeling of root-varying marked representatives.  Root
finset equality is not postulated: it follows from `moleculeIso`, while the
literal previous-label marking is transported linewise. -/
structure Definition514AnyRootMarkedExactFIso
    {parameters : Definition57Parameters} {ell : ℕ}
    (source target : Definition514AnyRootMarkedExactF parameters ell) where
  moleculeIso : LabeledMoleculeIso source.marked.molecule.1
    target.marked.molecule.1
  previous_mem_map : ∀ line,
    target.marked.molecule.1.labels
        (moleculeIso.dataIso.incidenceIso.lineEquiv line) ∈
      target.marked.previousLabels ↔
    source.marked.molecule.1.labels line ∈ source.marked.previousLabels

namespace Definition514AnyRootMarkedExactFIso

/-- Identity root-varying marked relabeling. -/
def refl {parameters : Definition57Parameters} {ell : ℕ}
    (source : Definition514AnyRootMarkedExactF parameters ell) :
    Definition514AnyRootMarkedExactFIso source source where
  moleculeIso := LabeledMoleculeIso.refl source.marked.molecule.1
  previous_mem_map _ := Iff.rfl

/-- Inverse root-varying marked relabeling. -/
def symm {parameters : Definition57Parameters} {ell : ℕ}
    {source target : Definition514AnyRootMarkedExactF parameters ell}
    (iso : Definition514AnyRootMarkedExactFIso source target) :
    Definition514AnyRootMarkedExactFIso target source where
  moleculeIso := iso.moleculeIso.symm
  previous_mem_map targetLine := by
    let sourceLine := iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm
      targetLine
    have hmap := iso.previous_mem_map sourceLine
    simpa [LabeledMoleculeIso.symm, MoleculeDataIso.symm,
      RawIncidenceIso.symm, sourceLine] using hmap.symm

/-- Composite root-varying marked relabeling. -/
def trans {parameters : Definition57Parameters} {ell : ℕ}
    {first second third : Definition514AnyRootMarkedExactF parameters ell}
    (left : Definition514AnyRootMarkedExactFIso first second)
    (right : Definition514AnyRootMarkedExactFIso second third) :
    Definition514AnyRootMarkedExactFIso first third where
  moleculeIso := left.moleculeIso.trans right.moleculeIso
  previous_mem_map line := by
    exact (right.previous_mem_map
      (left.moleculeIso.dataIso.incidenceIso.lineEquiv line)).trans
      (left.previous_mem_map line)

/-- The stored literal root finsets agree under every root-varying marked
isomorphism; this is derived from the exact root predicates and root-label
preservation, not added as a relation hypothesis. -/
theorem rootLabels_eq
    {parameters : Definition57Parameters} {ell : ℕ}
    {source target : Definition514AnyRootMarkedExactF parameters ell}
    (iso : Definition514AnyRootMarkedExactFIso source target) :
    source.rootLabels = target.rootLabels := by
  calc
    source.rootLabels =
        source.marked.molecule.1.labels.rootLabelSet
          source.marked.molecule.1.data.layers :=
      (definition57ExactFAtRoot_rootLabelSet_eq source.marked.molecule).symm
    _ = target.marked.molecule.1.labels.rootLabelSet
          target.marked.molecule.1.data.layers :=
      rootLabelSet_eq_of_labeledMoleculeIso iso.moleculeIso
    _ = target.rootLabels :=
      definition57ExactFAtRoot_rootLabelSet_eq target.marked.molecule

end Definition514AnyRootMarkedExactFIso

/-- Equivalence relation on the sigma of all literal retained-root carriers. -/
def Definition514AnyRootMarkedExactFEquivalent
    {parameters : Definition57Parameters} {ell : ℕ}
    (source target : Definition514AnyRootMarkedExactF parameters ell) : Prop :=
  Nonempty (Definition514AnyRootMarkedExactFIso source target)

/-- Setoid for the root-varying retained marked carrier. -/
def definition514AnyRootMarkedExactFSetoid
    (parameters : Definition57Parameters) (ell : ℕ) :
    Setoid (Definition514AnyRootMarkedExactF parameters ell) where
  r := Definition514AnyRootMarkedExactFEquivalent
  iseqv :=
    ⟨fun source => ⟨Definition514AnyRootMarkedExactFIso.refl source⟩,
      fun ⟨iso⟩ => ⟨iso.symm⟩,
      fun ⟨left⟩ ⟨right⟩ => ⟨left.trans right⟩⟩

/-- Representative-independent retained marked quotient when the literal
root finset is itself part of the data. -/
abbrev Definition514AnyRootMarkedExactFClass
    (parameters : Definition57Parameters) (ell : ℕ) :=
  Quotient (definition514AnyRootMarkedExactFSetoid parameters ell)

/-- Quotient constructor for a root-varying marked representative. -/
def definition514AnyRootMarkedExactFClass
    (parameters : Definition57Parameters) (ell : ℕ)
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    Definition514AnyRootMarkedExactFClass parameters ell :=
  Quotient.mk _ representative

/-- Literal root finset read from the root-varying marked quotient. -/
def definition514AnyRootMarkedExactFClassRootLabels
    (parameters : Definition57Parameters) (ell : ℕ) :
    Definition514AnyRootMarkedExactFClass parameters ell → Finset ℕ :=
  Quotient.lift (fun representative => representative.rootLabels) (by
    intro source target equivalent
    obtain ⟨iso⟩ := equivalent
    exact iso.rootLabels_eq)

@[simp]
theorem definition514AnyRootMarkedExactFClassRootLabels_mk
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    definition514AnyRootMarkedExactFClassRootLabels parameters ell
        (definition514AnyRootMarkedExactFClass parameters ell representative) =
      representative.rootLabels :=
  rfl

/-- The canonical retained restriction as a point of the root-varying marked
sigma carrier. -/
def canonicalRetainedAnyRootMarkedExactF
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514AnyRootMarkedExactF parameters ell where
  rootLabels := definition514CanonicalRetainedRootLabels marked
  marked := definition514CanonicalRetainedMarkedExactFAtRoot marked

/-- Marked-isomorphism covariance supplies an explicit isomorphism between the two
root-varying retained marked representatives. -/
def canonicalRetainedAnyRootMarkedExactFIso
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Definition514AnyRootMarkedExactFIso
      (canonicalRetainedAnyRootMarkedExactF source)
      (canonicalRetainedAnyRootMarkedExactF target) where
  moleculeIso := iso.canonicalResidualRestrictionIso
  previous_mem_map := iso.canonicalResidualRestriction_previous_mem_map

/-- The canonical retained marked quotient class is independent of the
chosen ambient marked representative. -/
theorem canonicalRetainedAnyRootMarkedExactFClass_eq
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF source) =
      definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF target) := by
  exact Quotient.sound ⟨canonicalRetainedAnyRootMarkedExactFIso iso⟩

@[simp]
theorem canonicalRetainedAnyRootMarkedExactFClass_rootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514AnyRootMarkedExactFClassRootLabels parameters ell
        (definition514AnyRootMarkedExactFClass parameters ell
          (canonicalRetainedAnyRootMarkedExactF marked)) =
      definition514CanonicalRetainedRootLabels marked :=
  rfl

/-- The retained marked class together with its varying literal root carrier.
This sigma is independent of any fixed choice of retained-root finset. -/
abbrev Definition514CanonicalRetainedMarkedClassSigma
    (parameters : Definition57Parameters) (ell : ℕ) :=
  Σ roots : Finset ℕ,
    Definition514MarkedExactFAtRootClass parameters ell roots

/-- Canonical retained marked class, packaged over its literal root finset. -/
def canonicalRetainedMarkedClassSigmaValue
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514CanonicalRetainedMarkedClassSigma parameters ell :=
  ⟨definition514CanonicalRetainedRootLabels marked,
    definition514CanonicalRetainedMarkedClass marked⟩

/-- The normalized one-root representatives attached to corresponding
discarded roots are Definition-3.3 isomorphic.  The two root-label swaps are
the same permutation because the ambient marked isomorphism preserves the
literal root label. -/
def normalizedSingleComponentIso
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (root : Definition514SingleRoot source.molecule source.previousLabels) :
    LabeledMoleculeIso
      (definition514NormalizedSingleComponent source.molecule
        source.previousLabels root)
      (definition514NormalizedSingleComponent target.molecule
        target.previousLabels (iso.singleRootEquiv root)) where
  dataIso := (iso.singleComponentRestrictionIso root).dataIso
  rootLabel_map line hroot := by
    change
      Equiv.swap
          (target.molecule.1.labels (iso.singleRootEquiv root).1) 1
          ((definition514SingleComponent target.molecule target.previousLabels
            (iso.singleRootEquiv root)).labels
              ((iso.singleComponentRestrictionIso root).dataIso.incidenceIso.lineEquiv
                line)) =
        Equiv.swap (source.molecule.1.labels root.1) 1
          ((definition514SingleComponent source.molecule source.previousLabels
            root).labels line)
    rw [iso.singleRootEquiv_label root]
    exact congrArg (Equiv.swap (source.molecule.1.labels root.1) 1)
      ((iso.singleComponentRestrictionIso root).rootLabel_map line hroot)

/-- Corresponding discarded components determine the same normalized
Definition-5.11 `T` quotient class. -/
theorem canonicalSingleDefinition511TClass_eq
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (root : Definition514SingleRoot source.molecule source.previousLabels) :
    definition514CanonicalSingleDefinition511TClass target
        (iso.singleRootEquiv root) =
      definition514CanonicalSingleDefinition511TClass source root := by
  apply (definition511FClass_eq_iff parameters ell 1
    (definition514NormalizedSingleComponentExactT target.molecule
      target.previousLabels (iso.singleRootEquiv root))
    (definition514NormalizedSingleComponentExactT source.molecule
      source.previousLabels root)).mpr
  exact ⟨(iso.normalizedSingleComponentIso root).symm⟩

/-- The canonical discarded class family indexed by literal root labels,
rather than representative-specific root lines. -/
def canonicalSingleClassByRootLabel
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    {label : ℕ //
      label ∈ definition514CanonicalSingleRootLabelSet marked} →
        Definition511T parameters ell :=
  fun label => definition514CanonicalSingleDefinition511TClass marked
    ((definition514CanonicalSingleRootEquivLabelSet marked).symm label)

/-- Literal-label-indexed discarded class families agree after transporting
their index by the identity-valued root-label equivalence. -/
theorem canonicalSingleClassByRootLabel_natural
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (label : {label : ℕ //
      label ∈ definition514CanonicalSingleRootLabelSet source}) :
    canonicalSingleClassByRootLabel target
        (iso.singleRootLabelEquiv label) =
      canonicalSingleClassByRootLabel source label := by
  let sourceRoot :=
    (definition514CanonicalSingleRootEquivLabelSet source).symm label
  have hroot :
      (definition514CanonicalSingleRootEquivLabelSet target).symm
          (iso.singleRootLabelEquiv label) =
        iso.singleRootEquiv sourceRoot := by
    apply (definition514CanonicalSingleRootEquivLabelSet target).injective
    rw [Equiv.apply_symm_apply]
    have hsquare := congrArg (fun equiv => equiv sourceRoot)
      iso.singleRootEquiv_trans_labelEquiv
    simpa [sourceRoot] using hsquare.symm
  unfold canonicalSingleClassByRootLabel
  rw [hroot]
  exact iso.canonicalSingleDefinition511TClass_eq sourceRoot

/-- The discarded literal root labels are exactly the complement of the
retained roots inside the fixed ambient root set `Q`. -/
theorem canonicalSingleRootLabelSet_eq_sdiff
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514CanonicalSingleRootLabelSet marked =
      Q \ definition514CanonicalRetainedRootLabels marked := by
  ext label
  constructor
  · intro hsingle
    have hq : label ∈ Q := by
      rw [← definition514CanonicalRetainedRootLabels_union_singleRootLabels
        marked]
      exact Finset.mem_union_right _ hsingle
    have hnotRetained :
        label ∉ definition514CanonicalRetainedRootLabels marked := by
      intro hretained
      exact (Finset.disjoint_left.mp
        (definition514CanonicalRetainedRootLabels_disjoint_singleRootLabels
          marked)) hretained hsingle
    exact Finset.mem_sdiff.mpr ⟨hq, hnotRetained⟩
  · intro hlabel
    have hq := (Finset.mem_sdiff.mp hlabel).1
    have hunion : label ∈
        definition514CanonicalRetainedRootLabels marked ∪
          definition514CanonicalSingleRootLabelSet marked := by
      rw [definition514CanonicalRetainedRootLabels_union_singleRootLabels]
      exact hq
    rcases Finset.mem_union.mp hunion with hretained | hsingle
    · exact False.elim ((Finset.mem_sdiff.mp hlabel).2 hretained)
    · exact hsingle

/-- The number of retained roots used by the normalized retained-class carrier is
invariant under marked isomorphism. -/
theorem equation569RetainedRootCount_eq
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    definition514Equation569RetainedRootCount source.molecule
        source.previousLabels =
      definition514Equation569RetainedRootCount target.molecule
        target.previousLabels := by
  exact congrArg Finset.card iso.canonicalRetainedRootLabels_eq

/-- Exact equivalence between the two normalized previous-label carriers
appearing in the retained eligibility predicates.  The middle map is the
actual marked-line transport; the outer maps are the explicit retained-root
normalizations. -/
noncomputable def equation569NormalizedPreviousLabelEquiv
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    {label : ℕ // label ∈
      definition514Equation569NormalizedPreviousLabels source.molecule
        source.previousLabels} ≃
      {label : ℕ // label ∈
        definition514Equation569NormalizedPreviousLabels target.molecule
          target.previousLabels} :=
  (definition514Equation569NormalizedPreviousLabelEquiv source.molecule
      source.previousLabels).symm |>.trans
    (iso.previousLabelEquiv.trans
      (definition514Equation569NormalizedPreviousLabelEquiv target.molecule
        target.previousLabels))

/-- Both ends of a marked relabeling carry the exact retained-class
eligibility.  Their previous-label carriers are related by
`equation569NormalizedPreviousLabelEquiv`, rather than identified by
cardinality. -/
theorem canonicalNormalizedRetainedClass_eligible_both
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (_iso : Definition514MarkedExactFAtRootIso source target) :
    Definition514Equation569RetainedClassEligible parameters ell
        (definition514Equation569RetainedRootCount source.molecule
          source.previousLabels)
        (definition514Equation569NormalizedPreviousLabels source.molecule
          source.previousLabels)
        (definition514Equation569NormalizedRetainedClass source.molecule
          source.previousLabels) ∧
      Definition514Equation569RetainedClassEligible parameters ell
        (definition514Equation569RetainedRootCount target.molecule
          target.previousLabels)
        (definition514Equation569NormalizedPreviousLabels target.molecule
          target.previousLabels)
        (definition514Equation569NormalizedRetainedClass target.molecule
          target.previousLabels) := by
  exact
    ⟨definition514Equation569NormalizedRetainedClass_eligible
        source.molecule source.previousLabels source.previousLabels_subset,
      definition514Equation569NormalizedRetainedClass_eligible
        target.molecule target.previousLabels target.previousLabels_subset⟩

/-- The discarded-class family, extended to the fixed literal `Nat` root
domain.  Invalid root labels carry `none`; valid labels carry the actual
normalized Definition-5.11 `T` class. -/
def canonicalSingleClassAtRootLabel
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (label : ℕ) : Option (Definition511T parameters ell) :=
  if hlabel : label ∈ definition514CanonicalSingleRootLabelSet marked then
    some (canonicalSingleClassByRootLabel marked ⟨label, hlabel⟩)
  else
    none

/-- The fixed-domain discarded-class family is pointwise invariant under a
marked isomorphism. -/
theorem canonicalSingleClassAtRootLabel_natural
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (label : ℕ) :
    canonicalSingleClassAtRootLabel target label =
      canonicalSingleClassAtRootLabel source label := by
  have hsets := iso.canonicalSingleRootLabelSet_eq
  by_cases hsource :
      label ∈ definition514CanonicalSingleRootLabelSet source
  · have htarget :
        label ∈ definition514CanonicalSingleRootLabelSet target := by
      rw [← hsets]
      exact hsource
    simp only [canonicalSingleClassAtRootLabel, dite_eq_left hsource,
      dite_eq_left htarget, Option.some.injEq]
    have hlabelEq :
        iso.singleRootLabelEquiv
            (⟨label, hsource⟩ : {label : ℕ //
              label ∈ definition514CanonicalSingleRootLabelSet source}) =
          (⟨label, htarget⟩ : {label : ℕ //
            label ∈ definition514CanonicalSingleRootLabelSet target}) :=
      Subtype.ext rfl
    rw [← hlabelEq]
    exact iso.canonicalSingleClassByRootLabel_natural
      (⟨label, hsource⟩ : {label : ℕ //
        label ∈ definition514CanonicalSingleRootLabelSet source})
  · have htarget :
        label ∉ definition514CanonicalSingleRootLabelSet target := by
      intro h
      apply hsource
      rw [hsets]
      exact h
    simp [canonicalSingleClassAtRootLabel, hsource, htarget]

/-- Function-level covariance on the fixed literal root-label domain. -/
theorem canonicalSingleClassAtRootLabel_eq
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    canonicalSingleClassAtRootLabel target =
      canonicalSingleClassAtRootLabel source := by
  funext label
  exact iso.canonicalSingleClassAtRootLabel_natural label

/-! ## Representative-independent projections from the ambient marked class -/

/-- Retained literal root set descended to the ambient marked quotient. -/
def definition514MarkedClassRetainedRootLabels
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514MarkedExactFAtRootClass parameters ell Q → Finset ℕ :=
  Quotient.lift definition514CanonicalRetainedRootLabels (by
    intro source target equivalent
    obtain ⟨iso⟩ := equivalent
    exact iso.canonicalRetainedRootLabels_eq)

/-- The root-varying retained marked class descended to the ambient marked
quotient. -/
def definition514MarkedClassRetainedClass
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514MarkedExactFAtRootClass parameters ell Q →
      Definition514AnyRootMarkedExactFClass parameters ell :=
  Quotient.lift
    (fun marked => definition514AnyRootMarkedExactFClass parameters ell
      (canonicalRetainedAnyRootMarkedExactF marked))
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      exact iso.canonicalRetainedAnyRootMarkedExactFClass_eq)

/-- The complete discarded `T`-class family descended on the fixed literal
root-label domain. -/
def definition514MarkedClassSingleClassFamily
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514MarkedExactFAtRootClass parameters ell Q →
      (ℕ → Option (Definition511T parameters ell)) :=
  Quotient.lift canonicalSingleClassAtRootLabel (by
    intro source target equivalent
    obtain ⟨iso⟩ := equivalent
    exact iso.canonicalSingleClassAtRootLabel_eq.symm)

@[simp]
theorem definition514MarkedClassRetainedRootLabels_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514MarkedClassRetainedRootLabels parameters ell Q
        (definition514MarkedExactFAtRootClass parameters ell Q marked) =
      definition514CanonicalRetainedRootLabels marked :=
  rfl

@[simp]
theorem definition514MarkedClassRetainedClass_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514MarkedClassRetainedClass parameters ell Q
        (definition514MarkedExactFAtRootClass parameters ell Q marked) =
      definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF marked) :=
  rfl

@[simp]
theorem definition514MarkedClassSingleClassFamily_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514MarkedClassSingleClassFamily parameters ell Q
        (definition514MarkedExactFAtRootClass parameters ell Q marked) =
      canonicalSingleClassAtRootLabel marked :=
  rfl

/-! ## Minimal quotient carrier for the whole canonical forward family -/

/-- A displayed canonical forward component family.  Its representative-level
component data, literal ordered allocation and blocks, and eligibility data are
the canonical accessors below; no arbitrary incoherent fields are admitted. -/
structure Definition514CanonicalForwardComponentFamilyRepresentative
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) where
  marked : Definition514MarkedExactFAtRoot parameters ell Q

namespace Definition514CanonicalForwardComponentFamilyRepresentative

/-- Forward component data of a displayed family. -/
def componentData
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (family : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q) :
    Definition514CanonicalMarkedRepresentativeComponentData family.marked :=
  definition514CanonicalMarkedRepresentativeComponentData family.marked

/-- The genuine recursive ordered allocation carried by a displayed family. -/
def allocation
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (family : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q) :=
  (family.componentData).allocation

/-- The literal ordered block list exposed by that allocation. -/
def allocationBlocks
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (family : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q) : List (Finset ℕ) :=
  family.allocation.blocks

/-- Retained-eligibility and actual-class-fiber adapter of a displayed
family. -/
def eligibilityData
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (family : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q) :
    Definition514CanonicalMarkedEquation569EligibilityData family.marked :=
  definition514CanonicalMarkedEquation569EligibilityData family.marked

end Definition514CanonicalForwardComponentFamilyRepresentative

/-- Exact covariance witness between displayed forward component families. -/
structure Definition514CanonicalForwardComponentFamilyIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (source target : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q) where
  markedIso : Definition514MarkedExactFAtRootIso source.marked target.marked

namespace Definition514CanonicalForwardComponentFamilyIso

def refl {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (source : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q) :
    Definition514CanonicalForwardComponentFamilyIso source source :=
  ⟨Definition514MarkedExactFAtRootIso.refl source.marked⟩

def symm {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q}
    (iso : Definition514CanonicalForwardComponentFamilyIso source target) :
    Definition514CanonicalForwardComponentFamilyIso target source :=
  ⟨iso.markedIso.symm⟩

def trans {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {first second third :
      Definition514CanonicalForwardComponentFamilyRepresentative
        parameters ell Q}
    (left : Definition514CanonicalForwardComponentFamilyIso first second)
    (right : Definition514CanonicalForwardComponentFamilyIso second third) :
    Definition514CanonicalForwardComponentFamilyIso first third :=
  ⟨left.markedIso.trans right.markedIso⟩

/-- Exact fiberwise block transport carried by a family isomorphism. -/
def blockEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q}
    (iso : Definition514CanonicalForwardComponentFamilyIso source target)
    (part : Option (Definition514SingleRoot source.marked.molecule
      source.marked.previousLabels)) :=
  iso.markedIso.actualComponentNonrootLabelEquiv part

end Definition514CanonicalForwardComponentFamilyIso

/-- Relation identifying exactly the canonical forward families related by
a simultaneous marked relabeling. -/
def Definition514CanonicalForwardComponentFamilyEquivalent
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (source target : Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q) : Prop :=
  Nonempty (Definition514CanonicalForwardComponentFamilyIso source target)

/-- Setoid for the canonical forward RHS family. -/
def definition514CanonicalForwardComponentFamilySetoid
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Setoid (Definition514CanonicalForwardComponentFamilyRepresentative
      parameters ell Q) where
  r := Definition514CanonicalForwardComponentFamilyEquivalent
  iseqv :=
    ⟨fun source => ⟨Definition514CanonicalForwardComponentFamilyIso.refl
        source⟩,
      fun ⟨iso⟩ => ⟨iso.symm⟩,
      fun ⟨left⟩ ⟨right⟩ => ⟨left.trans right⟩⟩

/-- Representative-independent quotient carrier for the complete canonical
forward RHS family.  It includes the actual literal allocation through each
displayed representative but asserts no inverse ambient assembly. -/
abbrev Definition514CanonicalForwardComponentFamilyClass
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :=
  Quotient (definition514CanonicalForwardComponentFamilySetoid
    parameters ell Q)

/-- Canonical forward family class attached to one displayed marked ambient
representative. -/
def definition514CanonicalForwardComponentFamilyClass
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514CanonicalForwardComponentFamilyClass parameters ell Q :=
  Quotient.mk _ ⟨marked⟩

/-- The complete canonical forward RHS family descends through the marked
quotient relation. -/
theorem definition514CanonicalForwardComponentFamilyClass_eq_of_iso
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    definition514CanonicalForwardComponentFamilyClass parameters ell Q source =
      definition514CanonicalForwardComponentFamilyClass parameters ell Q
        target := by
  exact Quotient.sound ⟨⟨iso⟩⟩

/-- Canonical forward descent from the ambient marked class to the
representative-independent canonical forward-component-family quotient.  This is a forward map only;
it is not an assembly map from independently selected component classes. -/
def definition514CanonicalForwardComponentFamilyClassOfMarkedClass
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514MarkedExactFAtRootClass parameters ell Q →
      Definition514CanonicalForwardComponentFamilyClass parameters ell Q :=
  Quotient.lift
    (definition514CanonicalForwardComponentFamilyClass parameters ell Q)
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      exact definition514CanonicalForwardComponentFamilyClass_eq_of_iso iso)

@[simp]
theorem definition514CanonicalForwardComponentFamilyClassOfMarkedClass_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514CanonicalForwardComponentFamilyClassOfMarkedClass
        parameters ell Q
        (definition514MarkedExactFAtRootClass parameters ell Q marked) =
      definition514CanonicalForwardComponentFamilyClass parameters ell Q
        marked :=
  rfl

/-- Fixed-codomain quotient summary of the canonical Definition-5.14 forward
decomposition.  The retained marked class and discarded `T` family are
honest quotient values; `componentFamilyClass` retains the literal ordered
allocation and partition modulo the explicit carrier transports above.  The
coherence witness prevents these four projections from being chosen from
unrelated ambient classes: every inhabitant lies in the image of one ambient
marked quotient class. -/
structure Definition514CanonicalForwardRHSClassData
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) where
  retainedRootLabels : Finset ℕ
  retainedClass : Definition514AnyRootMarkedExactFClass parameters ell
  singleClasses : ℕ → Option (Definition511T parameters ell)
  componentFamilyClass :
    Definition514CanonicalForwardComponentFamilyClass parameters ell Q
  coherent : ∃ ambientClass :
      Definition514MarkedExactFAtRootClass parameters ell Q,
    retainedRootLabels =
        definition514MarkedClassRetainedRootLabels parameters ell Q
          ambientClass ∧
      retainedClass =
        definition514MarkedClassRetainedClass parameters ell Q ambientClass ∧
      singleClasses =
        definition514MarkedClassSingleClassFamily parameters ell Q
          ambientClass ∧
      componentFamilyClass =
        definition514CanonicalForwardComponentFamilyClassOfMarkedClass
          parameters ell Q ambientClass

/-- The representative-independent RHS summary obtained from an ambient
marked quotient class. -/
def definition514CanonicalForwardRHSClassData
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ)
    (ambientClass : Definition514MarkedExactFAtRootClass parameters ell Q) :
    Definition514CanonicalForwardRHSClassData parameters ell Q where
  retainedRootLabels :=
    definition514MarkedClassRetainedRootLabels parameters ell Q ambientClass
  retainedClass :=
    definition514MarkedClassRetainedClass parameters ell Q ambientClass
  singleClasses :=
    definition514MarkedClassSingleClassFamily parameters ell Q ambientClass
  componentFamilyClass :=
    definition514CanonicalForwardComponentFamilyClassOfMarkedClass
      parameters ell Q ambientClass
  coherent := ⟨ambientClass, rfl, rfl, rfl, rfl⟩

@[simp]
theorem definition514CanonicalForwardRHSClassData_mk_retainedRootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalForwardRHSClassData parameters ell Q
      (definition514MarkedExactFAtRootClass parameters ell Q marked)
      ).retainedRootLabels =
        definition514CanonicalRetainedRootLabels marked :=
  rfl

@[simp]
theorem definition514CanonicalForwardRHSClassData_mk_retainedClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalForwardRHSClassData parameters ell Q
      (definition514MarkedExactFAtRootClass parameters ell Q marked)
      ).retainedClass =
        definition514AnyRootMarkedExactFClass parameters ell
          (canonicalRetainedAnyRootMarkedExactF marked) :=
  rfl

@[simp]
theorem definition514CanonicalForwardRHSClassData_mk_singleClasses
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalForwardRHSClassData parameters ell Q
      (definition514MarkedExactFAtRootClass parameters ell Q marked)
      ).singleClasses = canonicalSingleClassAtRootLabel marked :=
  rfl

@[simp]
theorem definition514CanonicalForwardRHSClassData_mk_componentFamilyClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalForwardRHSClassData parameters ell Q
      (definition514MarkedExactFAtRootClass parameters ell Q marked)
      ).componentFamilyClass =
        definition514CanonicalForwardComponentFamilyClass parameters ell Q
          marked :=
  rfl

end Definition514MarkedExactFAtRootIso

end

end Boltzmann.HardSphere
