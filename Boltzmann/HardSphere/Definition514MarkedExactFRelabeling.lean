module

public import Boltzmann.HardSphere.Definition514CanonicalComponentDecomposition
public import Boltzmann.Molecule.ComponentRestrictionNaturality

/-!
# Marked exact-F relabeling for equation (5.61)

Equation (5.61) sums over an exact Definition-5.7 molecule together with a
literal previously used label set `Hprev ⊆ p(M)`.  Definition 3.3 permits
nonroot labels to change, so this marking does not descend through the
unmarked molecule quotient.  This file supplies the first quotient-ready
layer: the molecule and its literal marking are transported simultaneously.

The results below derive, rather than assume, covariance of the canonical
Definition-5.14 residual components and the discarded single-root index set.
They do not assert covariance of the canonically named component restrictions
or the equation-(5.61) sum reindexing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

/-- An exact regular Definition-5.7 representative marked by the literal
previous label set appearing in equation (5.61).  The subset condition is
exactly `Hprev ⊆ p(M)`, since `labelSet` is the particle-line label image. -/
structure Definition514MarkedExactFAtRoot
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) where
  molecule : Definition57ExactFAtRoot parameters ell Q
  previousLabels : Finset ℕ
  previousLabels_subset : previousLabels ⊆ molecule.1.labels.labelSet

/-- Simultaneous relabeling of a marked exact-F object.  The underlying
Definition-3.3 isomorphism may rename nonroot labels, while this extra law
transports membership in the literal previous-label set along the same line
equivalence. -/
structure Definition514MarkedExactFAtRootIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (source target : Definition514MarkedExactFAtRoot parameters ell Q) where
  moleculeIso : LabeledMoleculeIso source.molecule.1 target.molecule.1
  previous_mem_map : ∀ line,
    target.molecule.1.labels
        (moleculeIso.dataIso.incidenceIso.lineEquiv line) ∈
      target.previousLabels ↔
    source.molecule.1.labels line ∈ source.previousLabels

namespace Definition514MarkedExactFAtRootIso

/-- Identity simultaneous relabeling. -/
def refl {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (source : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedExactFAtRootIso source source where
  moleculeIso := LabeledMoleculeIso.refl source.molecule.1
  previous_mem_map _ := Iff.rfl

/-- Inverse simultaneous relabeling. -/
def symm {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Definition514MarkedExactFAtRootIso target source where
  moleculeIso := iso.moleculeIso.symm
  previous_mem_map targetLine := by
    let sourceLine := iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm targetLine
    have hmap := iso.previous_mem_map sourceLine
    simpa [LabeledMoleculeIso.symm, MoleculeDataIso.symm,
      RawIncidenceIso.symm, sourceLine] using hmap.symm

/-- Composite simultaneous relabeling. -/
def trans {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {first second third : Definition514MarkedExactFAtRoot parameters ell Q}
    (left : Definition514MarkedExactFAtRootIso first second)
    (right : Definition514MarkedExactFAtRootIso second third) :
    Definition514MarkedExactFAtRootIso first third where
  moleculeIso := left.moleculeIso.trans right.moleculeIso
  previous_mem_map line := by
    exact (right.previous_mem_map
      (left.moleculeIso.dataIso.incidenceIso.lineEquiv line)).trans
        (left.previous_mem_map line)

end Definition514MarkedExactFAtRootIso

/-- Equivalence relation on marked exact-F representatives. -/
def Definition514MarkedExactFAtRootEquivalent
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (source target : Definition514MarkedExactFAtRoot parameters ell Q) : Prop :=
  Nonempty (Definition514MarkedExactFAtRootIso source target)

/-- Setoid whose classes retain the literal previous-label marking while
allowing all Definition-3.3 carrier renamings. -/
def definition514MarkedExactFAtRootSetoid
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Setoid (Definition514MarkedExactFAtRoot parameters ell Q) where
  r := Definition514MarkedExactFAtRootEquivalent
  iseqv :=
    ⟨fun source => ⟨Definition514MarkedExactFAtRootIso.refl source⟩,
      fun ⟨iso⟩ => ⟨iso.symm⟩,
      fun ⟨left⟩ ⟨right⟩ => ⟨left.trans right⟩⟩

/-- Quotient of exact-F molecules with their previous-label marking
transported simultaneously. -/
abbrev Definition514MarkedExactFAtRootClass
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :=
  Quotient (definition514MarkedExactFAtRootSetoid parameters ell Q)

/-- Class constructor for a marked exact-F representative. -/
def definition514MarkedExactFAtRootClass
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedExactFAtRootClass parameters ell Q :=
  Quotient.mk _ marked

/-- Equality of marked classes is exactly existence of an explicit
simultaneous marked relabeling. -/
theorem definition514MarkedExactFAtRootClass_eq_iff
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ)
    (first second : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514MarkedExactFAtRootClass parameters ell Q first =
        definition514MarkedExactFAtRootClass parameters ell Q second ↔
      Definition514MarkedExactFAtRootEquivalent first second := by
  exact Quotient.eq_iff_equiv

namespace Definition514MarkedExactFAtRootIso

/-- Exact transport of complete-component identities induced by the
underlying molecule-data isomorphism. -/
def componentEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Equiv (Definition57ExactComponent source.molecule.1)
      (Definition57ExactComponent target.molecule.1) :=
  iso.moleculeIso.dataIso.incidenceIso.moleculeComponentEquiv

/-- The exact complete-component owner of a line commutes with simultaneous
marked relabeling. -/
@[simp] theorem componentEquiv_componentOfLine
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (line : source.molecule.1.data.incidence.Line) :
    iso.componentEquiv
        (definition57ExactComponentOfLine source.molecule.1 line) =
      definition57ExactComponentOfLine target.molecule.1
        (iso.moleculeIso.dataIso.incidenceIso.lineEquiv line) := by
  let raw := iso.moleculeIso.dataIso.incidenceIso
  have hEnds : raw.lineEndWellFormed
      source.molecule.1.wellFormed.lineEndWellFormed =
      target.molecule.1.wellFormed.lineEndWellFormed := Subsingleton.elim _ _
  have hmap := raw.moleculeComponentEquiv_componentOfLine
    source.molecule.1.wellFormed.lineEndWellFormed line
  rw [hEnds] at hmap
  exact hmap

/-- The component transport carried by the inverse marked isomorphism is the
inverse of the forward component transport. -/
@[simp] theorem symm_componentEquiv_apply
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (component : Definition57ExactComponent source.molecule.1) :
    iso.symm.componentEquiv (iso.componentEquiv component) = component := by
  change (iso.componentEquiv).symm (iso.componentEquiv component) = component
  exact (iso.componentEquiv).symm_apply_apply component

/-- A discarded canonical component stays discarded under simultaneous
relabeling of the molecule and its literal previous-label marking. -/
private theorem canonicalResidual_not_mem_map
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (component : Definition57ExactComponent source.molecule.1)
    (hdiscarded : component ∉ definition514CanonicalResidualComponents
      source.molecule.1 source.previousLabels) :
    iso.componentEquiv component ∉ definition514CanonicalResidualComponents
      target.molecule.1 target.previousLabels := by
  obtain ⟨hnoPrevious, root, hroot, hrootUnique⟩ :=
    (definition514CanonicalResidual_discarded_iff_single
      source.molecule source.previousLabels component).mp hdiscarded
  apply (definition514CanonicalResidual_discarded_iff_single
    target.molecule target.previousLabels (iso.componentEquiv component)).mpr
  constructor
  · intro targetLine htargetOwner htargetPrevious
    let sourceLine :=
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm targetLine
    have hlineMap :
        iso.moleculeIso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
    have hmappedOwner :
        iso.componentEquiv
            (definition57ExactComponentOfLine source.molecule.1 sourceLine) =
          iso.componentEquiv component := by
      rw [iso.componentEquiv_componentOfLine]
      simpa [hlineMap] using htargetOwner
    have hsourceOwner :
        definition57ExactComponentOfLine source.molecule.1 sourceLine =
          component :=
      iso.componentEquiv.injective hmappedOwner
    have htargetPrevious' :
        target.molecule.1.labels
            (iso.moleculeIso.dataIso.incidenceIso.lineEquiv sourceLine) ∈
          target.previousLabels := by
      simpa [hlineMap] using htargetPrevious
    exact hnoPrevious sourceLine hsourceOwner
      ((iso.previous_mem_map sourceLine).mp htargetPrevious')
  · let targetRoot :=
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv root
    refine ⟨targetRoot, ⟨?_, ?_⟩, ?_⟩
    · exact (iso.moleculeIso.dataIso.isRootLine_iff root).mpr hroot.1
    · rw [← iso.componentEquiv_componentOfLine, hroot.2]
    · intro other hother
      let sourceOther :=
        iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm other
      have hotherMap :
          iso.moleculeIso.dataIso.incidenceIso.lineEquiv sourceOther = other :=
        iso.moleculeIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply other
      have hsourceRoot : source.molecule.1.data.layers.IsRootLine sourceOther :=
        (iso.moleculeIso.dataIso.isRootLine_iff sourceOther).mp (by
          simpa [hotherMap] using hother.1)
      have hmappedOwner :
          iso.componentEquiv
              (definition57ExactComponentOfLine source.molecule.1 sourceOther) =
            iso.componentEquiv component := by
        rw [iso.componentEquiv_componentOfLine]
        simpa [hotherMap] using hother.2
      have hsourceOwner :
          definition57ExactComponentOfLine source.molecule.1 sourceOther =
            component :=
        iso.componentEquiv.injective hmappedOwner
      have hsourceEq : sourceOther = root :=
        hrootUnique sourceOther ⟨hsourceRoot, hsourceOwner⟩
      exact hotherMap.symm.trans (congrArg
        iso.moleculeIso.dataIso.incidenceIso.lineEquiv hsourceEq)

/-- Membership in the canonical residual component carrier is invariant under
simultaneous relabeling of the molecule and `Hprev`. -/
theorem canonicalResidualComponent_mem_iff
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (component : Definition57ExactComponent source.molecule.1) :
    iso.componentEquiv component ∈ definition514CanonicalResidualComponents
        target.molecule.1 target.previousLabels ↔
      component ∈ definition514CanonicalResidualComponents
        source.molecule.1 source.previousLabels := by
  constructor
  · intro htarget
    by_contra hsource
    exact (canonicalResidual_not_mem_map iso component hsource) htarget
  · intro hsource
    by_contra htarget
    have hpulled := canonicalResidual_not_mem_map iso.symm
      (iso.componentEquiv component) htarget
    apply hpulled
    simpa using hsource

/-- The whole residual-component finset is the exact image under component
transport.  Thus the selection is independent of carrier names once the
literal previous-label marking is transported with them. -/
theorem canonicalResidualComponents_map
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    (definition514CanonicalResidualComponents source.molecule.1
      source.previousLabels).map iso.componentEquiv.toEmbedding =
    definition514CanonicalResidualComponents target.molecule.1
      target.previousLabels := by
  ext targetComponent
  constructor
  · intro hmapped
    obtain ⟨sourceComponent, hsource, rfl⟩ := Finset.mem_map.mp hmapped
    exact (iso.canonicalResidualComponent_mem_iff sourceComponent).mpr hsource
  · intro htarget
    let sourceComponent := iso.componentEquiv.symm targetComponent
    have hsource : sourceComponent ∈
        definition514CanonicalResidualComponents source.molecule.1
          source.previousLabels := by
      apply (iso.canonicalResidualComponent_mem_iff sourceComponent).mp
      simpa [sourceComponent] using htarget
    exact Finset.mem_map.mpr ⟨sourceComponent, hsource, by
      simp [sourceComponent]⟩

/-- Forward map on discarded single roots induced by a simultaneous marked
relabeling. -/
def singleRootMap
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Definition514SingleRoot source.molecule source.previousLabels →
      Definition514SingleRoot target.molecule target.previousLabels :=
  fun root => ⟨iso.moleculeIso.dataIso.incidenceIso.lineEquiv root.1,
    (iso.moleculeIso.dataIso.isRootLine_iff root.1).mpr root.2.1, by
      intro htarget
      apply root.2.2
      apply (iso.canonicalResidualComponent_mem_iff
        (definition57ExactComponentOfLine source.molecule.1 root.1)).mp
      rw [iso.componentEquiv_componentOfLine]
      exact htarget⟩

/-- The discarded single-root index carrier is invariant under simultaneous
relabeling of the exact-F molecule and its literal previous-label marking. -/
def singleRootEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Equiv (Definition514SingleRoot source.molecule source.previousLabels)
      (Definition514SingleRoot target.molecule target.previousLabels) where
  toFun := iso.singleRootMap
  invFun := iso.symm.singleRootMap
  left_inv root := by
    apply Subtype.ext
    change iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm
      (iso.moleculeIso.dataIso.incidenceIso.lineEquiv root.1) = root.1
    exact iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm_apply_apply root.1
  right_inv root := by
    apply Subtype.ext
    change iso.moleculeIso.dataIso.incidenceIso.lineEquiv
      (iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm root.1) = root.1
    exact iso.moleculeIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply root.1

@[simp] theorem singleRootEquiv_apply
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (root : Definition514SingleRoot source.molecule source.previousLabels) :
    (iso.singleRootEquiv root).1 =
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv root.1 :=
  rfl

/-! ## Covariance of the canonically restricted component molecules -/

/-- Auxiliary target carrying the source physical labels through the data
isomorphism.  This lets the existing physical restriction-naturality theorem
transport the canonical carrier names before root-only label preservation is
used to compare with the actual target. -/
private abbrev alignedTarget
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    LabeledMolecule where
  data := target.molecule.1.data
  wellFormed := target.molecule.1.wellFormed
  labels := iso.moleculeIso.dataIso.transportLabeling source.molecule.1.labels

/-- The source is physically isomorphic to the auxiliary aligned target. -/
private def alignedPhysicalIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    PhysicalLabeledMoleculeIso source.molecule.1 (alignedTarget iso) where
  dataIso := iso.moleculeIso.dataIso
  label_map line :=
    iso.moleculeIso.dataIso.transportLabeling_apply_map
      source.molecule.1.labels line

/-- After canonical restriction, the aligned target and the actual target
are Definition-3.3 isomorphic: their data are identical and their inherited
labels agree on every restricted root line. -/
private def alignedRestrictionToTargetIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (components : Finset target.molecule.1.data.incidence.MoleculeComponent) :
    LabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule
        (alignedTarget iso) components)
      (canonicalComponentRestrictionLabeledMolecule
        target.molecule.1 components) where
  dataIso := MoleculeDataIso.refl _
  rootLabel_map line hroot := by
    let retained :=
      (componentRestrictionLineNaming target.molecule.1.data
        target.molecule.1.wellFormed components).symm line
    have hname :
        componentRestrictionLineNaming target.molecule.1.data
          target.molecule.1.wellFormed components retained = line :=
      (componentRestrictionLineNaming target.molecule.1.data
        target.molecule.1.wellFormed components).apply_symm_apply line
    have htargetRoot :
        target.molecule.1.data.layers.IsRootLine retained.1 := by
      unfold LayerData.IsRootLine at hroot ⊢
      rw [← hname] at hroot
      apply FinishLayer.exactCode_injective
      have hcode := congrArg FinishLayer.exactCode hroot
      simp only [finishLayer_naming, FinishLayer.exactCode_rootSentinel] at hcode
      change FinishLayer.exactCode
        (target.molecule.1.data.layers.finishLayer retained.1) = none
      exact hcode
    let sourceLine :=
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm retained.1
    have hline :
        iso.moleculeIso.dataIso.incidenceIso.lineEquiv sourceLine = retained.1 :=
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply retained.1
    have hsourceRoot : source.molecule.1.data.layers.IsRootLine sourceLine :=
      (iso.moleculeIso.dataIso.isRootLine_iff sourceLine).mp (by
        simpa [hline] using htargetRoot)
    have hlabels := iso.moleculeIso.rootLabel_map sourceLine hsourceRoot
    change componentRestrictionLabeling target.molecule.1 components line =
      componentRestrictionLabeling (alignedTarget iso) components line
    rw [← hname, componentRestrictionLabeling_naming,
      componentRestrictionLabeling_naming]
    change target.molecule.1.labels retained.1 =
      iso.moleculeIso.dataIso.transportLabeling
        source.molecule.1.labels retained.1
    rw [← hline]
    simpa using hlabels

/-- Canonical restriction is covariant under marked Definition-3.3
relabeling whenever the target component finset is the exact transported
image.  Nonroot label preservation is not assumed: it is handled through the
aligned-label intermediate, while root preservation is discharged from the
stored Definition-3.3 law. -/
def canonicalRestrictionIsoOfMapEq
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceComponents :
      Finset source.molecule.1.data.incidence.MoleculeComponent)
    (targetComponents :
      Finset target.molecule.1.data.incidence.MoleculeComponent)
    (hcomponents : sourceComponents.map iso.componentEquiv.toEmbedding =
      targetComponents) :
    LabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule
        source.molecule.1 sourceComponents)
      (canonicalComponentRestrictionLabeledMolecule
        target.molecule.1 targetComponents) := by
  let physical := alignedPhysicalIso iso
  have hphysical :
      sourceComponents.map physical.exactComponentEquiv.toEmbedding =
        targetComponents := hcomponents
  let first := physical.canonicalComponentRestrictionPhysicalIsoOfMapEq
    sourceComponents targetComponents hphysical
  exact first.toLabeledMoleculeIso.trans
    (alignedRestrictionToTargetIso iso targetComponents)

/-- The canonical residual restriction itself is covariant under marked
relabeling. -/
def canonicalResidualRestrictionIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    LabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule source.molecule.1
        (definition514CanonicalResidualComponents source.molecule.1
          source.previousLabels))
      (canonicalComponentRestrictionLabeledMolecule target.molecule.1
        (definition514CanonicalResidualComponents target.molecule.1
          target.previousLabels)) :=
  iso.canonicalRestrictionIsoOfMapEq _ _
    iso.canonicalResidualComponents_map

/-- A discarded component restriction indexed by a single root is covariant
under the corresponding transported single-root index. -/
def singleComponentRestrictionIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (root : Definition514SingleRoot source.molecule source.previousLabels) :
    LabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule source.molecule.1
        {definition57ExactComponentOfLine source.molecule.1 root.1})
      (canonicalComponentRestrictionLabeledMolecule target.molecule.1
        {definition57ExactComponentOfLine target.molecule.1
          (iso.singleRootEquiv root).1}) := by
  apply iso.canonicalRestrictionIsoOfMapEq
  simp only [Finset.map_singleton]
  change
    {iso.componentEquiv
      (definition57ExactComponentOfLine source.molecule.1 root.1)} =
    {definition57ExactComponentOfLine target.molecule.1
      (iso.singleRootEquiv root).1}
  rw [iso.componentEquiv_componentOfLine]
  rfl

/-- Every actual Definition-5.14 decomposition part commutes with marked
relabeling.  `none` is the residual restriction and `some root` is the
single-root component restriction. -/
def componentPartIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (part : Option
      (Definition514SingleRoot source.molecule source.previousLabels)) :
    LabeledMoleculeIso
      (definition514ComponentPart source.molecule source.previousLabels part)
      (definition514ComponentPart target.molecule target.previousLabels
        (part.map iso.singleRootEquiv)) := by
  cases part with
  | none => exact iso.canonicalResidualRestrictionIso
  | some root => exact iso.singleComponentRestrictionIso root

/-- Exact equivalence of the entire dependent family of component-line
carriers in the Definition-5.14 decomposition.  The base equivalence fixes
the residual index and transports every single-root index. -/
def componentLineFamilyEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Equiv
      (Σ part : Option
          (Definition514SingleRoot source.molecule source.previousLabels),
        (definition514ComponentPart source.molecule source.previousLabels
          part).data.incidence.Line)
      (Σ part : Option
          (Definition514SingleRoot target.molecule target.previousLabels),
        (definition514ComponentPart target.molecule target.previousLabels
          part).data.incidence.Line) :=
  Equiv.sigmaCongr (Equiv.optionCongr iso.singleRootEquiv) fun part =>
    (iso.componentPartIso part).dataIso.incidenceIso.lineEquiv

/-- The dependent decomposition-line equivalence transports the component
index by the single-root equivalence and fixes the residual `none` index. -/
@[simp] theorem componentLineFamilyEquiv_index
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (part : Option
      (Definition514SingleRoot source.molecule source.previousLabels))
    (line : (definition514ComponentPart source.molecule
      source.previousLabels part).data.incidence.Line) :
    (iso.componentLineFamilyEquiv ⟨part, line⟩).1 =
      part.map iso.singleRootEquiv :=
  rfl

end Definition514MarkedExactFAtRootIso

end

end Boltzmann.HardSphere
