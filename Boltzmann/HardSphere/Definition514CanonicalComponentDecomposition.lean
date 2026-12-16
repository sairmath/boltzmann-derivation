module

public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.HardSphere.ExactDefinition57Definition320RegularFBaseBridge
public import Boltzmann.Molecule.RootDescentLabels

/-!
# Canonical component decomposition for Definition 5.14

Retain complete components meeting the previous literal label set or
containing at least two roots.  Every discarded component then has exactly
one source root and no line labeled by the previous set.  Those unique roots
index the discarded canonical component restrictions, giving an exact
partition of the source line carrier into the residual and the single-root
components.

The resulting `Option`-indexed family exposes the literal component molecule,
its line embedding and support, and its atom embedding.  Empty restrictions
and atom-free lines are retained.  These are carrier statements only: no
trajectory reduction, operator factorization, or Proposition 5.16 recurrence
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

/-- The literal complete components retained after removing single components
relative to the previous label set.  The line-owner image is a finite carrier;
either retaining condition itself supplies a line in the component. -/
def definition514CanonicalResidualComponents
    (source : LabeledMolecule) (Hprev : Finset ℕ) :
    Finset source.data.incidence.MoleculeComponent := by
  classical
  exact (source.data.incidence.lineFinset.image
    (definition57ExactComponentOfLine source)).filter fun component =>
      (∃ line ∈ source.labels.linesLabeledBy Hprev,
        definition57ExactComponentOfLine source line = component) ∨
      2 ≤ (source.data.layers.rootLines.filter fun root =>
        definition57ExactComponentOfLine source root = component).card

/-- Literal classification of the discarded complete components: exactly one
source root and no particle line labeled in `Hprev`.  The iff needs no subset
assumption on `Hprev`; labels absent from the source cannot create a hit.
The unique root is a line identity, including an atom-free root. -/
theorem definition514CanonicalResidual_discarded_iff_single
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (component : Definition57ExactComponent M.1) :
    component ∉ definition514CanonicalResidualComponents M.1 Hprev ↔
      (∀ line : M.1.data.incidence.Line,
        definition57ExactComponentOfLine M.1 line = component →
          M.1.labels line ∉ Hprev) ∧
      ∃! root : M.1.data.incidence.Line,
        M.1.data.layers.IsRootLine root ∧
          definition57ExactComponentOfLine M.1 root = component := by
  classical
  let source := M.1
  let roots := source.data.layers.rootLines.filter fun root =>
    definition57ExactComponentOfLine source root = component
  obtain ⟨root, hroot, howner⟩ := M.2.1.2.2.2.1 component
  have hrootMem : root ∈ roots := Finset.mem_filter.mpr
    ⟨(source.data.layers.mem_rootLines root).mpr hroot, howner⟩
  have hmem : component ∈ definition514CanonicalResidualComponents source Hprev ↔
      (∃ line ∈ source.labels.linesLabeledBy Hprev,
        definition57ExactComponentOfLine source line = component) ∨
      2 ≤ roots.card := by
    simp only [definition514CanonicalResidualComponents, Finset.mem_filter]
    exact and_iff_right (Finset.mem_image.mpr
      ⟨root, source.data.incidence.mem_lineFinset root, howner⟩)
  constructor
  · intro hnot
    have hcard : roots.card ≤ 1 := by
      have : ¬ 2 ≤ roots.card := fun h => hnot (hmem.mpr (Or.inr h))
      omega
    refine ⟨?_, root, ⟨hroot, howner⟩, ?_⟩
    · intro line hline hlabel
      exact hnot (hmem.mpr (Or.inl
        ⟨line, (source.labels.mem_linesLabeledBy Hprev line).mpr hlabel, hline⟩))
    · intro other hother
      apply Finset.card_le_one.mp hcard
      · exact Finset.mem_filter.mpr
          ⟨(source.data.layers.mem_rootLines other).mpr hother.1, hother.2⟩
      · exact hrootMem
  · rintro ⟨hno, unique, hunique, honly⟩ hselected
    rcases hmem.mp hselected with hhit | htwo
    · obtain ⟨line, hline, hlineOwner⟩ := hhit
      exact hno line hlineOwner
        ((source.labels.mem_linesLabeledBy Hprev line).mp hline)
    · obtain ⟨first, hfirst, second, hsecond, hne⟩ := Finset.one_lt_card.mp htwo
      have hfirstEq := honly first
        ⟨(source.data.layers.mem_rootLines first).mp (Finset.mem_filter.mp hfirst).1,
          (Finset.mem_filter.mp hfirst).2⟩
      have hsecondEq := honly second
        ⟨(source.data.layers.mem_rootLines second).mp (Finset.mem_filter.mp hsecond).1,
          (Finset.mem_filter.mp hsecond).2⟩
      exact hne (hfirstEq.trans hsecondEq.symm)

/-- The single roots are actual source root identities whose complete
components were discarded from the canonical residual. -/
abbrev Definition514SingleRoot
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :=
  {root : M.1.data.incidence.Line // M.1.data.layers.IsRootLine root ∧
    definition57ExactComponentOfLine M.1 root ∉
      definition514CanonicalResidualComponents M.1 Hprev}

/-- The complete-component owner is a genuine bijection from single roots
onto the discarded components; uniqueness is derived from exact regularity. -/
def definition514SingleRootEquivDiscardedComponent
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    Definition514SingleRoot M Hprev ≃
      {component : Definition57ExactComponent M.1 //
        component ∉ definition514CanonicalResidualComponents M.1 Hprev} :=
  Equiv.ofBijective (fun root =>
    ⟨definition57ExactComponentOfLine M.1 root.1, root.2.2⟩) (by
    constructor
    · intro first second heq
      have howner := congrArg Subtype.val heq
      obtain ⟨root, _, hunique⟩ :=
        ((definition514CanonicalResidual_discarded_iff_single M Hprev
          (definition57ExactComponentOfLine M.1 first.1)).mp first.2.2).2
      apply Subtype.ext
      exact (hunique first.1 ⟨first.2.1, rfl⟩).trans
        (hunique second.1 ⟨second.2.1, howner.symm⟩).symm
    · intro component
      obtain ⟨root, hroot, _⟩ :=
        ((definition514CanonicalResidual_discarded_iff_single M Hprev
          component.1).mp component.2).2
      exact ⟨⟨root, hroot.1, hroot.2 ▸ component.2⟩,
        Subtype.ext hroot.2⟩)

private def restrictionSourceLine
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : (canonicalComponentRestrictionLabeledMolecule source components).data.incidence.Line) :
    source.data.incidence.Line :=
  ((componentRestrictionLineNaming source.data source.wellFormed components).symm line).1

private theorem restrictionSourceLine_mem
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : (canonicalComponentRestrictionLabeledMolecule source components).data.incidence.Line) :
    definition57ExactComponentOfLine source (restrictionSourceLine source components line) ∈
      components :=
  (source.data.mem_linesInMoleculeComponents_iff
    source.wellFormed.lineEndWellFormed components _).mp
      ((componentRestrictionLineNaming source.data source.wellFormed components).symm line).2

/-- Exact partition of every original raw particle line into the canonical
residual or the canonical component indexed by its unique single root.
The inverse reads the literal source identity through canonical naming. -/
def definition514LineEquivResidualAndSingleComponents
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    M.1.data.incidence.Line ≃
      (canonicalComponentRestrictionLabeledMolecule M.1
        (definition514CanonicalResidualComponents M.1 Hprev)).data.incidence.Line ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        (canonicalComponentRestrictionLabeledMolecule M.1
          {definition57ExactComponentOfLine M.1 root.1}).data.incidence.Line) := by
  let components := definition514CanonicalResidualComponents M.1 Hprev
  let R := canonicalComponentRestrictionLabeledMolecule M.1 components
  let single := fun root : Definition514SingleRoot M Hprev =>
    canonicalComponentRestrictionLabeledMolecule M.1
      {definition57ExactComponentOfLine M.1 root.1}
  let decode : R.data.incidence.Line ⊕
      (Σ root : Definition514SingleRoot M Hprev, (single root).data.incidence.Line) →
      M.1.data.incidence.Line :=
    Sum.elim (restrictionSourceLine M.1 components)
      (fun part => restrictionSourceLine M.1
        {definition57ExactComponentOfLine M.1 part.1.1} part.2)
  have hsingle (root : Definition514SingleRoot M Hprev)
      (line : (single root).data.incidence.Line) :
      definition57ExactComponentOfLine M.1 (restrictionSourceLine M.1
        {definition57ExactComponentOfLine M.1 root.1} line) =
        definition57ExactComponentOfLine M.1 root.1 :=
    Finset.mem_singleton.mp (restrictionSourceLine_mem M.1 _ line)
  refine (Equiv.ofBijective decode ⟨?_, ?_⟩).symm
  · intro first second heq
    rcases first with first | ⟨firstRoot, first⟩ <;>
      rcases second with second | ⟨secondRoot, second⟩
    · apply congrArg Sum.inl
      apply (componentRestrictionLineNaming M.1.data M.1.wellFormed components).symm.injective
      exact Subtype.ext heq
    · have hmem := restrictionSourceLine_mem M.1 components first
      change restrictionSourceLine M.1 components first =
        restrictionSourceLine M.1
          {definition57ExactComponentOfLine M.1 secondRoot.1} second at heq
      rw [heq, hsingle secondRoot second] at hmem
      exact False.elim (secondRoot.2.2 hmem)
    · have hmem := restrictionSourceLine_mem M.1 components second
      change restrictionSourceLine M.1
        {definition57ExactComponentOfLine M.1 firstRoot.1} first =
          restrictionSourceLine M.1 components second at heq
      rw [← heq, hsingle firstRoot first] at hmem
      exact False.elim (firstRoot.2.2 hmem)
    · have howner : definition57ExactComponentOfLine M.1 firstRoot.1 =
          definition57ExactComponentOfLine M.1 secondRoot.1 :=
        (hsingle firstRoot first).symm.trans
          ((congrArg (definition57ExactComponentOfLine M.1) heq).trans
            (hsingle secondRoot second))
      have hroot : firstRoot = secondRoot :=
        (definition514SingleRootEquivDiscardedComponent M Hprev).injective
          (Subtype.ext howner)
      subst secondRoot
      have hline : first = second := by
        apply (componentRestrictionLineNaming M.1.data M.1.wellFormed
          {definition57ExactComponentOfLine M.1 firstRoot.1}).symm.injective
        exact Subtype.ext heq
      subst second
      rfl
  · intro line
    by_cases hkeep : definition57ExactComponentOfLine M.1 line ∈ components
    · let retained : ComponentRestrictionLine M.1.data
          M.1.wellFormed.lineEndWellFormed components :=
        ⟨line, (M.1.data.mem_linesInMoleculeComponents_iff
          M.1.wellFormed.lineEndWellFormed components line).mpr hkeep⟩
      refine ⟨Sum.inl (componentRestrictionLineNaming M.1.data
        M.1.wellFormed components retained), ?_⟩
      simp [decode, restrictionSourceLine, retained]
    · obtain ⟨root, hroot, _⟩ :=
        ((definition514CanonicalResidual_discarded_iff_single M Hprev
          (definition57ExactComponentOfLine M.1 line)).mp hkeep).2
      let index : Definition514SingleRoot M Hprev :=
        ⟨root, hroot.1, hroot.2 ▸ hkeep⟩
      let retained : ComponentRestrictionLine M.1.data
          M.1.wellFormed.lineEndWellFormed
          {definition57ExactComponentOfLine M.1 root} :=
        ⟨line, (M.1.data.mem_linesInMoleculeComponents_iff
          M.1.wellFormed.lineEndWellFormed _ line).mpr
            (Finset.mem_singleton.mpr hroot.2.symm)⟩
      refine ⟨Sum.inr ⟨index, componentRestrictionLineNaming M.1.data
        M.1.wellFormed _ retained⟩, ?_⟩
      simp [decode, restrictionSourceLine, index, retained]

private def optionSigmaEquivSum {I : Type*} (X : Option I → Type*) :
    (Σ p, X p) ≃ X none ⊕ (Σ i, X (some i)) where
  toFun
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  invFun
    | Sum.inl x => ⟨none, x⟩
    | Sum.inr ⟨i, x⟩ => ⟨some i, x⟩
  left_inv := by rintro ⟨(_ | _), _⟩ <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The actual residual (`none`) and inherited-label single components
(`some root`), with no label normalization. -/
def definition514ComponentPart : Option (Definition514SingleRoot M Hprev) →
    LabeledMolecule
  | none => canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
  | some root => canonicalComponentRestrictionLabeledMolecule M.1
      {definition57ExactComponentOfLine M.1 root.1}

/-- A uniform dependent component-line decoder, using the actual inverse
line decomposition rather than an arbitrary cardinality bijection. -/
def definition514ComponentLinesEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Line) ≃
        M.1.data.incidence.Line :=
  (optionSigmaEquivSum
    (fun part => (definition514ComponentPart M Hprev part).data.incidence.Line)).trans
      (definition514LineEquivResidualAndSingleComponents M Hprev).symm

/-- Each actual component embeds in the original raw line carrier. -/
def definition514ComponentLineEmbedding
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.Line ↪
      M.1.data.incidence.Line where
  toFun line := definition514ComponentLinesEquiv M Hprev ⟨part, line⟩
  inj' := fun _ _ h =>
    sigma_mk_injective (β := fun p : Option (Definition514SingleRoot M Hprev) =>
      (definition514ComponentPart M Hprev p).data.incidence.Line)
        ((definition514ComponentLinesEquiv M Hprev).injective h)

/-- The actual ambient raw support of a component is its decoder range. -/
def definition514ComponentLineSupport
    (part : Option (Definition514SingleRoot M Hprev)) :
    Set M.1.data.incidence.Line :=
  Set.range (definition514ComponentLineEmbedding M Hprev part)

private abbrev restricted (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent) :=
  canonicalComponentRestrictionLabeledMolecule source components

private def sourceAtom (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (restricted source components).data.incidence.Atom ↪ source.data.incidence.Atom where
  toFun atom := ((componentRestrictionAtomNaming source.data components).symm atom).1
  inj' _ _ h := (componentRestrictionAtomNaming source.data components).symm.injective
    (Subtype.ext h)

/-- The actual source atom of a residual/single atom, using canonical
restriction names. No atom, component, or inherited physical label is changed. -/
def definition514ComponentAtomEmbedding
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.Atom ↪
      M.1.data.incidence.Atom := by
  cases part with
  | none => exact sourceAtom M.1 (definition514CanonicalResidualComponents M.1 Hprev)
  | some root => exact sourceAtom M.1 {definition57ExactComponentOfLine M.1 root.1}

end

end Boltzmann.HardSphere
