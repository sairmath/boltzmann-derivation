module

public import Boltzmann.HardSphere.Definition514AmbientComponentConfigurationSupports
public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Actual finite prefix-view restriction behind Definition 5.14

The completed atom submolecule consumed by the existing prescription gate
can be restricted to the actual residual/single components and reassembled.
Whole-component restriction preserves the actual proper-descendant test,
not merely the atom kind or the number of atoms.

These are finite representation/gate statements. They do not construct a
history-local reduction oracle, restrict a complete trajectory reduction
certificate, identify independently selected component flows, or prove
physical Penrose factorization, (5.59), or Proposition 5.16. In particular,
the outside-ambient branch must not be confused with an empty completed set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction Classical
open scoped NNReal

noncomputable section

private abbrev restricted (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent) :=
  canonicalComponentRestrictionLabeledMolecule source components

private def sourceAtom (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (restricted source components).data.incidence.Atom ↪ source.data.incidence.Atom where
  toFun atom := ((componentRestrictionAtomNaming source.data components).symm atom).1
  inj' _ _ h := (componentRestrictionAtomNaming source.data components).symm.injective
    (Subtype.ext h)

private def sourceLine (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (restricted source components).data.incidence.Line ↪ source.data.incidence.Line where
  toFun line :=
    ((componentRestrictionLineNaming source.data source.wellFormed components).symm line).1
  inj' _ _ h :=
    (componentRestrictionLineNaming source.data source.wellFormed components).symm.injective
      (Subtype.ext h)

private theorem parent_source_iff (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (parent child : (restricted source components).data.incidence.Atom) :
    (restricted source components).data.incidence.Parent parent child ↔
      source.data.incidence.Parent (sourceAtom source components parent)
        (sourceAtom source components child) := by
  change (componentRestrictionIncidence source.data source.wellFormed components).Parent parent child ↔
    source.data.incidence.Parent
      ((componentRestrictionAtomNaming source.data components).symm parent).1
      ((componentRestrictionAtomNaming source.data components).symm child).1
  simpa only [Equiv.apply_symm_apply] using
    (parent_naming_iff source.wellFormed components
      ((componentRestrictionAtomNaming source.data components).symm parent)
      ((componentRestrictionAtomNaming source.data components).symm child))

private theorem descendant_restrict (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    {ancestor descendant : source.data.incidence.Atom}
    (h : source.data.incidence.IsDescendant descendant ancestor) :
    ∀ hancestor : ancestor ∈ source.data.atomsInMoleculeComponents components,
      ∃ hdescendant : descendant ∈ source.data.atomsInMoleculeComponents components,
        (restricted source components).data.incidence.IsDescendant
          (componentRestrictionAtomNaming source.data components ⟨descendant, hdescendant⟩)
          (componentRestrictionAtomNaming source.data components ⟨ancestor, hancestor⟩) := by
  induction h with
  | refl => exact fun ha => ⟨ha, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
      intro ha
      obtain ⟨hb, hpath⟩ := ih ha
      obtain ⟨edge, hform, hbottom, htop⟩ := hbc
      let retainedEdge := edgeOfEdgeAtRetainedAtom components ⟨b, hb⟩ edge .bottom hbottom
      let retainedChild := ComponentRestrictionAtom.ofEdgeAt retainedEdge c .top htop
      refine ⟨retainedChild.2, hpath.tail ?_⟩
      exact (parent_naming_iff source.wellFormed components ⟨b, hb⟩ retainedChild).mpr
        ⟨edge, hform, hbottom, htop⟩

private theorem descendant_source_iff (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (descendant ancestor : (restricted source components).data.incidence.Atom) :
    (restricted source components).data.incidence.IsDescendant descendant ancestor ↔
      source.data.incidence.IsDescendant (sourceAtom source components descendant)
        (sourceAtom source components ancestor) := by
  constructor
  · exact Relation.ReflTransGen.lift (sourceAtom source components)
      (fun _ _ hp => (parent_source_iff source components _ _).mp hp) _ _
  · intro h
    obtain ⟨hd, hp⟩ := descendant_restrict source components h
      ((componentRestrictionAtomNaming source.data components).symm ancestor).2
    change (restricted source components).data.incidence.IsDescendant
      ((componentRestrictionAtomNaming source.data components)
        ((componentRestrictionAtomNaming source.data components).symm descendant))
      ((componentRestrictionAtomNaming source.data components)
        ((componentRestrictionAtomNaming source.data components).symm ancestor)) at hp
    simpa only [Equiv.apply_symm_apply] using hp

private def restrictCompleted (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (completed : AtomSubmolecule source.data) :
    AtomSubmolecule (restricted source components).data :=
  Finset.univ.filter (fun atom => sourceAtom source components atom ∈ completed)

private theorem ready_restrict_iff (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (completed : AtomSubmolecule source.data)
    (atom : (restricted source components).data.incidence.Atom) :
    IsEnabledNextCollisionAtom (restricted source components).data
        (restrictCompleted source components completed) atom ↔
      IsEnabledNextCollisionAtom source.data completed (sourceAtom source components atom) := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [restrictCompleted, Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h descendant hdesc
    obtain ⟨hne, hp⟩ := (mem_properDescendantsOf source.data _ _).mp hdesc
    obtain ⟨hd, hpath⟩ := descendant_restrict source components hp
      ((componentRestrictionAtomNaming source.data components).symm atom).2
    let localAtom := componentRestrictionAtomNaming source.data components ⟨descendant, hd⟩
    have hlocal : localAtom ∈ properDescendantsOf (restricted source components).data atom := by
      apply (mem_properDescendantsOf _ _ _).mpr
      refine ⟨?_, ?_⟩
      · intro heq
        apply hne
        simpa [localAtom, sourceAtom] using congrArg (sourceAtom source components) heq
      · change (restricted source components).data.incidence.IsDescendant localAtom
          ((componentRestrictionAtomNaming source.data components)
            ((componentRestrictionAtomNaming source.data components).symm atom)) at hpath
        simpa only [Equiv.apply_symm_apply] using hpath
    simpa [localAtom, sourceAtom] using h hlocal
  · intro h descendant hdesc
    obtain ⟨hne, hp⟩ := (mem_properDescendantsOf _ _ _).mp hdesc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ((mem_properDescendantsOf _ _ _).mpr
      ⟨(sourceAtom source components).injective.ne hne,
        (descendant_source_iff source components _ _).mp hp⟩)⟩

private theorem atom_on_line_source_iff (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : (restricted source components).data.incidence.Atom)
    (line : (restricted source components).data.incidence.Line) :
    (restricted source components).data.incidence.AtomOnLine atom line ↔
      source.data.incidence.AtomOnLine (sourceAtom source components atom)
        (sourceLine source components line) := by
  change (componentRestrictionIncidence source.data source.wellFormed components).AtomOnLine atom line ↔
    source.data.incidence.AtomOnLine
      ((componentRestrictionAtomNaming source.data components).symm atom).1
      ((componentRestrictionLineNaming source.data source.wellFormed components).symm line).1
  simpa only [Equiv.apply_symm_apply] using
    (atomOnLine_naming_iff source.wellFormed components
      ((componentRestrictionAtomNaming source.data components).symm atom)
      ((componentRestrictionLineNaming source.data source.wellFormed components).symm line))

private theorem incident_atom_retained (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : (restricted source components).data.incidence.Line)
    (atom : source.data.incidence.Atom)
    (h : source.data.incidence.AtomOnLine atom (sourceLine source components line)) :
    atom ∈ source.data.atomsInMoleculeComponents components := by
  obtain ⟨port, hatom, hline⟩ := h
  have howner := source.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    source.wellFormed.linePathWellFormed _ (source.data.incidence.portEdge port) hline
  have hmem := (source.data.mem_linesInMoleculeComponents_iff
    source.wellFormed.lineEndWellFormed components _).mp
      ((componentRestrictionLineNaming source.data source.wellFormed components).symm line).2
  apply (source.data.mem_atomsInMoleculeComponents_iff components atom).mpr
  refine ⟨source.data.incidence.portEdge port, source.data.incidence.portSide port, ?_, ?_⟩
  · change source.data.incidence.moleculeComponentOfEdge _ ∈ components
    rwa [howner]
  · exact (source.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hatom, rfl, rfl⟩

private theorem pair_incidence_iff (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence)
    (first second : data.incidence.Line) (hne : first ≠ second)
    (atom : data.incidence.Atom) :
    NormalizedParticlePairIntersectsAtAtom data labels
        (distinctParticlePair (labels first) (labels second) (labels.injective.ne hne)) atom ↔
      data.incidence.AtomOnLine atom first ∧ data.incidence.AtomOnLine atom second := by
  constructor
  · rintro ⟨u, v, hpair, hu, hv⟩
    change Sym2.mk (labels first) (labels second) = Sym2.mk (labels u) (labels v) at hpair
    have h := Sym2.eq_iff.mp hpair
    simp only [labels.injective.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  · intro h
    exact ⟨first, second, rfl, h⟩

private theorem gate_restrict_iff (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (sourceLabels : NormalizedLineLabeling source.data.incidence)
    (labels : NormalizedLineLabeling (restricted source components).data.incidence)
    (completed : AtomSubmolecule source.data)
    (first second : (restricted source components).data.incidence.Line)
    (hne : first ≠ second) :
    MoleculePrescribedGate (restricted source components).data labels
        (restrictCompleted source components completed)
        (distinctParticlePair (labels first) (labels second) (labels.injective.ne hne)) ↔
      MoleculePrescribedGate source.data sourceLabels completed
        (distinctParticlePair (sourceLabels (sourceLine source components first))
          (sourceLabels (sourceLine source components second))
          (sourceLabels.injective.ne ((sourceLine source components).injective.ne hne))) := by
  unfold MoleculePrescribedGate
  constructor
  · rintro ⟨atom, hready, hpair⟩
    obtain ⟨hfirst, hsecond⟩ := (pair_incidence_iff _ labels first second hne atom).mp hpair
    refine ⟨sourceAtom source components atom, (ready_restrict_iff source components _ _).mp hready,
      (pair_incidence_iff _ sourceLabels _ _ ((sourceLine source components).injective.ne hne) _).mpr ?_⟩
    exact ⟨
      (atom_on_line_source_iff source components _ _).mp hfirst,
      (atom_on_line_source_iff source components _ _).mp hsecond⟩
  · rintro ⟨atom, hready, hpair⟩
    obtain ⟨hfirst, hsecond⟩ := (pair_incidence_iff _ sourceLabels _ _
      ((sourceLine source components).injective.ne hne) atom).mp hpair
    have hmem := incident_atom_retained source components first atom hfirst
    let localAtom := componentRestrictionAtomNaming source.data components ⟨atom, hmem⟩
    have hdecode : sourceAtom source components localAtom = atom := by
      simp [localAtom, sourceAtom]
    refine ⟨localAtom, (ready_restrict_iff source components _ _).mpr ?_,
      (pair_incidence_iff _ labels first second hne localAtom).mpr
        ⟨(atom_on_line_source_iff source components _ _).mpr ?_,
         (atom_on_line_source_iff source components _ _).mpr ?_⟩⟩ <;> rwa [hdecode]

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private def partComponents : Option (Definition514SingleRoot M Hprev) →
    Finset M.1.data.incidence.MoleculeComponent
  | none => definition514CanonicalResidualComponents M.1 Hprev
  | some root => {definition57ExactComponentOfLine M.1 root.1}

/-- Restriction of the actual completed atom submolecule, without identifying
it with an independently selected local oracle view. -/
def definition514RestrictCompletedAtoms (part : Option (Definition514SingleRoot M Hprev))
    (completed : AtomSubmolecule M.1.data) :
    AtomSubmolecule (definition514ComponentPart M Hprev part).data :=
  Finset.univ.filter (fun atom => definition514ComponentAtomEmbedding M Hprev part atom ∈ completed)

/-- The full remaining-C/proper-descendant test is local to the actual whole
component restriction. Descendant closure is proved, not an extra premise. -/
theorem definition514ComponentCollisionReadiness_iff
    (part : Option (Definition514SingleRoot M Hprev))
    (completed : AtomSubmolecule M.1.data)
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    IsEnabledNextCollisionAtom (definition514ComponentPart M Hprev part).data
        (definition514RestrictCompletedAtoms M Hprev part completed) atom ↔
      IsEnabledNextCollisionAtom M.1.data completed
        (definition514ComponentAtomEmbedding M Hprev part atom) := by
  cases part with
  | none => exact ready_restrict_iff M.1 _ completed atom
  | some root => exact ready_restrict_iff M.1 _ completed atom

/-- The exact existing finite prescription gate on a component equals its
ambient gate on the SAME embedded pair. Both chart directions are explicit;
there is no assumed chart compatibility or selected-history equality. -/
theorem definition514ComponentPrescribedGate_iff
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (completed : AtomSubmolecule M.1.data)
    (first second : (definition514ComponentPart M Hprev part).data.incidence.Line)
    (hne : first ≠ second) :
    MoleculePrescribedGate (definition514ComponentPart M Hprev part).data labels
        (definition514RestrictCompletedAtoms M Hprev part completed)
        (distinctParticlePair (labels first) (labels second) (labels.injective.ne hne)) ↔
      MoleculePrescribedGate M.1.data ambientLabels completed
        (distinctParticlePair
          (ambientLabels (definition514ComponentLineEmbedding M Hprev part first))
          (ambientLabels (definition514ComponentLineEmbedding M Hprev part second))
          (ambientLabels.injective.ne
            ((definition514ComponentLineEmbedding M Hprev part).injective.ne hne))) := by
  cases part with
  | none => exact gate_restrict_iff M.1 _ ambientLabels labels completed first second hne
  | some root => exact gate_restrict_iff M.1 _ ambientLabels labels completed first second hne

private def atomOwner (source : LabeledMolecule) (atom : source.data.incidence.Atom) :
    source.data.incidence.MoleculeComponent :=
  source.data.incidence.moleculeComponentOfAtom source.wellFormed.atomsHaveTwoBottomPorts atom

private theorem atom_mem_iff_owner (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : source.data.incidence.Atom) :
    atom ∈ source.data.atomsInMoleculeComponents components ↔ atomOwner source atom ∈ components := by
  rw [source.data.mem_atomsInMoleculeComponents_iff]
  constructor
  · rintro ⟨edge, side, hmem, hinc⟩
    change source.data.incidence.moleculeComponentOfEdge edge ∈ components at hmem
    rwa [source.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      source.wellFormed.atomsHaveTwoBottomPorts atom side edge hinc] at hmem
  · intro hmem
    let pair := source.data.incidence.bottomPortPair source.wellFormed.atomsHaveTwoBottomPorts atom
    exact ⟨source.data.incidence.portEdge pair.first, .bottom, hmem,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩

private theorem atom_owner_mem (part : Option (Definition514SingleRoot M Hprev))
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    atomOwner M.1 (definition514ComponentAtomEmbedding M Hprev part atom) ∈
      partComponents M Hprev part := by
  cases part with
  | none =>
      exact (atom_mem_iff_owner M.1 _ _).mp
        ((componentRestrictionAtomNaming M.1.data _).symm atom).2
  | some root =>
      exact (atom_mem_iff_owner M.1 _ _).mp
        ((componentRestrictionAtomNaming M.1.data _).symm atom).2

private theorem owner_part_unique {first second : Option (Definition514SingleRoot M Hprev)}
    {owner : M.1.data.incidence.MoleculeComponent}
    (hfirst : owner ∈ partComponents M Hprev first)
    (hsecond : owner ∈ partComponents M Hprev second) : first = second := by
  cases first with
  | none =>
      cases second with
      | none => rfl
      | some second =>
          have h := Finset.mem_singleton.mp hsecond
          exact False.elim (second.2.2 (h ▸ hfirst))
  | some first =>
      have hfirst' := Finset.mem_singleton.mp hfirst
      cases second with
      | none => exact False.elim (first.2.2 (hfirst' ▸ hsecond))
      | some second =>
          apply congrArg some
          apply (definition514SingleRootEquivDiscardedComponent M Hprev).injective
          exact Subtype.ext (hfirst'.symm.trans (Finset.mem_singleton.mp hsecond))

private theorem owner_part_exists (owner : M.1.data.incidence.MoleculeComponent) :
    ∃ part, owner ∈ partComponents M Hprev part := by
  by_cases h : owner ∈ definition514CanonicalResidualComponents M.1 Hprev
  · exact ⟨none, h⟩
  · let root := (definition514SingleRootEquivDiscardedComponent M Hprev).symm ⟨owner, h⟩
    refine ⟨some root, Finset.mem_singleton.mpr ?_⟩
    exact (congrArg Subtype.val
      ((definition514SingleRootEquivDiscardedComponent M Hprev).apply_symm_apply ⟨owner, h⟩)).symm

private def componentAtomEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Atom) ≃
        M.1.data.incidence.Atom :=
  Equiv.ofBijective (fun entry => definition514ComponentAtomEmbedding M Hprev entry.1 entry.2) (by
    constructor
    · rintro ⟨first, a⟩ ⟨second, b⟩ heq
      change definition514ComponentAtomEmbedding M Hprev first a =
        definition514ComponentAtomEmbedding M Hprev second b at heq
      have hp : first = second := owner_part_unique M Hprev
        (atom_owner_mem M Hprev first a) (by rw [heq]; exact atom_owner_mem M Hprev second b)
      subst second
      have hab := (definition514ComponentAtomEmbedding M Hprev first).injective heq
      subst b
      rfl
    · intro atom
      obtain ⟨part, hp⟩ := owner_part_exists M Hprev (atomOwner M.1 atom)
      have hmem := (atom_mem_iff_owner M.1 _ atom).mpr hp
      cases part with
      | none =>
          refine ⟨⟨none, componentRestrictionAtomNaming M.1.data _ ⟨atom, hmem⟩⟩, ?_⟩
          change ((componentRestrictionAtomNaming M.1.data _).symm
            (componentRestrictionAtomNaming M.1.data _ ⟨atom, hmem⟩)).1 = atom
          exact congrArg Subtype.val ((componentRestrictionAtomNaming M.1.data _).symm_apply_apply _)
      | some root =>
          refine ⟨⟨some root, componentRestrictionAtomNaming M.1.data _ ⟨atom, hmem⟩⟩, ?_⟩
          change ((componentRestrictionAtomNaming M.1.data _).symm
            (componentRestrictionAtomNaming M.1.data _ ⟨atom, hmem⟩)).1 = atom
          exact congrArg Subtype.val ((componentRestrictionAtomNaming M.1.data _).symm_apply_apply _))

/-- Actual completed atom submolecules are equivalent to their component
restrictions. The inverse glues the literal source atom identities; no
compatibility or desired reconstruction equation is an input. -/
def definition514CompletedAtomsEquiv :
    AtomSubmolecule M.1.data ≃
      ((part : Option (Definition514SingleRoot M Hprev)) →
        AtomSubmolecule (definition514ComponentPart M Hprev part).data) where
  toFun completed part := definition514RestrictCompletedAtoms M Hprev part completed
  invFun family := Finset.univ.filter (fun atom => ∃ part localAtom,
    localAtom ∈ family part ∧ definition514ComponentAtomEmbedding M Hprev part localAtom = atom)
  left_inv completed := by
    ext atom
    simp only [definition514RestrictCompletedAtoms, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨part, localAtom, hmem, rfl⟩
      exact hmem
    · intro hmem
      obtain ⟨⟨part, localAtom⟩, heq⟩ := (componentAtomEquiv M Hprev).surjective atom
      exact ⟨part, localAtom, heq.symm ▸ hmem, heq⟩
  right_inv family := by
    funext part
    ext atom
    simp only [definition514RestrictCompletedAtoms, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨other, localAtom, hmem, heq⟩
      have he : (⟨other, localAtom⟩ : Σ p, (definition514ComponentPart M Hprev p).data.incidence.Atom) =
          ⟨part, atom⟩ := (componentAtomEquiv M Hprev).injective heq
      cases he
      exact hmem
    · exact fun hmem => ⟨part, atom, hmem, rfl⟩

/-- A finite relative prefix view splits without losing its global
outside-ambient outcome. `none` here means outside, whereas `some family`
contains a completed atom set at EVERY component slot, including residual. -/
def definition514PrefixReductionViewEquiv :
    CMoleculePrefixReductionView M.1.data ≃
      Option ((part : Option (Definition514SingleRoot M Hprev)) →
        AtomSubmolecule (definition514ComponentPart M Hprev part).data) where
  toFun
    | .outsideAmbient => none
    | .submolecule completed => some (definition514CompletedAtomsEquiv M Hprev completed)
  invFun
    | none => .outsideAmbient
    | some family => .submolecule ((definition514CompletedAtomsEquiv M Hprev).symm family)
  left_inv view := by cases view <;> simp only [Equiv.symm_apply_apply]
  right_inv view := by cases view <;> simp only [Equiv.apply_symm_apply]

/-- The submolecule branch has exactly the actual filtered component sets;
the outside branch remains a separate outcome, not a collection of empties. -/
theorem definition514PrefixReductionViewEquiv_branches :
    definition514PrefixReductionViewEquiv M Hprev .outsideAmbient = none ∧
    ∀ completed,
      definition514PrefixReductionViewEquiv M Hprev (.submolecule completed) =
        some (fun part => definition514RestrictCompletedAtoms M Hprev part completed) :=
  ⟨rfl, fun _ => rfl⟩

/-- Project the observed finite prefix view to one actual component. This
does not assert that a separately chosen component oracle selects it. -/
def definition514RestrictPrefixReductionView
    (part : Option (Definition514SingleRoot M Hprev)) :
    CMoleculePrefixReductionView M.1.data →
      CMoleculePrefixReductionView (definition514ComponentPart M Hprev part).data
  | .outsideAmbient => .outsideAmbient
  | .submolecule completed =>
      .submolecule (definition514RestrictCompletedAtoms M Hprev part completed)

/-- The existing gate agrees on the projected finite view and the same
ambient physical pair, including the global outside-ambient branch. -/
theorem definition514ComponentPrefixGate_iff
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (view : CMoleculePrefixReductionView M.1.data)
    (first second : (definition514ComponentPart M Hprev part).data.incidence.Line)
    (hne : first ≠ second) :
    MoleculePrescribedGateForReductionView (definition514ComponentPart M Hprev part).data labels
        (definition514RestrictPrefixReductionView M Hprev part view)
        (distinctParticlePair (labels first) (labels second) (labels.injective.ne hne)) ↔
      MoleculePrescribedGateForReductionView M.1.data ambientLabels view
        (distinctParticlePair
          (ambientLabels (definition514ComponentLineEmbedding M Hprev part first))
          (ambientLabels (definition514ComponentLineEmbedding M Hprev part second))
          (ambientLabels.injective.ne
            ((definition514ComponentLineEmbedding M Hprev part).injective.ne hne))) := by
  cases view with
  | outsideAmbient => rfl
  | submolecule completed =>
      exact definition514ComponentPrescribedGate_iff M Hprev ambientLabels part labels
        completed first second hne

private theorem atom_on_component_line_owner
    (part : Option (Definition514SingleRoot M Hprev))
    (line : (definition514ComponentPart M Hprev part).data.incidence.Line)
    (atom : M.1.data.incidence.Atom)
    (h : M.1.data.incidence.AtomOnLine atom (definition514ComponentLineEmbedding M Hprev part line)) :
    atomOwner M.1 atom ∈ partComponents M Hprev part := by
  cases part with
  | none => exact (atom_mem_iff_owner M.1 _ _).mp (incident_atom_retained M.1 _ line atom h)
  | some root => exact (atom_mem_iff_owner M.1 _ _).mp (incident_atom_retained M.1 _ line atom h)

private theorem different_component_lines_ne
    {firstPart secondPart : Option (Definition514SingleRoot M Hprev)}
    (hne : firstPart ≠ secondPart)
    (first : (definition514ComponentPart M Hprev firstPart).data.incidence.Line)
    (second : (definition514ComponentPart M Hprev secondPart).data.incidence.Line) :
    definition514ComponentLineEmbedding M Hprev firstPart first ≠
      definition514ComponentLineEmbedding M Hprev secondPart second := by
  intro heq
  exact hne (congrArg Sigma.fst ((definition514ComponentLinesEquiv M Hprev).injective heq))

/-- Different actual components cannot supply a collision atom for the
ambient finite gate. This is a gate fact, not a statement about any flow. -/
theorem definition514PrefixGate_false_between_components
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (firstPart secondPart : Option (Definition514SingleRoot M Hprev))
    (hne : firstPart ≠ secondPart)
    (first : (definition514ComponentPart M Hprev firstPart).data.incidence.Line)
    (second : (definition514ComponentPart M Hprev secondPart).data.incidence.Line)
    (view : CMoleculePrefixReductionView M.1.data) :
      ¬ MoleculePrescribedGateForReductionView M.1.data ambientLabels view
        (distinctParticlePair
          (ambientLabels (definition514ComponentLineEmbedding M Hprev firstPart first))
          (ambientLabels (definition514ComponentLineEmbedding M Hprev secondPart second))
          (ambientLabels.injective.ne (different_component_lines_ne M Hprev hne first second))) := by
  have hlines := different_component_lines_ne M Hprev hne first second
  cases view with
  | outsideAmbient => exact id
  | submolecule completed =>
      rintro ⟨atom, _, hpair⟩
      obtain ⟨hfirst, hsecond⟩ := (pair_incidence_iff M.1.data ambientLabels _ _ hlines atom).mp hpair
      exact hne (owner_part_unique M Hprev
        (atom_on_component_line_owner M Hprev firstPart first atom hfirst)
        (atom_on_component_line_owner M Hprev secondPart second atom hsecond))

/-- Applied to the existing oracle's actually selected finite view, the
projected gate has exactly the original governing Boolean. No local oracle,
history restriction, selected trajectory, or certificate is manufactured. -/
theorem definition514SelectedPrefixGate_eq
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (terminal : ℝ≥0)
    (history : AdmissibleHistory d M.1.data.incidence.lineCount epsilon terminal)
    (first second : (definition514ComponentPart M Hprev part).data.incidence.Line)
    (hne : first ≠ second) :
    decide (MoleculePrescribedGateForReductionView
      (definition514ComponentPart M Hprev part).data labels
      (definition514RestrictPrefixReductionView M Hprev part
        (context.reductionOracle.view terminal history))
      (distinctParticlePair (labels first) (labels second) (labels.injective.ne hne))) =
    moleculePrescribedGoverningProperty context ambientLabels terminal history
      (distinctParticlePair
        (ambientLabels (definition514ComponentLineEmbedding M Hprev part first))
        (ambientLabels (definition514ComponentLineEmbedding M Hprev part second))
        (ambientLabels.injective.ne
          ((definition514ComponentLineEmbedding M Hprev part).injective.ne hne))) := by
  unfold moleculePrescribedGoverningProperty
  exact congrArg (fun p : Prop => decide p) (propext (definition514ComponentPrefixGate_iff M Hprev ambientLabels
    part labels (context.reductionOracle.view terminal history) first second hne))

end

end Boltzmann.HardSphere
