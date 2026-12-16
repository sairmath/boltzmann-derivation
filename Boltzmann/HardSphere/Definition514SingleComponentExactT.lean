module

public import Boltzmann.HardSphere.Definition514CanonicalComponentRegularity
public import Boltzmann.HardSphere.Definition57PostcomposeLabelsCarrierInvariance

/-!
# Exact T qualification of the single components in Definition 5.14

Every complete component discarded by the canonical Definition-5.14
residual has one and only one source root.  Its canonical component
restriction therefore has a singleton literal root-label set.  Swapping that
inherited root label with `1` turns the restriction into a source-exact
Definition-5.7 representative with `s = 1`, namely the exact implementation
of the paper's `T` carrier used in Proposition 5.16.

This is an explicit label-normalization bridge.  It does not identify the
result with the legacy Definition-3.20 `T` predicate, factor any operator or
integral, or prove Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

/-- Arbitrary-root exact regular representatives are covariant under an
ambient permutation of their physical labels.  The carrier data and every
non-label condition are definitionally unchanged; the literal root set is
sent to its finite image. -/
theorem Definition57ExactIsFRepresentativeAtRoot.postcomposeLabels
    {parameters : Definition57Parameters} {ell : ℕ} {H : Finset ℕ}
    {M : LabeledMolecule}
    (isRegular :
      Definition57ExactIsFRepresentativeAtRoot parameters ell H M)
    (sigma : Equiv.Perm ℕ) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell (H.image sigma)
      (M.postcomposeLabels sigma) := by
  rcases isRegular with
    ⟨⟨hpositive, hsingle, hroots, hcoverage, hbounds, hforest⟩, hcap⟩
  refine ⟨⟨hpositive, hsingle, ?_, hcoverage, hbounds, hforest⟩, hcap⟩
  rw [LabeledMolecule.postcomposeLabels_rootLabelSet, hroots]

/-- The actual canonical restriction carried by one discarded source
component. -/
abbrev definition514SingleComponent
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) : LabeledMolecule :=
  canonicalComponentRestrictionLabeledMolecule M.1
    {definition57ExactComponentOfLine M.1 root.1}

/-- A discarded single component has exactly the inherited label of its
unique source root as its literal root-label set. -/
theorem definition514SingleComponent_rootLabelSet
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    (definition514SingleComponent M Hprev root).labels.rootLabelSet
        (definition514SingleComponent M Hprev root).data.layers =
      {M.1.labels root.1} := by
  classical
  let component := definition57ExactComponentOfLine M.1 root.1
  let components : Finset M.1.data.incidence.MoleculeComponent := {component}
  let single := canonicalComponentRestrictionLabeledMolecule M.1 components
  let realization := canonicalComponentRestrictionRealization
    M.1.wellFormed components
  obtain ⟨owner, howner, hunique⟩ :=
    ((definition514CanonicalResidual_discarded_iff_single M Hprev component).mp
      root.2.2).2
  have hrootOwner : root.1 = owner := hunique root.1 ⟨root.2.1, rfl⟩
  change single.labels.rootLabelSet single.data.layers = {M.1.labels root.1}
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hlineRoot, hlineLabel⟩ :=
      (single.labels.mem_rootLabelSet single.data.layers label).mp hlabel
    obtain ⟨sourceLine, rfl⟩ := realization.lineEquiv.surjective line
    have hsourceRoot : M.1.data.layers.IsRootLine sourceLine.1 :=
      (realization.isRootLine_iff sourceLine).mp hlineRoot
    have hsourceOwner :
        definition57ExactComponentOfLine M.1 sourceLine.1 = component := by
      apply Finset.mem_singleton.mp
      exact (M.1.data.mem_linesInMoleculeComponents_iff
        M.1.wellFormed.lineEndWellFormed components sourceLine.1).mp sourceLine.2
    have hsourceEq : sourceLine.1 = root.1 :=
      (hunique sourceLine.1 ⟨hsourceRoot, hsourceOwner⟩).trans hrootOwner.symm
    have hnaming : single.labels (realization.lineEquiv sourceLine) =
        M.1.labels sourceLine.1 := by
      exact componentRestrictionLabeling_naming M.1 components sourceLine
    simp only [Finset.mem_singleton]
    exact hlineLabel.symm.trans
      (hnaming.trans (congrArg M.1.labels hsourceEq))
  · intro hlabel
    simp only [Finset.mem_singleton] at hlabel
    let sourceRoot : ComponentRestrictionLine M.1.data
        M.1.wellFormed.lineEndWellFormed components :=
      ⟨root.1, (M.1.data.mem_linesInMoleculeComponents_iff
        M.1.wellFormed.lineEndWellFormed components root.1).mpr
          (Finset.mem_singleton.mpr rfl)⟩
    apply (single.labels.mem_rootLabelSet single.data.layers label).mpr
    refine ⟨realization.lineEquiv sourceRoot,
      (realization.isRootLine_iff sourceRoot).mpr root.2.1, ?_⟩
    have hnaming : single.labels (realization.lineEquiv sourceRoot) =
        M.1.labels sourceRoot.1 := by
      exact componentRestrictionLabeling_naming M.1 components sourceRoot
    exact hnaming.trans hlabel.symm

/-- Subtype packaging of the unnormalized restriction at its inherited
singleton root-label set.  This keeps the physical source label literal and
separate from the normalized `T` carrier below. -/
def definition514SingleComponentExactFAtRoot
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    Definition57ExactFAtRoot parameters ell {M.1.labels root.1} := by
  refine ⟨definition514SingleComponent M Hprev root, ?_⟩
  have hregular := definition57ExactFAtRoot_canonicalComponentRestriction M
    ({definition57ExactComponentOfLine M.1 root.1} :
      Finset M.1.data.incidence.MoleculeComponent)
  dsimp only at hregular
  rw [definition514SingleComponent_rootLabelSet M Hprev root] at hregular
  exact hregular

/-- Canonical root-label normalization for a discarded single component.
The swap is an explicit ambient permutation and leaves all molecule data
untouched. -/
def definition514NormalizedSingleComponent
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) : LabeledMolecule :=
  (definition514SingleComponent M Hprev root).postcomposeLabels
    (Equiv.swap (M.1.labels root.1) 1)

/-- The explicit swap sends the inherited singleton root-label set to the
literal Definition-5.7 root set `{1}`. -/
theorem definition514NormalizedSingleComponent_rootLabelSet
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    (definition514NormalizedSingleComponent M Hprev root).labels.rootLabelSet
        (definition514NormalizedSingleComponent M Hprev root).data.layers =
      {1} := by
  rw [definition514NormalizedSingleComponent,
    LabeledMolecule.postcomposeLabels_rootLabelSet,
    definition514SingleComponent_rootLabelSet]
  simp

/-- The normalized discarded component is a genuine source-exact
Definition-5.7 representative with one root label. This is the exact `T`
carrier required by the single-component side of (5.58)--(5.61). -/
theorem definition514NormalizedSingleComponent_exactIsFRepresentative
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    Definition57ExactIsFRepresentative parameters ell 1
      (definition514NormalizedSingleComponent M Hprev root) := by
  let single := definition514SingleComponent M Hprev root
  let rootLabel := M.1.labels root.1
  let sigma : Equiv.Perm ℕ := Equiv.swap rootLabel 1
  have hregular := definition57ExactFAtRoot_canonicalComponentRestriction M
    ({definition57ExactComponentOfLine M.1 root.1} :
      Finset M.1.data.incidence.MoleculeComponent)
  have hroots := definition514SingleComponent_rootLabelSet M Hprev root
  have hsingle : Definition57ExactIsFRepresentativeAtRoot parameters ell
      ({rootLabel} : Finset ℕ) single := by
    rw [← hroots]
    exact hregular
  have hnormalized := hsingle.postcomposeLabels sigma
  have himage : ({rootLabel} : Finset ℕ).image sigma = Finset.Icc 1 1 := by
    simp [sigma]
  rw [himage] at hnormalized
  exact (definition57ExactIsFRepresentativeAtRoot_Icc_iff
    parameters ell 1 (definition514NormalizedSingleComponent M Hprev root)).mp
      hnormalized

/-- Subtype packaging of the normalized component in the exact
Definition-5.7 `T` carrier `F_{Λ,ℓ,1}`. -/
def definition514NormalizedSingleComponentExactT
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev) :
    Definition57ExactF parameters ell 1 :=
  ⟨definition514NormalizedSingleComponent M Hprev root,
    definition514NormalizedSingleComponent_exactIsFRepresentative
      M Hprev root⟩

end

end Boltzmann.HardSphere
