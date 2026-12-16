module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Carrier

/-!
# Definition-3.3 quotient of equation-(5.25) created targets

The physical equation-(5.25) carrier keeps every particle label fixed under
renaming because its later component restrictions are indexed by literal
physical labels.  Definition 3.3 uses the coarser relation
`LabeledMoleculeEquivalent`, which fixes labels only on root lines.

This file constructs the canonical one-way forgetful map from the strict
physical created quotient to the Definition-3.3 created quotient on the same
representative predicate.  The map is surjective because both quotients have
the same raw representatives.  No converse relation, section, injectivity, or
equivalence of the two quotients is asserted.

It also records that an all-label-preserving physical isomorphism is a
particular order-preserving non-root relabeling from Footnote 8.  This too is
only a one-way implication.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Strict physical isomorphisms as order-preserving relabelings -/

/-- An all-label-preserving physical isomorphism is, in particular, an
order-preserving non-root relabeling.  Equality of every transported label
immediately preserves every strict comparison inside a component. -/
def PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Definition57OrderPreservingNonrootRelabeling source target where
  dataIso := iso.dataIso
  rootLabel_map line _ := iso.label_map line
  order_within_component first second _ hlt := by
    simpa only [iso.label_map first, iso.label_map second] using hlt

/-! ## The coarse created quotient -/

/-- Definition-3.3 equivalence restricted to the raw created targets of
equation (5.25).  The representative predicate is exactly the same one used
by the strict physical quotient; only the equivalence relation is coarsened.
-/
abbrev definition510Equation525Definition33CreatedRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  representativeSetoid
    (Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N)

/-- The Definition-3.3 created carrier associated with equation (5.25): the
same raw created representatives modulo root-label-preserving complete
molecule isomorphism. -/
abbrev Definition510Equation525Definition33CreatedClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  Quotient
    (definition510Equation525Definition33CreatedRepresentativeSetoid
      N ell s parameters s_le_N)

/-- Send a raw created representative to its Definition-3.3 class. -/
def definition510Equation525Definition33CreatedClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525Definition33CreatedClass
      N ell s parameters s_le_N :=
  Quotient.mk _ target

/-- Equality of canonical coarse created classes is exactly Definition-3.3
equivalence of their underlying labeled molecules. -/
theorem definition510Equation525Definition33CreatedClass_eq_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525Definition33CreatedClass first =
        definition510Equation525Definition33CreatedClass second ↔
      LabeledMoleculeEquivalent first.1 second.1 := by
  exact Quotient.eq_iff_equiv

/-- Canonically forget preservation of non-root physical labels on created
classes.  Well-definedness is precisely the one-way implication from
`PhysicalLabeledMoleculeEquivalent` to `LabeledMoleculeEquivalent`. -/
def definition510Equation525PhysicalCreatedClassToDefinition33
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalCreatedClass
        N ell s parameters s_le_N →
      Definition510Equation525Definition33CreatedClass
        N ell s parameters s_le_N :=
  Quotient.map id (fun _ _ equivalent ↦
    physicalLabeledMoleculeEquivalent_implies_labeledMoleculeEquivalent
      equivalent)

/-- On a raw representative, the strict-to-coarse map is the canonical
Definition-3.3 quotient constructor. -/
@[simp]
theorem definition510Equation525PhysicalCreatedClassToDefinition33_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalCreatedClassToDefinition33
        (definition510Equation525PhysicalCreatedClass target) =
      definition510Equation525Definition33CreatedClass target :=
  rfl

/-- Every Definition-3.3 created class is represented by the image of a
strict physical class.  This is quotient-level surjectivity only; it does
not supply a well-defined inverse map or imply injectivity. -/
theorem definition510Equation525PhysicalCreatedClassToDefinition33_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Surjective
      (definition510Equation525PhysicalCreatedClassToDefinition33
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  intro targetClass
  refine Quotient.inductionOn targetClass ?_
  intro target
  exact ⟨definition510Equation525PhysicalCreatedClass target, rfl⟩

end

end Boltzmann.HardSphere
