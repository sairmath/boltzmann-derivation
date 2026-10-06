module

public import Boltzmann.HardSphere.ExactPenroseClusters

/-!
# Equivalence classes from Definition 5.11

This file formalizes paper Definition 5.11.  Definition 5.7 defines literal
sets of labeled, single-layer representatives.  Definition 5.11 instead
sums over their Definition-3.3 equivalence classes.  Accordingly,
`Definition511F` and `Definition511FError` are quotients of the exact
representative subtypes by `LabeledMoleculeEquivalent`.

The sentence identifying the one-root case with `T_Lambda_ell` from
Definition 3.20 requires a comparison of two independently stated
representative predicates.  The older predicate explicitly contains the
absence of initial links and its induced-layer clauses, whereas Definition
5.7 states its conditions directly in terms of roots, components, clusters,
and the cluster forest.  This file records the exact parameter agreement and
representative equivalence needed for that identification.  It does not
replace either predicate by an unjustified alias.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Definition 5.11 quotient sets -/

/-- Definition 5.11's set `F_{Lambda_ell}` of Definition-3.3 equivalence
classes of labeled Definition-5.7 representatives. -/
abbrev Definition511F
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  Quotient (definition57ExactFRepresentativeSetoid parameters ell s)

/-- Definition 5.11's set `F_{Lambda_ell}^{err}` of Definition-3.3
equivalence classes of labeled error representatives. -/
abbrev Definition511FError
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  Quotient (definition57ExactFErrorRepresentativeSetoid parameters ell s)

/-- The one-root specialization of Definition 5.11's quotient set. -/
abbrev Definition511T
    (parameters : Definition57Parameters) (ell : ℕ) :=
  Definition511F parameters ell 1

/-- Send one exact `F_{Lambda_ell}` representative to its Definition-5.11
equivalence class. -/
def definition511FClass
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    Definition511F parameters ell s :=
  Quotient.mk _ M

/-- Send one exact `F_{Lambda_ell}^{err}` representative to its
Definition-5.11 equivalence class. -/
def definition511FErrorClass
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    Definition511FError parameters ell s :=
  Quotient.mk _ M

/-- Two `F_{Lambda_ell}` representatives define the same Definition-5.11
class exactly when their underlying labeled molecules are equivalent in the
sense of Definition 3.3. -/
theorem definition511FClass_eq_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (first second : Definition57ExactF parameters ell s) :
    definition511FClass parameters ell s first =
        definition511FClass parameters ell s second ↔
      LabeledMoleculeEquivalent first.1 second.1 := by
  exact Quotient.eq_iff_equiv

/-- The analogous exact equality criterion for error classes. -/
theorem definition511FErrorClass_eq_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (first second : Definition57ExactFError parameters ell s) :
    definition511FErrorClass parameters ell s first =
        definition511FErrorClass parameters ell s second ↔
      LabeledMoleculeEquivalent first.1 second.1 := by
  exact Quotient.eq_iff_equiv

/-! ## Exact bridge to Definition 3.20's one-root set -/

/-- Numerical agreement required to compare the one-root instance of
Definition 5.11 with `T_{Lambda_ell}` from Definition 3.20.

Definition 5.7 has no analogue of the ambient upper-layer bound `L` or the
positive root-particle cap `A_ell`; those remain in `older`.  The fields here
identify precisely the shared layer, cluster cap, and recollision cap. -/
structure Definition511TParameterAgreement
    (parameters : Definition57Parameters)
    (ell : ℕ) (older : MoleculeData.Definition320TParameters) : Prop where
  layer_eq : older.ell = ell
  clusterCap_eq : older.clusterCap = parameters.Lambda
  recollisionCap_eq : older.recollisionCap = parameters.Gamma

/-- The exact remaining representative-level obligation behind Definition
5.11's sentence that the one-root case is the `T_{Lambda_ell}` of Definition
3.20.

In particular, this statement must account for Definition 3.20's explicit
`linkCount = 0`, bottom-link forest, and induced-layer connectivity clauses;
none of them is silently added to
`Definition57ExactIsFRepresentative`. -/
def Definition511TRepresentativeCompatibility
    (parameters : Definition57Parameters) (ell : ℕ)
    (older : MoleculeData.Definition320TParameters) : Prop :=
  Definition511TParameterAgreement parameters ell older ∧
    ∀ M : LabeledMolecule,
      Definition57ExactIsFRepresentative parameters ell 1 M ↔
        MoleculeData.IsTRepresentative older M

/-- Under the exact representative compatibility above, the two quotient
sets in Definitions 5.11 and 3.20 are canonically equivalent.  This theorem
isolates the only missing mathematical bridge instead of identifying the
quotients definitionally. -/
noncomputable def definition511TEquivDefinition320T
    (parameters : Definition57Parameters) (ell : ℕ)
    (older : MoleculeData.Definition320TParameters)
    (compatibility :
      Definition511TRepresentativeCompatibility parameters ell older) :
    Definition511T parameters ell ≃ Definition320T older := by
  let representativeEquiv :
      Definition57ExactF parameters ell 1 ≃
        {M : LabeledMolecule // MoleculeData.IsTRepresentative older M} :=
    {
      toFun := fun M ↦ ⟨M.1, (compatibility.2 M.1).mp M.2⟩
      invFun := fun M ↦ ⟨M.1, (compatibility.2 M.1).mpr M.2⟩
      left_inv := fun M ↦ Subtype.ext rfl
      right_inv := fun M ↦ Subtype.ext rfl
    }
  exact Quotient.congr representativeEquiv (fun first second ↦ Iff.rfl)

end

end Boltzmann.HardSphere
