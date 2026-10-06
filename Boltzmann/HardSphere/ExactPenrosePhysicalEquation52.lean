module

public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport
public import Boltzmann.HardSphere.RootedPenroseMolecule

/-!
# Physical equation (5.2)

This file restates the finite partition identity in equation (5.2) on the
physical one-layer molecule carrier.  In particular, every summation index
has no initial links, and the indicator tests the separate physical
Definition-5.3 event rather than the unrestricted event.

The paper sums over labeled molecules modulo Definition-3.3 presentation
equivalence.  Accordingly, the faithful carrier below quotients bounded
physical representatives by `LabeledMoleculeEquivalent`, which preserves
the complete molecule data and the labels of root particle lines while
forgetting the labeling of non-root lines.  Definition 1.6(6) evaluates a
class function at an arbitrary representative only when that function is
constant on equivalence classes.  The class event below therefore uses
`Quotient.lift` from an explicit proof that the raw Definition-5.3 event is
representative-invariant.  It is not replaced by existential saturation,
which would change the event if representatives in one class had mixed
truth values.

The earlier raw-presentation interface is retained for auditing.  It takes
an enumeration of literal Lean presentations and a uniqueness assertion on
those presentations, which is stronger than uniqueness modulo isomorphism.
The class-level theorem instead takes:

* `Definition53PhysicalTruncatedMoleculeEventInvariant`, the exact descent
  obligation for the raw Definition-5.3 event;
* `Definition55PhysicalMoleculeClassEnumeration`, a duplicate-free finite
  enumeration of all bounded physical isomorphism classes; and
* `Lemma55PhysicalUniqueBoundedReductionClassClaim`, the exact class-level
  uniqueness dependency corresponding to Remark 3.9 and the truncated
  dynamics.

Both finite-sum theorems are conditional on their displayed inputs.  This
file does not prove representative invariance, construct the finite class
enumeration, or derive existence or uniqueness from the current molecule
API.  The unrestricted equation-(5.2) theorem is left unchanged.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Physical Definition-5.3 indicator -/

/-- The real-valued indicator of the separate physical Definition-5.3
event.  Its support requires both the ordinary topological reduction event
and the no-initial-link condition. -/
def definition53PhysicalTruncatedMoleculeIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) : ℝ := by
  classical
  exact if Definition53PhysicalTruncatedMoleculeEvent truncated M z0
    then 1 else 0

/-- Exact support characterization of the physical molecule indicator at
value one. -/
@[simp]
theorem definition53PhysicalTruncatedMoleculeIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53PhysicalTruncatedMoleculeIndicator truncated M z0 = 1 ↔
      Definition53PhysicalTruncatedMoleculeEvent truncated M z0 := by
  classical
  simp [definition53PhysicalTruncatedMoleculeIndicator]

/-- Exact support characterization of the physical molecule indicator at
value zero. -/
@[simp]
theorem definition53PhysicalTruncatedMoleculeIndicator_eq_zero_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53PhysicalTruncatedMoleculeIndicator truncated M z0 = 0 ↔
      ¬ Definition53PhysicalTruncatedMoleculeEvent truncated M z0 := by
  classical
  simp [definition53PhysicalTruncatedMoleculeIndicator]

/-- The literal support set of the physical molecule indicator. -/
def definition55PhysicalMoleculeSupportSet
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell) :
    Set (Definition51FullConfiguration d N) :=
  {z0 | Definition53PhysicalTruncatedMoleculeEvent truncated M z0}

@[simp]
theorem definition55_mem_physicalMoleculeSupportSet_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    z0 ∈ definition55PhysicalMoleculeSupportSet truncated M ↔
      Definition53PhysicalTruncatedMoleculeEvent truncated M z0 :=
  Iff.rfl

/-! ## Raw-presentation audit interface -/

/-- The raw-presentation audit sum corresponding to equation (5.2), indexed
by a finite enumeration of literal bounded physical Lean presentations.
Unlike the faithful class sum below, isomorphic duplicate presentations are
distinct indices here. -/
def definition55PhysicalEquation52Sum
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition55PhysicalMoleculeEnumeration
      N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  ∑ index : Fin molecules.card,
    definition53PhysicalTruncatedMoleculeIndicator truncated
      (molecules.equiv index).1.1.1 z0

/-- The raw-presentation source dependency behind the audit sum.  It says
that every configuration selects exactly one literal bounded physical Lean
presentation.  This is stronger than the paper's uniqueness modulo molecule
isomorphism, and this declaration does not assert that the claim is
inhabited. -/
def Lemma55PhysicalUniqueBoundedReductionClaim
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule) : Prop :=
  ∀ z0 : Definition51FullConfiguration d N,
    ∃! M : Definition55BoundedFullPhysicalOneLayerCMolecule
        N ell Lambda Gamma,
      Definition53PhysicalTruncatedMoleculeEvent truncated M.1.1.1 z0

/-- Raw-presentation audit identity for physical equation (5.2).  The
conclusion is finite algebra conditional on an enumeration and uniqueness
claim for literal Lean presentations.  The faithful paper-facing statement
is `lemma55_physical_equation52_classes` below. -/
theorem lemma55_physical_equation52
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition55PhysicalMoleculeEnumeration
      N ell Lambda Gamma)
    (uniqueReduction : Lemma55PhysicalUniqueBoundedReductionClaim
      (ell := ell) truncated)
    (z0 : Definition51FullConfiguration d N) :
    (1 : ℝ) = definition55PhysicalEquation52Sum
      truncated molecules z0 := by
  classical
  rcases uniqueReduction z0 with ⟨M, hM, hunique⟩
  let selected : Fin molecules.card := molecules.equiv.symm M
  have hselected : molecules.equiv selected = M :=
    molecules.equiv.apply_symm_apply M
  rw [definition55PhysicalEquation52Sum,
    Finset.sum_eq_single selected]
  · rw [hselected]
    exact (definition53PhysicalTruncatedMoleculeIndicator_eq_one_iff
      truncated M.1.1.1 z0).2 hM |>.symm
  · intro other _ hne
    have hnot : ¬ Definition53PhysicalTruncatedMoleculeEvent truncated
        (molecules.equiv other).1.1.1 z0 := by
      intro hother
      have heq : molecules.equiv other = M := hunique _ hother
      apply hne
      exact molecules.equiv.injective (heq.trans hselected.symm)
    exact (definition53PhysicalTruncatedMoleculeIndicator_eq_zero_iff
      truncated (molecules.equiv other).1.1.1 z0).2 hnot
  · simp

/-! ## Physical molecule classes modulo Definition-3.3 isomorphism -/

/-- Regard a bounded physical one-layer presentation as a labeled molecule
with its canonical one-based physical particle labels. -/
def definition55BoundedFullPhysicalOneLayerCMoleculeLabeled
    {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) : LabeledMolecule :=
  definition510BaseLabeledMolecule M.1.toFullOneLayerCMolecule

@[simp]
theorem definition55BoundedFullPhysicalOneLayerCMoleculeLabeled_data
    {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled M).data =
      M.1.1.1.data :=
  rfl

/-- Definition-3.3 equivalence of two bounded physical one-layer
presentations.  It preserves the complete molecule structure and every root
particle label, while non-root line labels may be renamed exactly as in the
paper's convention for the sums in Sections 4 and 5. -/
def Definition55BoundedFullPhysicalOneLayerCMoleculeEquivalent
    {N ell Lambda Gamma : ℕ}
    (first second : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) : Prop :=
  LabeledMoleculeEquivalent
    (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled first)
    (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled second)

/-- The setoid of bounded physical presentations under Definition-3.3
molecule isomorphism. -/
def definition55BoundedFullPhysicalOneLayerCMoleculeSetoid
    (N ell Lambda Gamma : ℕ) :
    Setoid (Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) where
  r := Definition55BoundedFullPhysicalOneLayerCMoleculeEquivalent
  iseqv :=
    ⟨fun M => ⟨LabeledMoleculeIso.refl
        (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled M)⟩,
      fun ⟨iso⟩ => ⟨iso.symm⟩,
      fun ⟨left⟩ ⟨right⟩ => ⟨left.trans right⟩⟩

/-- The faithful bounded physical carrier for equation (5.2): literal
presentations modulo complete molecule renaming preserving the labels of root
particle lines. -/
abbrev Definition55BoundedFullPhysicalOneLayerCMoleculeClass
    (N ell Lambda Gamma : ℕ) :=
  Quotient (definition55BoundedFullPhysicalOneLayerCMoleculeSetoid
    N ell Lambda Gamma)

/-- Send a bounded physical presentation to its canonical isomorphism
class. -/
def definition55BoundedFullPhysicalOneLayerCMoleculeClass
    {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    Definition55BoundedFullPhysicalOneLayerCMoleculeClass
      N ell Lambda Gamma :=
  Quotient.mk _ M

/-- Equality of canonical bounded physical classes is exactly existence of
a Definition-3.3 molecule isomorphism. -/
theorem definition55BoundedFullPhysicalOneLayerCMoleculeClass_eq_iff
    {N ell Lambda Gamma : ℕ}
    (first second : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    definition55BoundedFullPhysicalOneLayerCMoleculeClass first =
        definition55BoundedFullPhysicalOneLayerCMoleculeClass second ↔
      Definition55BoundedFullPhysicalOneLayerCMoleculeEquivalent
        first second := by
  exact Quotient.eq_iff_equiv

/-- An exact duplicate-free finite enumeration of bounded physical molecule
classes.  Its existence remains explicit data; no finite encoding theorem is
asserted here. -/
abbrev Definition55PhysicalMoleculeClassEnumeration
    (N ell Lambda Gamma : ℕ) :=
  Definition55FiniteEnumeration
    (Definition55BoundedFullPhysicalOneLayerCMoleculeClass
      N ell Lambda Gamma)

/-! ## Representative-invariant class event and indicator -/

/-- The exact descent obligation required by Definition 1.6(6): the raw
physical Definition-5.3 event must have the same truth value on any two
Definition-3.3-equivalent bounded representatives.  This is explicit data;
the current reduction-witness API does not prove it automatically. -/
def Definition53PhysicalTruncatedMoleculeEventInvariant
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule) : Prop :=
  ∀ (z0 : Definition51FullConfiguration d N)
      (first second : Definition55BoundedFullPhysicalOneLayerCMolecule
        N ell Lambda Gamma),
    Definition55BoundedFullPhysicalOneLayerCMoleculeEquivalent
        first second →
      (Definition53PhysicalTruncatedMoleculeEvent
          truncated first.1.1.1 z0 ↔
        Definition53PhysicalTruncatedMoleculeEvent
          truncated second.1.1.1 z0)

/-- The physical Definition-5.3 event descended to a bounded molecule class.
The `Quotient.lift` follows Definition 1.6(6): it evaluates the raw event at
an arbitrary representative, with `eventInvariant` proving that the result is
independent of that choice. -/
def Definition53PhysicalTruncatedMoleculeClassEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (moleculeClass :
      Definition55BoundedFullPhysicalOneLayerCMoleculeClass
        N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Quotient.liftOn moleculeClass
    (fun M => Definition53PhysicalTruncatedMoleculeEvent
      truncated M.1.1.1 z0)
    (fun first second hequivalent =>
      propext (eventInvariant z0 first second hequivalent))

/-- On a canonical class, the descended event is exactly the raw event of
the displayed representative. -/
@[simp]
theorem definition53PhysicalTruncatedMoleculeClassEvent_mk_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) :
    Definition53PhysicalTruncatedMoleculeClassEvent truncated
        eventInvariant
        (definition55BoundedFullPhysicalOneLayerCMoleculeClass M) z0 ↔
      Definition53PhysicalTruncatedMoleculeEvent
        truncated M.1.1.1 z0 :=
  Iff.rfl

/-- Any representative of a class computes the same descended event. -/
theorem definition53PhysicalTruncatedMoleculeClassEvent_iff_of_mk_eq
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (moleculeClass :
      Definition55BoundedFullPhysicalOneLayerCMoleculeClass
        N ell Lambda Gamma)
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N)
    (hclass :
      definition55BoundedFullPhysicalOneLayerCMoleculeClass M =
        moleculeClass) :
    Definition53PhysicalTruncatedMoleculeClassEvent truncated
        eventInvariant moleculeClass z0 ↔
      Definition53PhysicalTruncatedMoleculeEvent
        truncated M.1.1.1 z0 := by
  rw [← hclass]
  exact definition53PhysicalTruncatedMoleculeClassEvent_mk_iff
    truncated eventInvariant M z0

/-- A raw physical event selects the canonical class of its bounded
representative once the event-descent obligation is supplied. -/
theorem definition53PhysicalTruncatedMoleculeClassEvent_mk_of_event
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N)
    (hevent : Definition53PhysicalTruncatedMoleculeEvent
      truncated M.1.1.1 z0) :
    Definition53PhysicalTruncatedMoleculeClassEvent truncated
      eventInvariant
      (definition55BoundedFullPhysicalOneLayerCMoleculeClass M) z0 :=
  (definition53PhysicalTruncatedMoleculeClassEvent_mk_iff
    truncated eventInvariant M z0).2 hevent

/-- The real-valued indicator of the representative-invariant physical event
on a bounded molecule class. -/
def definition53PhysicalTruncatedMoleculeClassIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (moleculeClass :
      Definition55BoundedFullPhysicalOneLayerCMoleculeClass
        N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) : ℝ := by
  classical
  exact if Definition53PhysicalTruncatedMoleculeClassEvent
    truncated eventInvariant moleculeClass z0 then 1 else 0

@[simp]
theorem definition53PhysicalTruncatedMoleculeClassIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (moleculeClass :
      Definition55BoundedFullPhysicalOneLayerCMoleculeClass
        N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) :
    definition53PhysicalTruncatedMoleculeClassIndicator
        truncated eventInvariant moleculeClass z0 = 1 ↔
      Definition53PhysicalTruncatedMoleculeClassEvent
        truncated eventInvariant moleculeClass z0 := by
  classical
  simp [definition53PhysicalTruncatedMoleculeClassIndicator]

@[simp]
theorem definition53PhysicalTruncatedMoleculeClassIndicator_eq_zero_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (moleculeClass :
      Definition55BoundedFullPhysicalOneLayerCMoleculeClass
        N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) :
    definition53PhysicalTruncatedMoleculeClassIndicator
        truncated eventInvariant moleculeClass z0 = 0 ↔
      ¬ Definition53PhysicalTruncatedMoleculeClassEvent
        truncated eventInvariant moleculeClass z0 := by
  classical
  simp [definition53PhysicalTruncatedMoleculeClassIndicator]

/-- The support of the representative-invariant class indicator. -/
def definition55PhysicalMoleculeClassSupportSet
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (moleculeClass :
      Definition55BoundedFullPhysicalOneLayerCMoleculeClass
        N ell Lambda Gamma) :
    Set (Definition51FullConfiguration d N) :=
  {z0 | Definition53PhysicalTruncatedMoleculeClassEvent
    truncated eventInvariant moleculeClass z0}

@[simp]
theorem definition55_mem_physicalMoleculeClassSupportSet_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (moleculeClass :
      Definition55BoundedFullPhysicalOneLayerCMoleculeClass
        N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) :
    z0 ∈ definition55PhysicalMoleculeClassSupportSet
        truncated eventInvariant moleculeClass ↔
      Definition53PhysicalTruncatedMoleculeClassEvent
        truncated eventInvariant moleculeClass z0 :=
  Iff.rfl

/-! ## Faithful class-level equation (5.2) -/

/-- The faithful right-hand side of equation (5.2), with exactly one index
for each bounded physical Definition-3.3 molecule isomorphism class. -/
def definition55PhysicalEquation52ClassSum
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (classes : Definition55PhysicalMoleculeClassEnumeration
      N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  ∑ index : Fin classes.card,
    definition53PhysicalTruncatedMoleculeClassIndicator
      truncated eventInvariant (classes.equiv index) z0

/-- The class-level source dependency behind Lemma 5.5.  Every admissible
configuration selects exactly one bounded physical molecule class through
the representative-invariant Definition-5.3 event.  This proposition is an
explicit hypothesis and is not asserted to be inhabited in this file. -/
def Lemma55PhysicalUniqueBoundedReductionClassClaim
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated) : Prop :=
  ∀ z0 : Definition51FullConfiguration d N,
    ∃! moleculeClass :
      Definition55BoundedFullPhysicalOneLayerCMoleculeClass
          N ell Lambda Gamma,
      Definition53PhysicalTruncatedMoleculeClassEvent
        truncated eventInvariant moleculeClass z0

/-- Faithful physical equation (5.2) on Definition-3.3 molecule isomorphism
classes.  The proof is finite algebra conditional on raw-event invariance,
the explicit class enumeration, and the class-level unique bounded reduction
claim. -/
theorem lemma55_physical_equation52_classes
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (eventInvariant :
      Definition53PhysicalTruncatedMoleculeEventInvariant
        (ell := ell) truncated)
    (classes : Definition55PhysicalMoleculeClassEnumeration
      N ell Lambda Gamma)
    (uniqueReduction : Lemma55PhysicalUniqueBoundedReductionClassClaim
      (ell := ell) truncated eventInvariant)
    (z0 : Definition51FullConfiguration d N) :
    (1 : ℝ) = definition55PhysicalEquation52ClassSum
      truncated eventInvariant classes z0 := by
  classical
  rcases uniqueReduction z0 with
    ⟨moleculeClass, hclass, hunique⟩
  let selected : Fin classes.card := classes.equiv.symm moleculeClass
  have hselected : classes.equiv selected = moleculeClass :=
    classes.equiv.apply_symm_apply moleculeClass
  rw [definition55PhysicalEquation52ClassSum,
    Finset.sum_eq_single selected]
  · rw [hselected]
    exact
      (definition53PhysicalTruncatedMoleculeClassIndicator_eq_one_iff
        truncated eventInvariant moleculeClass z0).2 hclass |>.symm
  · intro other _ hne
    have hnot : ¬ Definition53PhysicalTruncatedMoleculeClassEvent
        truncated eventInvariant (classes.equiv other) z0 := by
      intro hother
      have heq : classes.equiv other = moleculeClass :=
        hunique _ hother
      apply hne
      exact classes.equiv.injective (heq.trans hselected.symm)
    exact
      (definition53PhysicalTruncatedMoleculeClassIndicator_eq_zero_iff
        truncated eventInvariant (classes.equiv other) z0).2 hnot
  · simp

end

end Boltzmann.HardSphere
