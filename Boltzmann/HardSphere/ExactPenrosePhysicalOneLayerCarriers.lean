module

public import Boltzmann.HardSphere.ClusterExpansion
public import Boltzmann.HardSphere.ExactPenroseClusters

/-!
# Physical one-layer carriers for Sections 5.1 and 5.2

The one-layer dynamics in Definition 5.3 starts from an admissible hard-sphere
configuration, while the molecule syntax also has a separate carrier of
initial links.  The topological-reduction interface does not inspect that
carrier, so a Definition-5.3 event alone does not imply that it is empty.

The older Section-5 carriers retain the unrestricted syntax of a well-formed
one-layer molecule.  On the initial layer that syntax permits initial links,
although the Section-5.1--5.2 dynamical sums contain no initial-link factor.
This file supplies the corrected physical subtypes used by those sums:

* physical one-layer C-molecules;
* full-label physical one-layer C-molecules and their bounded subcarrier;
* exact finite enumerations of that bounded physical carrier;
* physical exact `F_Lambda` and `F_Lambda^err` representatives; and
* the regular and error retained subtypes with labels in `[N]`.

Every physical predicate below is the existing source-exact predicate
conjoined with `linkCount = 0`.  A physical Definition-5.3 event therefore
consists of the ordinary event and a separate no-initial-link certificate;
the latter is never inferred from the former.  Projection maps forget only
this additional physical certificate.  No equation-(5.25) or equation-(5.26)
reindexing is changed or asserted in this file.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Definition-5.3 physical one-layer C-molecules -/

/-- A Definition-5.3 one-layer C-molecule is physical exactly when it has no
initial links.  This is a carrier condition, not a consequence of arbitrary
one-layer well-formedness when `ell = 1`. -/
def Definition53IsPhysicalOneLayerCMolecule {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) : Prop :=
  M.data.incidence.linkCount = 0

/-- The physical one-layer C-molecule carrier used with Definition-5.3
events in the Section-5 dynamical sums. -/
abbrev Definition53PhysicalOneLayerCMolecule (N ell : ℕ) :=
  {M : Definition53OneLayerCMolecule N ell //
    Definition53IsPhysicalOneLayerCMolecule M}

namespace Definition53PhysicalOneLayerCMolecule

/-- Forget the no-initial-link certificate and retain the exact underlying
one-layer C-molecule. -/
def toOneLayerCMolecule {N ell : ℕ}
    (M : Definition53PhysicalOneLayerCMolecule N ell) :
    Definition53OneLayerCMolecule N ell :=
  M.1

@[simp]
theorem toOneLayerCMolecule_eq {N ell : ℕ}
    (M : Definition53PhysicalOneLayerCMolecule N ell) :
    M.toOneLayerCMolecule = M.1 :=
  rfl

/-- The defining physical condition exposed as a projection theorem. -/
@[simp]
theorem linkCount_eq_zero {N ell : ℕ}
    (M : Definition53PhysicalOneLayerCMolecule N ell) :
    M.1.data.incidence.linkCount = 0 :=
  M.2

end Definition53PhysicalOneLayerCMolecule

/-- A physical Definition-5.3 event is the ordinary event together with the
independent no-initial-link carrier condition.  The conjunction is explicit
because the topological reduction does not inspect initial links. -/
def Definition53PhysicalTruncatedMoleculeEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Definition53TruncatedMoleculeEvent truncated M z0 ∧
    Definition53IsPhysicalOneLayerCMolecule M

/-- Construct a physical event from an ordinary Definition-5.3 event and an
independently supplied no-initial-link certificate. -/
theorem definition53PhysicalTruncatedMoleculeEvent_of_event
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (hevent : Definition53TruncatedMoleculeEvent truncated M z0)
    (noInitialLinks : M.data.incidence.linkCount = 0) :
    Definition53PhysicalTruncatedMoleculeEvent truncated M z0 :=
  ⟨hevent, noInitialLinks⟩

/-- The ordinary Definition-5.3 event underlying a physical event. -/
theorem definition53PhysicalTruncatedMoleculeEvent.event
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (hevent : Definition53PhysicalTruncatedMoleculeEvent
      truncated M z0) :
    Definition53TruncatedMoleculeEvent truncated M z0 :=
  hevent.1

/-- The independent no-initial-link certificate underlying a physical
Definition-5.3 event. -/
theorem definition53PhysicalTruncatedMoleculeEvent.noInitialLinks
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (hevent : Definition53PhysicalTruncatedMoleculeEvent
      truncated M z0) :
    M.data.incidence.linkCount = 0 :=
  hevent.2

/-- Package the exact molecule selected by a Definition-5.3 event into the
physical one-layer carrier. -/
def definition53PhysicalOneLayerCMoleculeOfEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (_hevent : Definition53TruncatedMoleculeEvent truncated M z0)
    (noInitialLinks : M.data.incidence.linkCount = 0) :
    Definition53PhysicalOneLayerCMolecule N ell :=
  ⟨M, noInitialLinks⟩

@[simp]
theorem definition53PhysicalOneLayerCMoleculeOfEvent_val
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (hevent : Definition53TruncatedMoleculeEvent truncated M z0)
    (noInitialLinks : M.data.incidence.linkCount = 0) :
    (definition53PhysicalOneLayerCMoleculeOfEvent
      truncated M z0 hevent noInitialLinks).1 = M :=
  rfl

/-! ## Full and bounded physical molecule carriers -/

/-- A physical one-layer C-molecule whose literal particle set is `[N]`.
As in Lemma 5.5, `full` here means `p(M) = [N]`; it does not mean
`MoleculeData.IsFull`. -/
abbrev Definition55FullPhysicalOneLayerCMolecule (N ell : ℕ) :=
  {M : Definition53PhysicalOneLayerCMolecule N ell //
    M.1.particleSet = definition51FullParticleSubset N}

namespace Definition55FullPhysicalOneLayerCMolecule

/-- Forget only the full-label certificate. -/
def toPhysicalOneLayerCMolecule {N ell : ℕ}
    (M : Definition55FullPhysicalOneLayerCMolecule N ell) :
    Definition53PhysicalOneLayerCMolecule N ell :=
  M.1

/-- Forget only the physical certificate, yielding the pre-existing
full-label one-layer carrier. -/
def toFullOneLayerCMolecule {N ell : ℕ}
    (M : Definition55FullPhysicalOneLayerCMolecule N ell) :
    Definition55FullOneLayerCMolecule N ell :=
  ⟨M.1.1, M.2⟩

@[simp]
theorem toPhysicalOneLayerCMolecule_val {N ell : ℕ}
    (M : Definition55FullPhysicalOneLayerCMolecule N ell) :
    M.toPhysicalOneLayerCMolecule.1 = M.1.1 :=
  rfl

@[simp]
theorem toFullOneLayerCMolecule_val {N ell : ℕ}
    (M : Definition55FullPhysicalOneLayerCMolecule N ell) :
    M.toFullOneLayerCMolecule.1 = M.1.1 :=
  rfl

/-- The full-label identity retained by the physical carrier. -/
@[simp]
theorem particleSet_eq {N ell : ℕ}
    (M : Definition55FullPhysicalOneLayerCMolecule N ell) :
    M.1.1.particleSet = definition51FullParticleSubset N :=
  M.2

/-- The no-initial-link identity retained by the full physical carrier. -/
@[simp]
theorem linkCount_eq_zero {N ell : ℕ}
    (M : Definition55FullPhysicalOneLayerCMolecule N ell) :
    M.1.1.data.incidence.linkCount = 0 :=
  M.1.2

end Definition55FullPhysicalOneLayerCMolecule

/-- The existing exact component bounds, evaluated on a full physical
one-layer molecule through its literal underlying full-label carrier. -/
def Definition55PhysicalAllComponentsBounded
    {N ell Lambda Gamma : ℕ}
    (M : Definition55FullPhysicalOneLayerCMolecule N ell) : Prop :=
  Definition55AllComponentsBounded
    (Lambda := Lambda) (Gamma := Gamma) M.toFullOneLayerCMolecule

/-- The corrected physical summation carrier for equation (5.2): a
full-label physical one-layer C-molecule whose exact components satisfy the
printed particle and recollision bounds. -/
abbrev Definition55BoundedFullPhysicalOneLayerCMolecule
    (N ell Lambda Gamma : ℕ) :=
  {M : Definition55FullPhysicalOneLayerCMolecule N ell //
    Definition55PhysicalAllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) M}

namespace Definition55BoundedFullPhysicalOneLayerCMolecule

/-- Forget the component-bound certificate. -/
def toFullPhysicalOneLayerCMolecule {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    Definition55FullPhysicalOneLayerCMolecule N ell :=
  M.1

/-- Forget the no-initial-link certificate while preserving the literal
full-label and exact component-bound certificates. -/
def toBoundedFullOneLayerCMolecule {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    Definition55BoundedFullOneLayerCMolecule N ell Lambda Gamma :=
  ⟨M.1.toFullOneLayerCMolecule, M.2⟩

@[simp]
theorem toFullPhysicalOneLayerCMolecule_val
    {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    M.toFullPhysicalOneLayerCMolecule = M.1 :=
  rfl

@[simp]
theorem toBoundedFullOneLayerCMolecule_val
    {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    M.toBoundedFullOneLayerCMolecule.1.1 = M.1.1.1 :=
  rfl

/-- The component bounds retained by the corrected physical carrier. -/
theorem allComponentsBounded {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma)
      M.1.toFullOneLayerCMolecule :=
  M.2

/-- The no-initial-link identity retained by the bounded carrier. -/
@[simp]
theorem linkCount_eq_zero {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma) :
    M.1.1.1.data.incidence.linkCount = 0 :=
  M.1.1.2

end Definition55BoundedFullPhysicalOneLayerCMolecule

/-- Package an old bounded carrier element as a physical element when its
literal no-initial-link certificate is supplied. -/
def definition55BoundedFullPhysicalOneLayerCMoleculeOfNoInitialLinks
    {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullOneLayerCMolecule
      N ell Lambda Gamma)
    (noInitialLinks : M.1.1.data.incidence.linkCount = 0) :
    Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma :=
  ⟨⟨⟨M.1.1, noInitialLinks⟩, M.1.2⟩, M.2⟩

@[simp]
theorem definition55BoundedFullPhysicalOneLayerCMoleculeOfNoInitialLinks_val
    {N ell Lambda Gamma : ℕ}
    (M : Definition55BoundedFullOneLayerCMolecule
      N ell Lambda Gamma)
    (noInitialLinks : M.1.1.data.incidence.linkCount = 0) :
    (definition55BoundedFullPhysicalOneLayerCMoleculeOfNoInitialLinks
      M noInitialLinks).1.1.1 = M.1.1 :=
  rfl

/-- An exact duplicate-free finite enumeration of the corrected bounded
physical carrier.  Its existence remains explicit data, exactly as for the
pre-existing Lemma-5.5 enumeration. -/
abbrev Definition55PhysicalMoleculeEnumeration
    (N ell Lambda Gamma : ℕ) :=
  Definition55FiniteEnumeration
    (Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma)

/-- A bounded molecule selected by a physical Definition-5.3 event belongs
to the corrected bounded physical carrier. -/
def definition55BoundedFullPhysicalOneLayerCMoleculeOfEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition55BoundedFullOneLayerCMolecule
      N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N)
    (_hevent : Definition53TruncatedMoleculeEvent truncated M.1.1 z0)
    (noInitialLinks : M.1.1.data.incidence.linkCount = 0) :
    Definition55BoundedFullPhysicalOneLayerCMolecule
      N ell Lambda Gamma :=
  definition55BoundedFullPhysicalOneLayerCMoleculeOfNoInitialLinks M
    noInitialLinks

@[simp]
theorem definition55BoundedFullPhysicalOneLayerCMoleculeOfEvent_val
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition55BoundedFullOneLayerCMolecule
      N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N)
    (hevent : Definition53TruncatedMoleculeEvent truncated M.1.1 z0)
    (noInitialLinks : M.1.1.data.incidence.linkCount = 0) :
    (definition55BoundedFullPhysicalOneLayerCMoleculeOfEvent
      truncated M z0 hevent noInitialLinks).1.1.1 = M.1.1 :=
  rfl

/-! ## Physical exact Definition-5.7 representative carriers -/

/-- The corrected physical exact `F_Lambda` predicate.  The first conjunct
is the literal source-exact Definition-5.7 predicate; the second excludes
initial links from the dynamical carrier. -/
def Definition57PhysicalExactIsFRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) : Prop :=
  Definition57ExactIsFRepresentative parameters ell s M ∧
    M.data.incidence.linkCount = 0

/-- The corrected physical exact `F_Lambda^err` predicate, retaining the
literal unique saturated-component clause and adding only `linkCount = 0`. -/
def Definition57PhysicalExactIsFErrorRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) : Prop :=
  Definition57ExactIsFErrorRepresentative parameters ell s M ∧
    M.data.incidence.linkCount = 0

/-- The physical exact labeled set `F_Lambda`. -/
abbrev Definition57PhysicalExactF
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {M : LabeledMolecule //
    Definition57PhysicalExactIsFRepresentative parameters ell s M}

/-- The physical exact labeled set `F_Lambda^err`. -/
abbrev Definition57PhysicalExactFError
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {M : LabeledMolecule //
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s M}

/-- Fully exposed membership in the physical exact `F_Lambda` carrier. -/
theorem definition57PhysicalExact_mem_F_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) :
    Definition57PhysicalExactIsFRepresentative parameters ell s M ↔
      Definition57ExactIsFRepresentative parameters ell s M ∧
        M.data.incidence.linkCount = 0 :=
  Iff.rfl

/-- Fully exposed membership in the physical exact error carrier. -/
theorem definition57PhysicalExact_mem_FError_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) :
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s M ↔
      Definition57ExactIsFErrorRepresentative parameters ell s M ∧
        M.data.incidence.linkCount = 0 :=
  Iff.rfl

namespace Definition57PhysicalExactF

/-- Forget the physical certificate and retain the literal exact
Definition-5.7 representative. -/
def toExactF {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57PhysicalExactF parameters ell s) :
    Definition57ExactF parameters ell s :=
  ⟨M.1, M.2.1⟩

@[simp]
theorem toExactF_val {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57PhysicalExactF parameters ell s) :
    M.toExactF.1 = M.1 :=
  rfl

/-- The no-initial-link identity retained by physical `F_Lambda`. -/
@[simp]
theorem linkCount_eq_zero
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57PhysicalExactF parameters ell s) :
    M.1.data.incidence.linkCount = 0 :=
  M.2.2

end Definition57PhysicalExactF

namespace Definition57PhysicalExactFError

/-- Forget the physical certificate and retain the literal exact error
representative. -/
def toExactFError {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57PhysicalExactFError parameters ell s) :
    Definition57ExactFError parameters ell s :=
  ⟨M.1, M.2.1⟩

@[simp]
theorem toExactFError_val
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57PhysicalExactFError parameters ell s) :
    M.toExactFError.1 = M.1 :=
  rfl

/-- The no-initial-link identity retained by physical
`F_Lambda^err`. -/
@[simp]
theorem linkCount_eq_zero
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57PhysicalExactFError parameters ell s) :
    M.1.data.incidence.linkCount = 0 :=
  M.2.2

end Definition57PhysicalExactFError

/-! ## Physical retained aliases -/

/-- The physical regular retained carrier for equation (5.17): an exact
physical `F_Lambda` representative whose labels lie in `[N]`. -/
abbrev Definition510Equation517PhysicalRegularRetainedIndex
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {M : LabeledMolecule //
    Definition57PhysicalExactIsFRepresentative parameters ell s M ∧
      M.labels.labelSet ⊆ Finset.Icc 1 N}

/-- The physical error retained carrier for equation (5.17), preserving the
exact error predicate and restricting its labels to `[N]`. -/
abbrev Definition510Equation517PhysicalErrorRetainedIndex
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {M : LabeledMolecule //
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s M ∧
      M.labels.labelSet ⊆ Finset.Icc 1 N}

namespace Definition510Equation517PhysicalRegularRetainedIndex

/-- Forget the ambient-label bound and retain the physical exact
`F_Lambda` representative. -/
def toPhysicalExactF
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition510Equation517PhysicalRegularRetainedIndex
      N ell s parameters) :
    Definition57PhysicalExactF parameters ell s :=
  ⟨M.1, M.2.1⟩

@[simp]
theorem toPhysicalExactF_val
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition510Equation517PhysicalRegularRetainedIndex
      N ell s parameters) :
    M.toPhysicalExactF.1 = M.1 :=
  rfl

/-- The retained molecule has no initial links. -/
@[simp]
theorem linkCount_eq_zero
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition510Equation517PhysicalRegularRetainedIndex
      N ell s parameters) :
    M.1.data.incidence.linkCount = 0 :=
  M.2.1.2

/-- The retained molecule uses only labels in the ambient one-based
particle set `[N]`. -/
theorem labels_subset
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition510Equation517PhysicalRegularRetainedIndex
      N ell s parameters) :
    M.1.labels.labelSet ⊆ Finset.Icc 1 N :=
  M.2.2

end Definition510Equation517PhysicalRegularRetainedIndex

namespace Definition510Equation517PhysicalErrorRetainedIndex

/-- Forget the ambient-label bound and retain the physical exact error
representative. -/
def toPhysicalExactFError
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition510Equation517PhysicalErrorRetainedIndex
      N ell s parameters) :
    Definition57PhysicalExactFError parameters ell s :=
  ⟨M.1, M.2.1⟩

@[simp]
theorem toPhysicalExactFError_val
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition510Equation517PhysicalErrorRetainedIndex
      N ell s parameters) :
    M.toPhysicalExactFError.1 = M.1 :=
  rfl

/-- The retained error molecule has no initial links. -/
@[simp]
theorem linkCount_eq_zero
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition510Equation517PhysicalErrorRetainedIndex
      N ell s parameters) :
    M.1.data.incidence.linkCount = 0 :=
  M.2.1.2

/-- The retained error molecule uses only labels in `[N]`. -/
theorem labels_subset
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition510Equation517PhysicalErrorRetainedIndex
      N ell s parameters) :
    M.1.labels.labelSet ⊆ Finset.Icc 1 N :=
  M.2.2

end Definition510Equation517PhysicalErrorRetainedIndex

end

end Boltzmann.HardSphere
