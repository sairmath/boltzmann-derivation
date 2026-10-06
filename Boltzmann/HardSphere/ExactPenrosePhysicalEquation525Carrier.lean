module

public import Boltzmann.HardSphere.ExactPenroseNoInitialLinkPreservation
public import Boltzmann.HardSphere.ExactPenrosePhysicalOneLayerCarriers
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Physical raw carrier for equation (5.25)

The penultimate line of equation (5.25) ranges over a bounded full
one-layer C-molecule, a selected Penrose forest, and an admissible creation
order.  In the Section-5.1--5.2 dynamics the base molecule has no initial
links, so the corrected base carrier is
`Definition55BoundedFullPhysicalOneLayerCMolecule`.

The forest, chronological schedule, and certified creation trace below are
formed over the exact pre-existing full one-layer molecule obtained by
forgetting only the physical and boundedness certificates.  A schedule and
trace remain witnesses in `Prop`; neither becomes a coordinate of the
created target.

The proof of Proposition 5.10 additionally fixes the intrinsic root-label
set to `[s]` immediately after equation (5.18).  The established carrier in
this file predates that restriction and uses `s` only for the rooted Penrose
selection, so it is deliberately broad.  The additive paper-facing subtype
is defined in `ExactPenrosePhysicalEquation525PaperRootCarrier`.

Raw finite carrier names are presentation data.  The last-line target is
therefore quotiented by complete molecule isomorphisms preserving every
physical particle label.  This file defines only the raw source, the raw
created representative, and the created quotient class.  It does not put a
setoid on source presentations and asserts no injectivity or bijection.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Physical source presentations -/

/-- The corrected physical base in equation (5.25): a bounded full-label
one-layer C-molecule with no initial links. -/
abbrev Definition510Equation525PhysicalBase
    (N ell : ℕ) (parameters : Definition57Parameters) :=
  Definition55BoundedFullPhysicalOneLayerCMolecule
    N ell parameters.Lambda parameters.Gamma

/-- The exact old full-label molecule on which the Penrose forest and every
creation trace are formed.  This projection constructs no replacement
molecule and changes no finite carrier. -/
def definition510Equation525PhysicalUnderlyingBase
    {N ell : ℕ} {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    Definition55FullOneLayerCMolecule N ell :=
  base.1.toFullOneLayerCMolecule

@[simp]
theorem definition510Equation525PhysicalUnderlyingBase_val
    {N ell : ℕ} {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    (definition510Equation525PhysicalUnderlyingBase base).1 =
      base.1.1.1 :=
  rfl

/-- The underlying old full-label base retains the physical base's explicit
zero-initial-link certificate. -/
@[simp]
theorem definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero
    {N ell : ℕ} {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    (definition510Equation525PhysicalUnderlyingBase base).1.data.incidence.linkCount =
      0 :=
  Definition55BoundedFullPhysicalOneLayerCMolecule.linkCount_eq_zero base

/-- Proposition-valued realizability of a target created from a physical
base and one selected Penrose forest.  The schedule and certified trace are
existential witnesses over the literal underlying full-label base. -/
def Definition510Equation525PhysicalSelectionCreationRealized
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda)
    (target : LabeledMolecule) : Prop :=
  ∃ schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase base) F.1,
    Nonempty (Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase base)
      F.1 schedule target)

/-- Every target realized from a physical base has no initial links.
This follows by exact preservation along the stored creation trace and the
independent physical certificate on the base. -/
theorem definition510Equation525PhysicalSelectionCreationRealized_linkCount_eq_zero
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {base : Definition510Equation525PhysicalBase N ell parameters}
    {s_le_N : s ≤ N}
    {F : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda}
    {target : LabeledMolecule}
    (realized : Definition510Equation525PhysicalSelectionCreationRealized
      base s_le_N F target) :
    target.data.incidence.linkCount = 0 := by
  rcases realized with ⟨schedule, ⟨trace⟩⟩
  exact trace.target_linkCount_eq_base.trans
    (definition510Equation525PhysicalUnderlyingBase_linkCount_eq_zero base)

/-- A target chosen for a fixed physical base and selected forest.  Its
creation order and trace remain propositionally truncated in the subtype
predicate. -/
abbrev Definition510Equation525PhysicalOrderedCreationTarget
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest
      (definition510Equation525PhysicalUnderlyingBase base)
      s_le_N parameters.Lambda) :=
  {target : LabeledMolecule //
    Definition510Equation525PhysicalSelectionCreationRealized
      base s_le_N F target}

/-- The broad raw physical source presentation underlying the penultimate
line of (5.25).  It records a physical bounded base, a selected forest on
that base, and the created target determined by a proposition-valued
schedule/trace certificate.  The paper's additional intrinsic root condition
`r(M) = [s]` is imposed by the later paper-root subtype. -/
abbrev Definition510Equation525PhysicalSourceRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  Σ base : Definition510Equation525PhysicalBase N ell parameters,
    Σ F : Definition510SelectionForest
        (definition510Equation525PhysicalUnderlyingBase base)
        s_le_N parameters.Lambda,
      Definition510Equation525PhysicalOrderedCreationTarget
        base s_le_N F

/-! ## Created representatives and quotient classes -/

/-- A labeled molecule is a physical created representative exactly when
some raw physical source presentation admits a certified creation trace
with that literal target. -/
def Definition510Equation525PhysicalCreatedPredicate
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) (target : LabeledMolecule) : Prop :=
  ∃ base : Definition510Equation525PhysicalBase N ell parameters,
    ∃ F : Definition510SelectionForest
        (definition510Equation525PhysicalUnderlyingBase base)
        s_le_N parameters.Lambda,
      Definition510Equation525PhysicalSelectionCreationRealized
        base s_le_N F target

/-- Every raw created representative has no initial links. -/
theorem definition510Equation525PhysicalCreatedPredicate_linkCount_eq_zero
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {target : LabeledMolecule}
    (created : Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N target) :
    target.data.incidence.linkCount = 0 := by
  rcases created with ⟨base, F, realized⟩
  exact
    definition510Equation525PhysicalSelectionCreationRealized_linkCount_eq_zero
      (base := base) (F := F) realized

/-- A raw last-line created target of equation (5.25).  Forests, schedules,
and traces occur only in its proposition-valued membership certificate. -/
abbrev Definition510Equation525PhysicalCreatedRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  {target : LabeledMolecule //
    Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N target}

namespace Definition510Equation525PhysicalCreatedRepresentative

/-- The no-initial-link property exposed on every created representative. -/
@[simp]
theorem linkCount_eq_zero
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    target.1.data.incidence.linkCount = 0 :=
  definition510Equation525PhysicalCreatedPredicate_linkCount_eq_zero
    target.2

end Definition510Equation525PhysicalCreatedRepresentative

/-- Physical-label-preserving equivalence restricted to created
equation-(5.25) representatives. -/
abbrev definition510Equation525PhysicalCreatedRepresentativeSetoid
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  physicalRepresentativeSetoid
    (Definition510Equation525PhysicalCreatedPredicate
      N ell s parameters s_le_N)

/-- The broad physical last-line carrier underlying equation (5.25): created
molecules modulo complete carrier renaming preserving every particle label.
Its paper-root subcarrier imposes the omitted condition `r(M) = [s]`. -/
abbrev Definition510Equation525PhysicalCreatedClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  Quotient
    (definition510Equation525PhysicalCreatedRepresentativeSetoid
      N ell s parameters s_le_N)

/-- Send a raw created representative to its canonical physical class. -/
def definition510Equation525PhysicalCreatedClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N :=
  Quotient.mk _ target

/-- Equality of canonical created classes is exactly existence of a
complete all-label-preserving molecule isomorphism. -/
theorem definition510Equation525PhysicalCreatedClass_eq_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalCreatedClass first =
        definition510Equation525PhysicalCreatedClass second ↔
      PhysicalLabeledMoleculeEquivalent first.1 second.1 := by
  exact Quotient.eq_iff_equiv

/-! ## Forgetting source presentations -/

/-- Forget the physical base and selected forest, retaining only the raw
created representative. -/
def definition510Equation525PhysicalForget
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N →
      Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N
  | ⟨base, F, target⟩ =>
      ⟨target.1, ⟨base, F, target.2⟩⟩

/-- The raw forgetful map is surjective by the exact image predicate used
to define created representatives. -/
theorem definition510Equation525PhysicalForget_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Surjective
      (definition510Equation525PhysicalForget
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  rintro ⟨target, base, F, realized⟩
  exact ⟨⟨base, F, ⟨target, realized⟩⟩, rfl⟩

/-- Forget a raw source presentation directly to the physical created
quotient class. -/
def definition510Equation525PhysicalForgetClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N :=
  definition510Equation525PhysicalCreatedClass
    (definition510Equation525PhysicalForget source)

/-- Every physical created class has a raw source presentation.  This is
surjectivity onto an image-defined representative subtype followed by the
canonical quotient map; it contains no source-uniqueness assertion. -/
theorem definition510Equation525PhysicalForgetClass_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Surjective
      (definition510Equation525PhysicalForgetClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  intro targetClass
  refine Quotient.inductionOn targetClass ?_
  intro target
  rcases definition510Equation525PhysicalForget_surjective target with
    ⟨source, hsource⟩
  refine ⟨source, ?_⟩
  change definition510Equation525PhysicalCreatedClass
      (definition510Equation525PhysicalForget source) =
    definition510Equation525PhysicalCreatedClass target
  rw [hsource]

end

end Boltzmann.HardSphere
