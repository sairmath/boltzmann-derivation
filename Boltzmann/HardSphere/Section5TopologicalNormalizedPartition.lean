module

public import Boltzmann.HardSphere.Section5TopologicalPhysicalUniqueness
public import Boltzmann.HardSphere.Section5ActualAECanonicalBounded
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation52

/-!
# The actual body-event partition with one fixed root marking

The physical summation convention uses free ends and no extra summation
over root markings. Here the single complete marking [N] is fixed. Every
actual input has a representative in this carrier by the already proved
canonical existence and original component caps. Actual same-input uniqueness
and physical event transport give a unique class and a summable indicator
partition. No total dynamics certificate or uniqueness premise is supplied.

This is the Definition 5.3 body event on the stated fixed-marking carrier.
It is not a partition for the separate stronger Footnote-7 witness or for
the old unrestricted decorated carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Original component bounds and free ends, with the single marking [N]. -/
abbrev NormalizedPhysicalCRepresentative (N ell Lambda Gamma : ℕ) :=
  {M : Definition55BoundedFullPhysicalOneLayerCMolecule N ell Lambda Gamma //
    M.1.1.1.data.IsFull ∧ ∀ line, M.1.1.1.data.layers.IsRootLine line}

/-- Complete physical renaming on the fixed-marking carrier. -/
def normalizedPhysicalCSetoid (N ell Lambda Gamma : ℕ) :
    Setoid (NormalizedPhysicalCRepresentative N ell Lambda Gamma) where
  r first second := Nonempty (PhysicalLabeledMoleculeIso
    (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled first.1)
    (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled second.1))
  iseqv := ⟨fun _ => ⟨PhysicalLabeledMoleculeIso.refl _⟩,
    fun ⟨iso⟩ => ⟨iso.symm⟩, fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

/-- On this single marking, the relation is exactly the existing paper
isomorphism relation: every physical line is a root line. -/
theorem normalizedPhysicalC_equivalent_iff_paper
    {N ell Lambda Gamma : ℕ} (first second : NormalizedPhysicalCRepresentative N ell Lambda Gamma) :
    (normalizedPhysicalCSetoid N ell Lambda Gamma).r first second ↔
      Definition55BoundedFullPhysicalOneLayerCMoleculeEquivalent first.1 second.1 := by
  constructor
  · rintro ⟨iso⟩
    exact ⟨iso.toLabeledMoleculeIso⟩
  · rintro ⟨iso⟩
    exact ⟨⟨iso.dataIso, fun line => iso.rootLabel_map line (first.2.2 line)⟩⟩

/-- One index per paper class with the single complete marking fixed. -/
abbrev NormalizedPhysicalCClass (N ell Lambda Gamma : ℕ) :=
  Quotient (normalizedPhysicalCSetoid N ell Lambda Gamma)

/-- The actual body event descends pointwise to these original classes. -/
def normalizedPhysicalCClassEvent
    {d N ell Lambda Gamma : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma) : Prop :=
  Quotient.liftOn moleculeClass (fun M : NormalizedPhysicalCRepresentative N ell Lambda Gamma =>
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M.1.1.1.1 initial)
    (fun _ _ ⟨iso⟩ => propext
      (actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau iso.dataIso
        (fun line => Subtype.ext (iso.label_map line)) initial))

/-- Existing actual canonical existence and component caps, combined with
actual physical uniqueness, select exactly one fixed-marking paper class
on one full physical-input conull set. -/
theorem ae_existsUnique_normalizedPhysicalCClass
    {d N ell Lambda Gamma : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth) (ellPositive : 1 ≤ ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∃! moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma,
        normalizedPhysicalCClassEvent hd positive tau.1 initial moleculeClass := by
  filter_upwards [ae_exists_boundedFullPhysical_topologicalMolecule (N := N)
    hd positive Lambda Gamma capPositive tau] with initial existsM
  obtain ⟨M, full, roots, event⟩ := existsM ell ellPositive
  let representative : NormalizedPhysicalCRepresentative N ell Lambda Gamma := ⟨M, full, roots⟩
  let selected : NormalizedPhysicalCClass N ell Lambda Gamma := Quotient.mk _ representative
  refine ⟨selected, event, ?_⟩
  intro other
  refine Quotient.inductionOn other ?_
  intro candidate candidateEvent
  have sets : candidate.1.1.1.1.particleSet = M.1.1.1.particleSet :=
    candidate.1.1.particleSet_eq.trans M.1.particleSet_eq.symm
  obtain ⟨iso, labels⟩ := actualTopologicalMoleculeEvent_normalized_unique hd positive Lambda Gamma tau.1
    sets candidate.2.1 full candidate.1.1.linkCount_eq_zero M.1.linkCount_eq_zero
    candidate.2.2 roots candidateEvent event
  apply Quotient.sound
  exact ⟨⟨iso, fun line => congrArg Subtype.val (labels line)⟩⟩

/-- The actual class indicator series is summable and equals one. Its
support is the proved unique class, so no finite-enumeration, summability
or partition hypothesis is inserted. Root markings are not summed over. -/
theorem ae_normalizedPhysicalCClass_indicator_sum
    {d N ell Lambda Gamma : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth) (ellPositive : 1 ≤ ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      Summable (fun moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma =>
        if normalizedPhysicalCClassEvent hd positive tau.1 initial moleculeClass then (1 : ℝ) else 0) ∧
      (∑' moleculeClass : NormalizedPhysicalCClass N ell Lambda Gamma,
        if normalizedPhysicalCClassEvent hd positive tau.1 initial moleculeClass then (1 : ℝ) else 0) = 1 := by
  filter_upwards [ae_existsUnique_normalizedPhysicalCClass (N := N) (Gamma := Gamma)
    hd positive capPositive tau ellPositive] with initial selected
  obtain ⟨moleculeClass, event, unique⟩ := selected
  have outside (other : NormalizedPhysicalCClass N ell Lambda Gamma) (different : other ≠ moleculeClass) :
      (if normalizedPhysicalCClassEvent hd positive tau.1 initial other then (1 : ℝ) else 0) = 0 :=
    ite_eq_right (fun active => different (unique other active))
  constructor
  · apply summable_of_hasFiniteSupport
    apply (Set.finite_singleton moleculeClass).subset
    intro other nonzero
    by_contra different
    exact nonzero (outside other different)
  · rw [tsum_eq_single moleculeClass outside, ite_eq_left event]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
