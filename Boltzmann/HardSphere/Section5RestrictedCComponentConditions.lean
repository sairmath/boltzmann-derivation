module

public import Boltzmann.HardSphere.Section5RestrictedCComponentEvents

/-!
# Original component conditions in the restricted C chart

The component correspondence is the existing exact restriction equivalence.
Actual pair-union no-cross events and BODY events agree on one local input
set before all frozen ambient coordinates. This gives the full original
component support, including the empty selected region.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ}

/-- The two original canonical components with their existing disjointness proof. -/
def canonicalCComponentPair (base : Definition55FullOneLayerCMolecule N ell)
    (first second : base.1.data.incidence.MoleculeComponent) (different : first ≠ second) :
    Definition53DisjointMoleculePair N ell where
  first := definition55CanonicalComponentMolecule base first
  second := definition55CanonicalComponentMolecule base second
  particleSets_disjoint := by
    let names := definition55AmbientComponentEnumeration base
    have disjoint := (definition55CanonicalIndexedComponentFamily base).particleSets_disjoint
      (names.symm first) (names.symm second) (names.symm.injective.ne different)
    change Disjoint (definition55CanonicalComponentMolecule base (names (names.symm first))).particleSet
      (definition55CanonicalComponentMolecule base (names (names.symm second))).particleSet at disjoint
    simpa only [Equiv.apply_symm_apply] using disjoint

variable (base : Definition55FullOneLayerCMolecule N ell)
  (selected : Finset base.1.data.incidence.MoleculeComponent)

abbrev RestrictedCComponentLabel := Definition55ComponentLabel
  (definition55AmbientComponentCount (restrictedNormalizedCBase base selected))

/-- The existing local family labels enumerate precisely the selected original components. -/
def restrictedCComponentLabelEquiv : RestrictedCComponentLabel base selected ≃ {component // component ∈ selected} :=
  (definition55AmbientComponentEnumeration (restrictedNormalizedCBase base selected)).trans
    (restrictedCComponentEquiv base selected)

/-- A local family label read at the exact original component. -/
abbrev restrictedCOriginalComponent (index : RestrictedCComponentLabel base selected) :=
  (restrictedCComponentLabelEquiv base selected index).1

theorem restrictedCOriginalComponent_injective : Function.Injective (restrictedCOriginalComponent base selected) := by
  intro first second same
  exact (restrictedCComponentLabelEquiv base selected).injective (Subtype.ext same)

/-- The actual original pair corresponding to two distinct local component labels. -/
def restrictedCOriginalPair (first second : RestrictedCComponentLabel base selected) (different : first ≠ second) :
    Definition53DisjointMoleculePair N ell :=
  canonicalCComponentPair base (restrictedCOriginalComponent base selected first)
    (restrictedCOriginalComponent base selected second)
    ((restrictedCOriginalComponent_injective base selected).ne different)

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)

/-- ALL local pair-union no-cross events are the SAME original selected
pair events on one local full-input set, before every frozen complement. -/
theorem ae_restrictedCComponent_noCross :
    ∀ᵐ localInput : Definition51FullConfiguration d
      (actualSubsetParticleCount (restrictedCBaseMolecule base selected).particleSet) ∂volume,
      ∀ originalInput : Definition51FullConfiguration d N,
      actualSubsetPhysicalChart (restrictedCBaseMolecule base selected).particleSet
        (definition51RestrictConfiguration (restrictedCBaseMolecule base selected).particleSet originalInput) = localInput →
      ∀ (first second : RestrictedCComponentLabel base selected) (different : first ≠ second) (tau : ℝ≥0),
        NoCrossCollision hd positive Lambda Gamma tau
            ((definition55CanonicalIndexedComponentFamily (restrictedNormalizedCBase base selected)).pair first second different) localInput ↔
          NoCrossCollision hd positive Lambda Gamma tau (restrictedCOriginalPair base selected first second different) originalInput := by
  have pairs : ∀ᵐ localInput : Definition51FullConfiguration d
      (actualSubsetParticleCount (restrictedCBaseMolecule base selected).particleSet) ∂volume,
      ∀ (first second : RestrictedCComponentLabel base selected) (different : first ≠ second),
      ∀ originalInput : Definition51FullConfiguration d N,
      actualSubsetPhysicalChart (restrictedCBaseMolecule base selected).particleSet
        (definition51RestrictConfiguration (restrictedCBaseMolecule base selected).particleSet originalInput) = localInput →
      ∀ tau : ℝ≥0,
        NoCrossCollision hd positive Lambda Gamma tau
            ((definition55CanonicalIndexedComponentFamily (restrictedNormalizedCBase base selected)).pair first second different) localInput ↔
          NoCrossCollision hd positive Lambda Gamma tau (restrictedCOriginalPair base selected first second different) originalInput := by
    apply ae_all_iff.mpr
    intro first
    apply ae_all_iff.mpr
    intro second
    by_cases different : first ≠ second
    · let names := definition55AmbientComponentEnumeration (restrictedNormalizedCBase base selected)
      filter_upwards [ae_pairDataIso_noCross_fullInputs hd positive Lambda Gamma
        (source := (definition55CanonicalIndexedComponentFamily (restrictedNormalizedCBase base selected)).pair first second different)
        (target := restrictedCOriginalPair base selected first second different)
        (restrictedCComponentDataIso base selected (names first))
        (restrictedCComponentDataIso base selected (names second))] with localInput comparison
      intro _ originalInput inputs tau
      exact comparison originalInput
        (restrictedCComponent_phases base selected localInput originalInput inputs (names first))
        (restrictedCComponent_phases base selected localInput originalInput inputs (names second)) tau
    · exact Filter.Eventually.of_forall (fun _ impossible => (different impossible).elim)
  filter_upwards [pairs] with localInput comparison
  intro originalInput inputs first second different tau
  exact comparison first second different originalInput inputs tau

/-- The complete original selected component support, indexed once through
the exact local component labels for later finite product reindexing. -/
def restrictedCOriginalConditions (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) : Prop :=
  (∀ index : RestrictedCComponentLabel base selected,
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau
      (definition55CanonicalComponentMolecule base (restrictedCOriginalComponent base selected index)) initial) ∧
  ∀ (first second : RestrictedCComponentLabel base selected) (different : first ≠ second),
    NoCrossCollision hd positive Lambda Gamma tau (restrictedCOriginalPair base selected first second different) initial

/-- The complete original selected component conditions are equivalent
to the actual normalized C molecule BODY event, with no supplied event,
isolation, or dynamics-equivalence premise. -/
theorem ae_restrictedC_event_iff_originalConditions (tau : PositiveLayerWidth) :
    ∀ᵐ localInput : Definition51FullConfiguration d
      (actualSubsetParticleCount (restrictedCBaseMolecule base selected).particleSet) ∂volume,
      ∀ originalInput : Definition51FullConfiguration d N,
      actualSubsetPhysicalChart (restrictedCBaseMolecule base selected).particleSet
        (definition51RestrictConfiguration (restrictedCBaseMolecule base selected).particleSet originalInput) = localInput →
      (actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 (restrictedNormalizedCBase base selected).1 localInput ↔
        restrictedCOriginalConditions base selected hd positive Lambda Gamma tau.1 originalInput) := by
  filter_upwards [ae_restrictedCComponent_events base selected hd positive Lambda Gamma,
    ae_restrictedCComponent_noCross base selected hd positive Lambda Gamma,
    ae_actualAmbientEvent_iff_componentConditions hd positive Lambda Gamma tau
      (definition55CanonicalIndexedComponentFamily (restrictedNormalizedCBase base selected))]
    with localInput events pairs ambient
  intro originalInput inputs
  rw [ambient]
  change ((∀ index, _) ∧ ∀ first second different, _) ↔ ((∀ index, _) ∧ ∀ first second different, _)
  apply and_congr
  · apply forall_congr'
    intro index
    exact events originalInput inputs
      (definition55AmbientComponentEnumeration (restrictedNormalizedCBase base selected) index) tau.1
  · apply forall_congr'
    intro first
    apply forall_congr'
    intro second
    apply forall_congr'
    intro different
    exact pairs originalInput inputs first second different tau.1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
