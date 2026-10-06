module

public import Boltzmann.HardSphere.ExactPenroseEquation517SubsetLocalEmpty

/-!
# Empty molecule carriers for the subset-local equation (5.6)

When the active particle subset is empty, the printed equation-(5.6) family
has zero connected components.  This file constructs the corresponding
literal empty one-layer labeled C-molecule and its zero-member unordered and
indexed component families.

All five internal incidence carriers have cardinality zero.  The stored
physical layer window is still the singleton layer `ell`, as required by the
one-layer molecule interface; every incidence, path, layer-compatibility,
and initial-link condition is therefore vacuous.  The construction supplies
existence only.  Uniqueness of every empty representative, and hence an
exact singleton enumeration of the complete empty-molecule carrier, is a
separate theorem and is not asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Empty finite identity carriers -/

/-- Eliminate an identity in a carrier whose stored cardinality is zero. -/
def definition510Equation517EmptyIdentityElim
    {kind : CarrierKind} {alpha : Sort*} : Identity kind 0 → alpha :=
  fun identity ↦ Fin.elim0 identity.val

/-- Eliminate a one-based component label in the empty interval `[0]`. -/
def definition510Equation517EmptyComponentLabelElim
    {alpha : Sort*} : Definition55ComponentLabel 0 → alpha := by
  intro label
  have hrange := Finset.mem_Icc.mp label.2
  omega

/-! ## The literal empty molecule -/

/-- Raw incidence data with no atoms, edges, ports, particle lines, or
initial-link identities. -/
def definition510Equation517EmptyRawIncidence : RawIncidence where
  atomCount := 0
  edgeCount := 0
  portCount := 0
  lineCount := 0
  linkCount := 0
  atomKind := definition510Equation517EmptyIdentityElim
  edgeForm := definition510Equation517EmptyIdentityElim
  portEdge := definition510Equation517EmptyIdentityElim
  portAtom := definition510Equation517EmptyIdentityElim
  portSide := definition510Equation517EmptyIdentityElim
  lineOfEdge := definition510Equation517EmptyIdentityElim

/-- The empty incidence carrier placed on the singleton physical layer
`ell`. -/
def definition510Equation517EmptyLayerData (ell : ℕ) :
    LayerData definition510Equation517EmptyRawIncidence where
  bounds := ⟨ell, ell, le_rfl⟩
  atomLayer := definition510Equation517EmptyIdentityElim
  startLayer := definition510Equation517EmptyIdentityElim
  finishLayer := definition510Equation517EmptyIdentityElim

/-- There are no initial-link identities on the empty incidence carrier. -/
def definition510Equation517EmptyInitialLinkData :
    InitialLinkData definition510Equation517EmptyRawIncidence where
  linkEnds := definition510Equation517EmptyIdentityElim

/-- Complete stored data of the empty molecule at physical layer `ell`. -/
def definition510Equation517EmptyMoleculeData (ell : ℕ) : MoleculeData where
  incidence := definition510Equation517EmptyRawIncidence
  layers := definition510Equation517EmptyLayerData ell
  links := definition510Equation517EmptyInitialLinkData

/-- Every Definition-3.1 well-formedness clause is vacuous on the literal
empty carrier. -/
theorem definition510Equation517EmptyMoleculeData_wellFormed (ell : ℕ) :
    (definition510Equation517EmptyMoleculeData ell).WellFormed where
  linePathWellFormed :=
    { bondOrientation :=
        { bottomPort_card := fun edge ↦
            definition510Equation517EmptyIdentityElim edge
          topPort_card := fun edge ↦
            definition510Equation517EmptyIdentityElim edge }
      nonemptyEndArity := fun edge ↦
        definition510Equation517EmptyIdentityElim edge
      emptyEndArity := fun edge ↦
        definition510Equation517EmptyIdentityElim edge
      lineEnds :=
        { bottomEnd_card := fun line ↦
            definition510Equation517EmptyIdentityElim line
          topEnd_card := fun line ↦
            definition510Equation517EmptyIdentityElim line }
      formsPath := fun line ↦
        definition510Equation517EmptyIdentityElim line }
  atomsHaveTwoTopPorts := fun atom ↦
    definition510Equation517EmptyIdentityElim atom
  atomsHaveTwoBottomPorts := fun atom ↦
    definition510Equation517EmptyIdentityElim atom
  parentAcyclic := fun atom ↦
    definition510Equation517EmptyIdentityElim atom
  layerWellFormed :=
    { parentLayersMonotone := fun {parent} ↦
        definition510Equation517EmptyIdentityElim parent
      atomsWithinLifespans := fun {atom} ↦
        definition510Equation517EmptyIdentityElim atom }
  initialLinkWellFormed :=
    { linkEnds_injective := fun first ↦
        definition510Equation517EmptyIdentityElim first
      ellLo_eq_one := fun link ↦
        definition510Equation517EmptyIdentityElim link
      endpoints_start_at_one := fun link ↦
        definition510Equation517EmptyIdentityElim link }

/-- The unique empty function is an injective natural-number labeling of the
zero particle-line carrier. -/
def definition510Equation517EmptyLineLabeling (ell : ℕ) :
    LineLabeling
      (definition510Equation517EmptyMoleculeData ell).incidence ℕ where
  toEmbedding :=
    { toFun := definition510Equation517EmptyIdentityElim
      inj' := fun first ↦
        definition510Equation517EmptyIdentityElim first }

/-- The literal empty labeled molecule at the one-layer window `{ell}`. -/
def definition510Equation517EmptyLabeledMolecule (ell : ℕ) :
    LabeledMolecule where
  data := definition510Equation517EmptyMoleculeData ell
  wellFormed := definition510Equation517EmptyMoleculeData_wellFormed ell
  labels := definition510Equation517EmptyLineLabeling ell

@[simp]
theorem definition510Equation517EmptyLabeledMolecule_labelSet (ell : ℕ) :
    (definition510Equation517EmptyLabeledMolecule ell).labels.labelSet = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨label, hlabel⟩
  obtain ⟨line, _⟩ :=
    (LineLabeling.mem_labelSet
      (definition510Equation517EmptyLabeledMolecule ell).labels label).mp
      hlabel
  exact definition510Equation517EmptyIdentityElim line

/-- The empty molecule has no O-atoms and is therefore a C-molecule. -/
theorem definition510Equation517EmptyLabeledMolecule_isCMolecule (ell : ℕ) :
    (definition510Equation517EmptyLabeledMolecule ell).data.IsCMolecule :=
  fun atom ↦ definition510Equation517EmptyIdentityElim atom

/-- The empty molecule's stored physical layer window is exactly `{ell}`. -/
@[simp]
theorem definition510Equation517EmptyLabeledMolecule_isSingleLayerAt
    (ell : ℕ) :
    Definition57IsSingleLayerAt ell
      (definition510Equation517EmptyLabeledMolecule ell) :=
  ⟨rfl, rfl⟩

/-- Every exact cluster bound holds vacuously because a molecule with no raw
edges has no exact deleted cluster. -/
theorem definition510Equation517EmptyLabeledMolecule_bounded
    (ell : ℕ) (parameters : Definition57Parameters) :
    Definition57ExactEveryClusterWithinBounds parameters
      (definition510Equation517EmptyLabeledMolecule ell) := by
  intro cluster
  refine Quotient.inductionOn cluster ?_
  intro edge
  exact definition510Equation517EmptyIdentityElim edge

/-! ## The active-subset and zero-component carriers -/

/-- The empty labeled molecule packaged on the literal empty active subset
of the original ambient particle carrier. -/
def definition510Equation517EmptySubsetLocalOneLayerCMolecule
    (N ell : ℕ) (parameters : Definition57Parameters) (ell_positive : 1 ≤ ell) :
    Definition510Equation517SubsetLocalOneLayerCMolecule
      N ell parameters ∅ where
  molecule := definition510Equation517EmptyLabeledMolecule ell
  layer_positive := ell_positive
  singleLayer := definition510Equation517EmptyLabeledMolecule_isSingleLayerAt ell
  isCMolecule := definition510Equation517EmptyLabeledMolecule_isCMolecule ell
  bounded := definition510Equation517EmptyLabeledMolecule_bounded ell parameters
  labels_eq_active := by
    rw [definition510Equation517EmptyLabeledMolecule_labelSet]
    simp [definition510Equation517ParticleSubsetLabelSet]

/-- A complete-molecule component of the empty molecule cannot exist. -/
def definition510Equation517EmptyMoleculeComponentElim
    {ell : ℕ} {alpha : Sort*} :
    (definition510Equation517EmptyLabeledMolecule ell).data.incidence.MoleculeComponent →
      alpha := by
  intro component
  have hfalse : False := by
    refine Quotient.inductionOn component ?_
    intro edge
    exact definition510Equation517EmptyIdentityElim edge
  exact hfalse.elim

/-- The exact zero-member unordered component family carried by the empty
active-subset molecule. -/
def definition510Equation517EmptySubsetLocalUnorderedComponentFamily
    (N ell : ℕ) (parameters : Definition57Parameters) (ell_positive : 1 ≤ ell)
    (IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters ∅) :
    Definition510Equation517SubsetLocalUnorderedComponentFamily
      N ell parameters ∅ 0 IsComponent where
  ambient := definition510Equation517EmptySubsetLocalOneLayerCMolecule
    N ell parameters ell_positive
  members := ∅
  card_members := rfl
  componentEquiv :=
    { toFun := fun member ↦
        False.elim (Finset.notMem_empty member.1 member.2)
      invFun := definition510Equation517EmptyMoleculeComponentElim
      left_inv := fun member ↦
        False.elim (Finset.notMem_empty member.1 member.2)
      right_inv := fun component ↦
        definition510Equation517EmptyMoleculeComponentElim component }
  realizesComponent := fun member ↦
    False.elim (Finset.notMem_empty member.1 member.2)
  member_connected := fun member ↦
    False.elim (Finset.notMem_empty member.1 member.2)
  particleSet_nonempty := fun member ↦
    False.elim (Finset.notMem_empty member.1 member.2)
  particleSets_disjoint := fun first ↦
    False.elim (Finset.notMem_empty first.1 first.2)
  particleSets_cover := by simp
  member_bounded := fun member ↦
    False.elim (Finset.notMem_empty member.1 member.2)
  componentCount_le_activeParticleCount := by simp

/-- A one-based indexed presentation of the exact zero-member unordered
family.  Both the source label carrier and target member subtype are empty. -/
def definition510Equation517EmptySubsetLocalIndexedComponentFamily
    (N ell : ℕ) (parameters : Definition57Parameters) (ell_positive : 1 ≤ ell)
    (IsComponent :
      Definition510Equation517SubsetLocalComponentRealizationPredicate
        N ell parameters ∅) :
    Definition510Equation517SubsetLocalIndexedComponentFamily
      (k := 0) IsComponent where
  unordered :=
    definition510Equation517EmptySubsetLocalUnorderedComponentFamily
      N ell parameters ell_positive IsComponent
  memberEquiv :=
    { toFun := definition510Equation517EmptyComponentLabelElim
      invFun := fun member ↦
        False.elim (Finset.notMem_empty member.1 member.2)
      left_inv := fun label ↦
        definition510Equation517EmptyComponentLabelElim label
      right_inv := fun member ↦
        False.elim (Finset.notMem_empty member.1 member.2) }

end

end Boltzmann.HardSphere
