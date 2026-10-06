module

public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge

/-!
# Arbitrary-root and first-layer regular-F bridge

Definition 5.7, printed page 41, states its one-layer regular class with the
initial root-label set `[s]`.  In the multi-layer reconstruction surrounding
equation (5.88), printed pages 57--58, the paper explicitly replaces `[s]`
by the fixed literal set `H_ell`.  This module makes that replacement without
adding a cardinality, nonemptiness, or normalization condition and gives an
explicit identity-on-molecule equivalence at `[s]`.

The corrected Definition-3.20 regular predicate instead describes a molecule
on the whole interval from layer `1` through its terminal layer.  The
strongest same-molecule bridge is consequently the first-layer forgetful
map proved below.  It preserves the arbitrary literal root set and transports
the complete exact component, cluster, recollision, and auxiliary-forest
clauses through the canonical one-layer carrier bridge.

The general comparison in (5.88) is not a predicate cast on one molecule.  It
requires a dependent sequence of induced one-layer representatives, adjacent
root-line identifications, and a global gluing construction.  The final two
theorems prove that any same-molecule intersection forces both terminal layer
indices to be `1`; no multi-layer quotient equivalence, enumeration, or
integral formula is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Literal arbitrary-root Definition-5.7 carrier -/

/-- The exact Definition-5.7 common conditions with an arbitrary literal
root-label set.  Every other source clause and dependent carrier is unchanged.
-/
def Definition57ExactCommonRepresentativeConditionsAtRoot
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ)
    (M : LabeledMolecule) : Prop :=
  1 ≤ ell ∧
    Definition57IsSingleLayerAt ell M ∧
    M.labels.rootLabelSet M.data.layers = H ∧
    (∀ component : Definition57ExactComponent M,
      Definition57ExactComponentContainsRoot M component) ∧
    Definition57ExactEveryClusterWithinBounds parameters M ∧
    Definition57ExactClusterGraphIsForest M

/-- The exact regular Definition-5.7 predicate with an arbitrary literal
root-label set. -/
def Definition57ExactIsFRepresentativeAtRoot
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ)
    (M : LabeledMolecule) : Prop :=
  Definition57ExactCommonRepresentativeConditionsAtRoot
      parameters ell H M ∧
    ∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component < parameters.Lambda

/-- The arbitrary-root predicate specializes definitionally to the existing
initial-segment predicate. -/
theorem definition57ExactIsFRepresentativeAtRoot_Icc_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell
        (Finset.Icc 1 s) M ↔
      Definition57ExactIsFRepresentative parameters ell s M := by
  rfl

/-- Literal representatives of the exact regular Definition-5.7 predicate
with a specified root-label set. -/
abbrev Definition57ExactFAtRoot
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :=
  {M : LabeledMolecule //
    Definition57ExactIsFRepresentativeAtRoot parameters ell H M}

/-- Every arbitrary-root representative has exactly the displayed literal
root-label set. -/
theorem definition57ExactFAtRoot_rootLabelSet_eq
    {parameters : Definition57Parameters} {ell : ℕ} {H : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell H) :
    M.1.labels.rootLabelSet M.1.data.layers = H :=
  M.2.1.2.2.1

/-- Explicit identity-on-molecule equivalence with the existing
initial-segment implementation. -/
def definition57ExactFAtRootIccEquiv
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition57ExactFAtRoot parameters ell (Finset.Icc 1 s) ≃
      Definition57ExactF parameters ell s where
  toFun := fun M =>
    ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff
      parameters ell s M.1).mp M.2⟩
  invFun := fun M =>
    ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff
      parameters ell s M.1).mpr M.2⟩
  left_inv := by
    intro M
    exact Subtype.ext rfl
  right_inv := by
    intro M
    exact Subtype.ext rfl

/-! ## First-layer bridge from corrected Definition 3.20 -/

/-- Numerical agreement needed to forget a corrected first-layer
Definition-3.20 regular representative to Definition 5.7.  Definition 5.7
has no particle cap, so no particle-cap field is inserted. -/
structure Definition57320ExactFOneLayerParameterAgreement
    (parameters : Definition57Parameters)
    (earlier : MoleculeData.Definition320Parameters) : Prop where
  layer_eq : earlier.ell = 1
  clusterCap_eq : earlier.clusterCap 1 = parameters.Lambda
  recollisionCap_eq : earlier.recollisionCap = parameters.Gamma

/-- A corrected first-layer Definition-3.20 representative with literal root
set `H` satisfies the arbitrary-root exact Definition-5.7 predicate.

The implication forgets Definition 3.20's particle cap, all-line lifespan,
bottom-link forest, and clause-(1d) conclusions.  None is used to manufacture
a stronger Definition-5.7 statement. -/
theorem exactIsFRepresentative_to_definition57ExactIsFRepresentativeAtRoot_one
    (parameters : Definition57Parameters) (H : Finset ℕ)
    (earlier : MoleculeData.Definition320Parameters)
    (agreement :
      Definition57320ExactFOneLayerParameterAgreement parameters earlier)
    (M : LabeledMolecule)
    (hroot : M.labels.rootLabelSet M.data.layers = H)
    (hF : MoleculeData.ExactIsFRepresentative earlier M) :
    Definition57ExactIsFRepresentativeAtRoot parameters 1 H M := by
  rcases hF with
    ⟨hlow, hhigh, _hcoverage, hclauseA, hclauseB,
      hclauseC, _hclauseD⟩
  have hsingle : Definition57IsSingleLayerAt 1 M :=
    ⟨hlow, hhigh.trans agreement.layer_eq⟩
  let bridge := definition57320CanonicalCarrierBridge hsingle
  have htop : M.data.layers.bounds.top.1 = 1 := by
    exact hhigh.trans agreement.layer_eq
  refine ⟨⟨by omega, hsingle, hroot, ?_, ?_, ?_⟩, ?_⟩
  · exact bridge.componentsContainRoot_iff_clauseB.mpr
      (hclauseB M.data.layers.bounds.top)
  · apply bridge.clusterBounds_from_definition320
    intro cluster
    have hbounds := (hclauseA M.data.layers.bounds.top).2.2 cluster
    simpa [htop, agreement.clusterCap_eq,
      agreement.recollisionCap_eq] using hbounds
  · exact bridge.clusterGraphForest_iff.mpr
      (hclauseC.1 M.data.layers.bounds.top)
  · apply bridge.componentCap_from_definition320
    intro component
    have hcap := (hclauseA M.data.layers.bounds.top).2.1 component
    simpa [htop, agreement.clusterCap_eq] using hcap

/-- Canonical specialization at the representative's own literal root
set. -/
theorem exactIsFRepresentative_to_definition57ExactIsFRepresentativeAtOwnRoot_one
    (parameters : Definition57Parameters)
    (earlier : MoleculeData.Definition320Parameters)
    (agreement :
      Definition57320ExactFOneLayerParameterAgreement parameters earlier)
    (M : LabeledMolecule)
    (hF : MoleculeData.ExactIsFRepresentative earlier M) :
    Definition57ExactIsFRepresentativeAtRoot parameters 1
      (M.labels.rootLabelSet M.data.layers) M :=
  exactIsFRepresentative_to_definition57ExactIsFRepresentativeAtRoot_one
    parameters (M.labels.rootLabelSet M.data.layers) earlier agreement M rfl hF

/-- Initial-segment corollary of the literal-root first-layer bridge. -/
theorem exactIsFRepresentative_to_definition57ExactIsFRepresentative_one
    (parameters : Definition57Parameters) (s : ℕ)
    (earlier : MoleculeData.Definition320Parameters)
    (agreement :
      Definition57320ExactFOneLayerParameterAgreement parameters earlier)
    (M : LabeledMolecule)
    (hroot : Definition57RootLabelsAreInitialSegment s M)
    (hF : MoleculeData.ExactIsFRepresentative earlier M) :
    Definition57ExactIsFRepresentative parameters 1 s M := by
  apply (definition57ExactIsFRepresentativeAtRoot_Icc_iff
    parameters 1 s M).mp
  exact exactIsFRepresentative_to_definition57ExactIsFRepresentativeAtRoot_one
    parameters (Finset.Icc 1 s) earlier agreement M hroot hF

/-! ## Same-molecule multi-layer boundary -/

/-- A Definition-5.7 arbitrary-root regular representative and a corrected
Definition-3.20 regular representative cannot describe the same labeled
molecule outside the first-layer case.  Their literal lower and upper layer
equalities force both terminal indices to be `1`. -/
theorem layers_eq_one_of_definition57ExactIsFRepresentativeAtRoot_and_exactIsFRepresentative
    (parameters57 : Definition57Parameters)
    (parameters320 : MoleculeData.Definition320Parameters)
    (ell : ℕ) (H : Finset ℕ) (M : LabeledMolecule)
    (h57 : Definition57ExactIsFRepresentativeAtRoot
      parameters57 ell H M)
    (h320 : MoleculeData.ExactIsFRepresentative parameters320 M) :
    ell = 1 ∧ parameters320.ell = 1 := by
  have hsingle := h57.1.2.1
  constructor
  · exact hsingle.1.symm.trans h320.1
  · exact h320.2.1.symm.trans (hsingle.2.trans
      (hsingle.1.symm.trans h320.1))

/-- Existing initial-segment corollary of the same-carrier layer boundary. -/
theorem layers_eq_one_of_definition57ExactIsFRepresentative_and_exactIsFRepresentative
    {parameters : Definition57Parameters} {ell s : ℕ}
    {earlier : MoleculeData.Definition320Parameters}
    {M : LabeledMolecule}
    (h57 : Definition57ExactIsFRepresentative parameters ell s M)
    (h320 : MoleculeData.ExactIsFRepresentative earlier M) :
    ell = 1 ∧ earlier.ell = 1 :=
  layers_eq_one_of_definition57ExactIsFRepresentativeAtRoot_and_exactIsFRepresentative
    parameters earlier ell (Finset.Icc 1 s) M
    ((definition57ExactIsFRepresentativeAtRoot_Icc_iff
      parameters ell s M).mpr h57) h320

end

end Boltzmann.HardSphere
