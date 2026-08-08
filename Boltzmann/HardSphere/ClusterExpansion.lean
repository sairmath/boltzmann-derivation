import Boltzmann.HardSphere.InteractionIndicators

/-!
# The one-layer cluster expansion

This file formalizes paper Lemmas 5.5 and 5.6 and equations (5.2)-(5.7).
The source pages distinguish three levels of assertion which must not be
collapsed:

* the equivalence in Lemma 5.6 holds only up to a Lebesgue-null set of
  initial configurations;
* once an initial configuration belongs to the set `S` defined by the two
  component conditions, equation (5.7) is pointwise for every `t in [0,tau]`;
* the flow-operator equalities require support and fiber-summability
  hypotheses in the signed/general `tsum` interface.

Connected components are indexed by an explicitly supplied one-based finite
enumeration and an equivalence with the exact edge-incidence component
quotient.  No canonical enumeration is assumed.  The still-missing
carrier-level extraction of a component molecule and the equality between
truncated partial flow and molecule-prescribed flow are represented by named
predicate parameters and source claims, not by axioms.

Equation (5.6) sums over an explicitly supplied exact enumeration of
unordered component families.  Its family type and exactness predicate are
data; this avoids silently quotienting ordered enumerations by permutations.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped NNReal

noncomputable section

/-! ## Generic support and fiber-flow operators -/

/-- A real-valued density on the literal one-based ambient configuration. -/
abbrev Definition55Density (d N : ℕ) :=
  Definition51FullConfiguration d N → ℝ

/-- An operator on ambient real-valued densities. -/
abbrev Definition55DensityOperator (d N : ℕ) :=
  Definition55Density d N → Definition55Density d N

/-- A function is supported in `S` when it vanishes pointwise off `S`. -/
def Definition55SupportedOn {X E : Type*} [Zero E]
    (S : Set X) (f : X → E) : Prop :=
  ∀ x : X, x ∉ S → f x = 0

/-- Pointwise multiplication by a real-valued indicator. -/
def definition55IndicatorOperator {X : Type*}
    (indicator : X → ℝ) (f : X → ℝ) : X → ℝ :=
  fun x => indicator x * f x

/-- The fiber of an arbitrary ambient flow map. -/
def definition55FlowPreimageSet {X : Type*}
    (flow : X → X) (output : X) : Set X :=
  {input | flow input = output}

/-- One input in a displayed flow fiber. -/
abbrev Definition55FlowPreimage {X : Type*}
    (flow : X → X) (output : X) :=
  {input : X // input ∈ definition55FlowPreimageSet flow output}

/-- Explicit convergence of every signed/general fiber sum. -/
def Definition55FlowFiberSummable {X : Type*}
    (flow : X → X) (f : X → ℝ) : Prop :=
  ∀ output : X,
    Summable (fun input : Definition55FlowPreimage flow output => f input.1)

/-- The exact sum over all preimages of an arbitrary flow map. -/
noncomputable def definition55FlowOperator {X : Type*}
    (flow : X → X) (f : X → ℝ)
    (_summable : Definition55FlowFiberSummable flow f) : X → ℝ :=
  fun output =>
    ∑' input : Definition55FlowPreimage flow output, f input.1

theorem definition55FlowOperator_eq_tsum {X : Type*}
    (flow : X → X) (f : X → ℝ)
    (summable : Definition55FlowFiberSummable flow f) (output : X) :
    definition55FlowOperator flow f summable output =
      ∑' input : Definition55FlowPreimage flow output, f input.1 :=
  rfl

/-- Equality of two flow maps on the support of `f` implies equality of their
fiber-sum operators.  This is the abstract form of the argument used in
equations (4.8), (5.4), and (5.7). -/
theorem definition55FlowOperator_eq_of_agrees_on_support
    {X : Type*} (S : Set X) (firstFlow secondFlow : X → X)
    (agree : ∀ input : X, input ∈ S →
      firstFlow input = secondFlow input)
    (f : X → ℝ) (supported : Definition55SupportedOn S f)
    (firstSummable : Definition55FlowFiberSummable firstFlow f)
    (secondSummable : Definition55FlowFiberSummable secondFlow f) :
    definition55FlowOperator firstFlow f firstSummable =
      definition55FlowOperator secondFlow f secondSummable := by
  funext output
  rw [definition55FlowOperator_eq_tsum,
    definition55FlowOperator_eq_tsum, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro input
  by_cases hS : input ∈ S
  · have hflow := agree input hS
    by_cases hfirst : firstFlow input = output
    · have hsecond : secondFlow input = output := by
        rw [← hflow]
        exact hfirst
      have hfirstMem : input ∈
          definition55FlowPreimageSet firstFlow output := hfirst
      have hsecondMem : input ∈
          definition55FlowPreimageSet secondFlow output := hsecond
      rw [Set.indicator_of_mem hfirstMem,
        Set.indicator_of_mem hsecondMem]
    · have hsecond : secondFlow input ≠ output := by
        intro h
        apply hfirst
        rw [hflow]
        exact h
      have hfirstMem : input ∉
          definition55FlowPreimageSet firstFlow output := hfirst
      have hsecondMem : input ∉
          definition55FlowPreimageSet secondFlow output := hsecond
      rw [Set.indicator_of_notMem hfirstMem,
        Set.indicator_of_notMem hsecondMem]
  · have hf : f input = 0 := supported input hS
    by_cases hfirst : firstFlow input = output
    · have hfirstMem : input ∈
          definition55FlowPreimageSet firstFlow output := hfirst
      rw [Set.indicator_of_mem hfirstMem, hf]
      by_cases hsecond : secondFlow input = output
      · have hsecondMem : input ∈
            definition55FlowPreimageSet secondFlow output := hsecond
        rw [Set.indicator_of_mem hsecondMem, hf]
      · have hsecondMem : input ∉
            definition55FlowPreimageSet secondFlow output := hsecond
        rw [Set.indicator_of_notMem hsecondMem]
    · have hfirstMem : input ∉
          definition55FlowPreimageSet firstFlow output := hfirst
      rw [Set.indicator_of_notMem hfirstMem]
      by_cases hsecond : secondFlow input = output
      · have hsecondMem : input ∈
            definition55FlowPreimageSet secondFlow output := hsecond
        rw [Set.indicator_of_mem hsecondMem, hf]
      · have hsecondMem : input ∉
            definition55FlowPreimageSet secondFlow output := hsecond
        rw [Set.indicator_of_notMem hsecondMem]

/-! ## One-layer molecules with full particle set and exact component bounds

Here `full` refers only to the printed condition `p(M) = [N]` in Lemma 5.5.
It must not be confused with Definition 3.2's predicate `MoleculeData.IsFull`,
which means that the incidence structure has no fixed ends.
-/

/-- A labeled one-layer C-molecule with the full particle set `p(M) = [N]`.

Despite the historical name, this subtype does not impose Definition 3.2's
no-fixed-end predicate `MoleculeData.IsFull`; Lemma 5.5 imposes only the
displayed particle-set equality on its summation carrier. -/
abbrev Definition55FullOneLayerCMolecule (N ell : ℕ) :=
  {M : Definition53OneLayerCMolecule N ell //
    M.particleSet = definition51FullParticleSubset N}

/-- Definition 3.13's recollision number for the whole connected molecule. -/
def definition55MoleculeRecollisionNumber {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) : ℤ :=
  M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
    M.data.incidence.atomFinset

/-- Every two edges of the represented component molecule lie in one exact
edge-incidence component. -/
def Definition55MoleculeConnected {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) : Prop :=
  ∀ first second : M.data.incidence.Edge,
    M.data.incidence.SameMoleculeComponent first second

/-- The bounds on every exact connected component of a molecule whose
particle set is `[N]`.

This is the precise meaning of `|M_j|_p <= Lambda` and `rho(M_j) <= Gamma`
in Lemma 5.5(1), expressed without choosing an enumeration of components. -/
def Definition55AllComponentsBounded {N ell Lambda Gamma : ℕ}
    (M : Definition55FullOneLayerCMolecule N ell) : Prop :=
  ∀ component : M.1.data.incidence.MoleculeComponent,
    M.1.data.incidence.moleculeComponentParticleLineNumber
        M.1.wellFormed.lineEndWellFormed component ≤ Lambda ∧
      M.1.data.incidence.moleculeComponentRecollisionNumber
        M.1.wellFormed.bondOrientation component ≤ (Gamma : ℤ)

/-- The actual summation carrier in (5.2) after using the sentence
"we may also assume": all labeled, single-layer C-molecules with
`p(M) = [N]` whose exact connected components obey the truncation bounds. -/
abbrev Definition55BoundedFullOneLayerCMolecule
    (N ell Lambda Gamma : ℕ) :=
  {M : Definition55FullOneLayerCMolecule N ell //
    Definition55AllComponentsBounded (Lambda := Lambda) (Gamma := Gamma) M}

/-- A duplicate-free finite enumeration.  Finiteness of the paper's
molecule sum is supplied as data until the finite encoding and enumeration
of all labeled C-molecules has been constructed. -/
structure Definition55FiniteEnumeration (alpha : Type*) where
  card : ℕ
  equiv : Fin card ≃ alpha

/-- The exact bounded molecule enumeration used in equation (5.2).
Surjectivity of `equiv` says that no labeled one-layer C-molecule with
`p(M)=[N]` and the printed component bounds is omitted. -/
abbrev Definition55MoleculeEnumeration (N ell Lambda Gamma : ℕ) :=
  Definition55FiniteEnumeration
    (Definition55BoundedFullOneLayerCMolecule N ell Lambda Gamma)

/-- The literal support event of `1_M^{Lambda,Gamma}`. -/
def definition55MoleculeSupportSet
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell) :
    Set (Definition51FullConfiguration d N) :=
  {z0 | Definition53TruncatedMoleculeEvent truncated M z0}

/-- The right-hand side of (5.2), over the explicit exact enumeration. -/
def definition55Equation52Sum
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition55MoleculeEnumeration N ell Lambda Gamma)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  ∑ index : Fin molecules.card,
    definition53TruncatedMoleculeIndicator truncated
      (molecules.equiv index).1.1 z0

/-- The source dependency behind (5.2): Remark 3.9 gives a unique labeled
C-reduction, and the `(Lambda,Gamma)` dynamics forces every one of its exact
components to obey the printed bounds.  This declaration does not assert
that the claim is inhabited. -/
def Lemma55UniqueBoundedReductionClaim
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule) : Prop :=
  ∀ z0 : Definition51FullConfiguration d N,
    ∃! M : Definition55BoundedFullOneLayerCMolecule N ell Lambda Gamma,
      Definition53TruncatedMoleculeEvent truncated M.1.1 z0

/-- Equation (5.2).  The only non-finite-algebra input is the explicitly
named unique bounded reduction claim above. -/
theorem lemma55_equation52
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition55MoleculeEnumeration N ell Lambda Gamma)
    (uniqueReduction : Lemma55UniqueBoundedReductionClaim
      (ell := ell) truncated)
    (z0 : Definition51FullConfiguration d N) :
    (1 : ℝ) = definition55Equation52Sum truncated molecules z0 := by
  classical
  rcases uniqueReduction z0 with ⟨M, hM, hunique⟩
  let selected : Fin molecules.card := molecules.equiv.symm M
  have hselected : molecules.equiv selected = M :=
    molecules.equiv.apply_symm_apply M
  rw [definition55Equation52Sum,
    Finset.sum_eq_single selected]
  · rw [hselected]
    exact (definition53TruncatedMoleculeIndicator_eq_one_iff
      truncated M.1.1 z0).2 hM |>.symm
  · intro other _ hne
    have hnot : ¬ Definition53TruncatedMoleculeEvent truncated
        (molecules.equiv other).1.1 z0 := by
      intro hother
      have heq : molecules.equiv other = M := hunique _ hother
      apply hne
      exact molecules.equiv.injective (heq.trans hselected.symm)
    exact (definition53TruncatedMoleculeIndicator_eq_zero_iff
      truncated (molecules.equiv other).1.1 z0).2 hnot
  · simp

/-! ## An explicit, noncanonical enumeration of connected components -/

/-- Literal one-based component indices `[k]`. -/
abbrev Definition55ComponentLabel (k : ℕ) :=
  Definition46ParticleLabel k

/-- The missing carrier-level statement that `componentMolecule` is exactly
the connected component selected from `ambient`.

This is a typed dependency, analogous to the molecule-prescription predicate
in Definition 3.17.  A future component-extraction construction can
instantiate it; this file never treats an arbitrary child molecule as an
actual component. -/
abbrev Definition55ComponentRealizationPredicate (N ell : ℕ) :=
  (ambient : Definition55FullOneLayerCMolecule N ell) →
    ambient.1.data.incidence.MoleculeComponent →
      Definition53OneLayerCMolecule N ell → Prop

/-- An explicitly chosen one-based enumeration of all exact connected
components of `ambient`.

`componentEquiv` says that each exact edge-incidence component occurs once.
The particle partition and realization predicate keep the physical labels
and the still-unconstructed carrier extraction visible. -/
structure Definition55IndexedComponentFamily
    {N ell k : ℕ}
    (IsComponent : Definition55ComponentRealizationPredicate N ell)
    (ambient : Definition55FullOneLayerCMolecule N ell) where
  component : Definition55ComponentLabel k →
    Definition53OneLayerCMolecule N ell
  componentEquiv : Definition55ComponentLabel k ≃
    ambient.1.data.incidence.MoleculeComponent
  realizesComponent : ∀ index,
    IsComponent ambient (componentEquiv index) (component index)
  component_connected : ∀ index,
    Definition55MoleculeConnected (component index)
  particleSet_nonempty : ∀ index, (component index).particleSet.Nonempty
  particleSets_disjoint : ∀ first second,
    first ≠ second →
      Disjoint (component first).particleSet (component second).particleSet
  particleSets_cover :
    Finset.univ.biUnion (fun index => (component index).particleSet) =
      definition51FullParticleSubset N
  componentCount_le_particleCount : k ≤ N

namespace Definition55IndexedComponentFamily

/-- The component at a zero-based implementation index, obtained by the
explicit equivalence with the paper's one-based component labels. -/
def componentAtFin {N ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (index : Fin k) : Definition53OneLayerCMolecule N ell :=
  family.component ((definition46ParticleLabelEquivFin k).symm index)

/-- The disjoint pair of component molecules at indices `first != second`. -/
def pair {N ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (first second : Definition55ComponentLabel k)
    (hne : first ≠ second) : Definition53DisjointMoleculePair N ell where
  first := family.component first
  second := family.component second
  particleSets_disjoint := family.particleSets_disjoint first second hne

/-- Every enumerated component satisfies the source bounds. -/
def Bounded {N ell k Lambda Gamma : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient) : Prop :=
  ∀ index : Definition55ComponentLabel k,
    (family.component index).data.incidence.particleLineNumber ≤ Lambda ∧
      definition55MoleculeRecollisionNumber (family.component index) ≤
        (Gamma : ℤ)

/-- The component particle sets in the zero-based format required by
Definition 5.1(3).  This is only an implementation reindexing of the
explicitly supplied one-based family. -/
def particleSubsets {N ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient) : Definition51DisjointParticleSubsets N k where
  subset index := (family.componentAtFin index).particleSet
  pairwise_disjoint := by
    intro first second hne
    apply family.particleSets_disjoint
    intro heq
    apply hne
    exact (definition46ParticleLabelEquivFin k).symm.injective heq

@[simp]
theorem particleSubsets_subset {N ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (index : Fin k) :
    family.particleSubsets.subset index =
      (family.componentAtFin index).particleSet :=
  rfl

/-- The component particle subsets cover the literal ambient set `[N]`. -/
theorem particleSubsets_cover {N ell k : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient) :
    Finset.univ.biUnion family.particleSubsets.subset =
      definition51FullParticleSubset N := by
  classical
  ext label
  rw [← family.particleSets_cover]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨index, hindex⟩
    exact ⟨(definition46ParticleLabelEquivFin k).symm index, hindex⟩
  · rintro ⟨index, hindex⟩
    refine ⟨definition46ParticleLabelEquivFin k index, ?_⟩
    have hback :
        (definition46ParticleLabelEquivFin k).symm
            (definition46ParticleLabelEquivFin k index) = index :=
      (definition46ParticleLabelEquivFin k).symm_apply_apply index
    simpa only [particleSubsets_subset, componentAtFin, hback] using hindex

end Definition55IndexedComponentFamily

/-! ## Lemma 5.6's set `S` -/

/-- The two conditions defining `S` in Lemma 5.6, in source order.

The second quantifier uses literal one-based indices `1 <= j < j' <= k`;
the displayed strict order supplies the proof that the two components are
distinct. -/
def Definition56Conditions
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  (∀ index : Definition55ComponentLabel k,
      Definition53TruncatedMoleculeEvent truncated
        (family.component index) z0) ∧
    (∀ first second : Definition55ComponentLabel k,
      ∀ horder : first.1 < second.1,
        Definition53NoCrossCollision truncated
          (family.pair first second (by
            intro heq
            have hval := congrArg Subtype.val heq
            exact (ne_of_lt horder) hval)) z0)

/-- Lemma 5.6's set `S` of initial configurations. -/
def definition56InitialSet
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient) :
    Set (Definition51FullConfiguration d N) :=
  {z0 | Definition56Conditions truncated family z0}

/-- The full trajectory's Definition-5.3 reduction event for `M`. -/
def Definition56FullMoleculeEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Definition53TruncatedMoleculeEvent truncated ambient.1 z0

/-- The “up to Lebesgue zero sets” equivalence in Lemma 5.6.

The almost-everywhere quantifier is outside the complete iff.  No pointwise
version is asserted. -/
def Lemma56AEEquivalenceClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient) : Prop :=
  ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
    Definition56FullMoleculeEvent truncated ambient z0 ↔
      Definition56Conditions truncated family z0

/-! ## Concrete component products and equation (5.7) -/

/-- The full truncated flow `H_N^(Lambda,Gamma)(t)` in the one-based
Definition-5.1 presentation. -/
def definition56TruncatedFullFlowMap
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (time : ℝ≥0) : Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  definition51FullFlowMap truncated.partialDynamics time

/-- The concrete ambient product of the truncated partial flows on the
component particle sets.  Disjointness is supplied by the exact component
partition, so this is Definition 5.1(3), not an unconstrained flow map. -/
def definition56ComponentPartialProductFlowMap
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (time : ℝ≥0) : Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  definition51AmbientComposedPartialFlowMap truncated.partialDynamics
    family.particleSubsets time

/-- A Definition-3.17 prescription predicate for each explicitly indexed
component. -/
abbrev Definition56ComponentPrescriptionPredicates
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient) :=
  (index : Definition55ComponentLabel k) →
    MoleculePrescriptionPredicate d (family.component index).data epsilon

/-- Actual molecule-prescribed dynamics for every component.  The flow maps
are those of `CertifiedMoleculePrescribedDynamics`; no arbitrary ambient
flow is accepted. -/
structure Definition56MoleculePrescribedDynamicsFamily
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family) where
  componentFlow : (index : Definition55ComponentLabel k) →
    CertifiedMoleculePrescribedDynamics d
      (family.component index).data epsilon (IsPrescribed index)

/-- Conjugate `H_M(t)` through the molecule-line/physical-label equivalence,
so it acts on the literal partial configuration indexed by `p(M)`. -/
def definition56MoleculePrescribedSubsetFlowMap
    {d N ell : ℕ} {epsilon : ℝ}
    (M : Definition53OneLayerCMolecule N ell)
    {IsPrescribed : MoleculePrescriptionPredicate d M.data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d M.data epsilon IsPrescribed)
    (time : ℝ≥0) : Definition51PartialConfiguration d M.particleSet →
      Definition51PartialConfiguration d M.particleSet :=
  fun z0 =>
    (definition51SubsetConfigurationEquiv d M.particleSet).symm
      ((finiteLabelConfigurationEquiv M.lineToSubsetIndexEquiv)
        (flow.flowMap time
          ((finiteLabelConfigurationEquiv M.lineToSubsetIndexEquiv).symm
            (definition51SubsetConfigurationEquiv d M.particleSet z0))))

/-- The prescribed component flow at a zero-based implementation index. -/
def definition56MoleculePrescribedComponentFlowAtFin
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (index : Fin k) (time : ℝ≥0) :
    Definition51PartialConfiguration d
        (family.componentAtFin index).particleSet →
      Definition51PartialConfiguration d
        (family.componentAtFin index).particleSet :=
  definition56MoleculePrescribedSubsetFlowMap
    (family.componentAtFin index)
    (prescribed.componentFlow
      ((definition46ParticleLabelEquivFin k).symm index)) time

/-- The concrete ambient product `prod_j H_{M_j}(t)`, assembled from the
componentwise Definition-3.17 flows and the proved disjoint partition. -/
def definition56MoleculeProductFlowMap
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (time : ℝ≥0) : Definition51FullConfiguration d N →
      Definition51FullConfiguration d N :=
  fun z0 label => by
    classical
    by_cases hactive :
        ∃ index : Fin k, label ∈ family.particleSubsets.subset index
    · let index : Fin k := Classical.choose hactive
      have hlabel : label ∈ family.particleSubsets.subset index :=
        Classical.choose_spec hactive
      exact definition56MoleculePrescribedComponentFlowAtFin prescribed
        index time
        (definition51RestrictConfiguration
          (family.particleSubsets.subset index) z0) ⟨label, hlabel⟩
    · exact z0 label

/-- The missing last equality in (5.8), stated componentwise on the exact
reduction event.  It is the Definition-3.17 realization obligation needed to
identify a truncated partial flow with `H_{M_j}`. -/
def Definition56PartialToMoleculeFlowBridge
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed) : Prop :=
  ∀ (index : Fin k) (z0 : Definition51FullConfiguration d N),
    Definition53TruncatedMoleculeEvent truncated
        (family.componentAtFin index) z0 →
      ∀ time : ℝ≥0, time ∈ Set.Icc 0 tau →
        definition51PartialFlowMap truncated.partialDynamics
            (family.componentAtFin index).particleSet time
            (definition51RestrictConfiguration
              (family.componentAtFin index).particleSet z0) =
          definition56MoleculePrescribedComponentFlowAtFin prescribed
            index time
            (definition51RestrictConfiguration
              (family.componentAtFin index).particleSet z0)

/-- The first three proof parts of Lemma 5.6 imply that the full truncated
flow is the concrete product of its component partial flows on `S`.  The
first/next-collision continuation and topological uniqueness arguments are
the missing content named by this claim.

This claim is pointwise on all of `S`, which is stronger than the paper's
proof: the paper establishes the factorization only up to a Lebesgue null
set.  The pointwise form is retained because the downstream fiber-sum
operator algebra of equation (5.7) currently consumes pointwise flow
equality; the honest paper-strength statement is
`Lemma56FullToComponentPartialFlowClaimAE` below, and discharging this
pointwise claim may require restricting `S` by a null set first. -/
def Lemma56FullToComponentPartialFlowClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient) : Prop :=
  ∀ z0 : Definition51FullConfiguration d N,
    z0 ∈ definition56InitialSet truncated family →
      ∀ time : ℝ≥0, time ∈ Set.Icc 0 tau →
        definition56TruncatedFullFlowMap truncated time z0 =
          definition56ComponentPartialProductFlowMap truncated family time z0

/-- The paper-strength form of the full-to-component factorization: almost
every initial configuration of `S` factorizes.  This matches what the
Lemma-5.6 proof parts actually establish; the pointwise claim above is
strictly stronger. -/
def Lemma56FullToComponentPartialFlowClaimAE
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient) : Prop :=
  ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
    z0 ∈ definition56InitialSet truncated family →
      ∀ time : ℝ≥0, time ∈ Set.Icc 0 tau →
        definition56TruncatedFullFlowMap truncated time z0 =
          definition56ComponentPartialProductFlowMap truncated family time z0

/-- The pointwise factorization implies its paper-strength
almost-everywhere form. -/
theorem lemma56FullToComponentPartialFlowClaimAE_of_pointwise
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    (h : Lemma56FullToComponentPartialFlowClaim truncated family) :
    Lemma56FullToComponentPartialFlowClaimAE truncated family :=
  Filter.Eventually.of_forall h

/-- The componentwise bridge implies equality of the two concrete ambient
products on `S`. -/
theorem definition56_componentPartialProduct_eq_moleculeProduct
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (bridge : Definition56PartialToMoleculeFlowBridge
      truncated family prescribed)
    (z0 : Definition51FullConfiguration d N)
    (hz0 : z0 ∈ definition56InitialSet truncated family)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau) :
    definition56ComponentPartialProductFlowMap truncated family time z0 =
      definition56MoleculeProductFlowMap prescribed time z0 := by
  funext label
  classical
  rw [definition56ComponentPartialProductFlowMap,
    definition51AmbientComposedPartialFlowMap,
    definition56MoleculeProductFlowMap]
  split
  next hactive =>
    let index : Fin k := Classical.choose hactive
    have hlabel : label ∈ family.particleSubsets.subset index :=
      Classical.choose_spec hactive
    have hevent : Definition53TruncatedMoleculeEvent truncated
        (family.componentAtFin index) z0 := by
      exact hz0.1 ((definition46ParticleLabelEquivFin k).symm index)
    have hagree := bridge index z0 hevent time htime
    exact congrFun hagree ⟨label, hlabel⟩
  next hnotActive => rfl

/-- The source-facing pointwise flow-map content of equation (5.7). -/
def Lemma56FlowFactorizationClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed) : Prop :=
  ∀ z0 : Definition51FullConfiguration d N,
    z0 ∈ definition56InitialSet truncated family →
      ∀ time : ℝ≥0, time ∈ Set.Icc 0 tau →
        definition56TruncatedFullFlowMap truncated time z0 =
          definition56MoleculeProductFlowMap prescribed time z0

/-- The exact dependencies comprising Lemma 5.6. -/
structure Lemma56SourceClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed) : Prop where
  ae_reduction_iff_conditions :
    Lemma56AEEquivalenceClaim truncated ambient family
  full_to_component_partial :
    Lemma56FullToComponentPartialFlowClaim truncated family
  partial_to_molecule :
    Definition56PartialToMoleculeFlowBridge truncated family prescribed

/-- Lemma 5.6's pointwise flow factorization follows from its two named flow
dependencies. -/
theorem Lemma56SourceClaim.flow_factorization
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (claim : Lemma56SourceClaim truncated ambient family prescribed) :
    Lemma56FlowFactorizationClaim truncated family prescribed := by
  intro z0 hz0 time htime
  exact (claim.full_to_component_partial z0 hz0 time htime).trans
    (definition56_componentPartialProduct_eq_moleculeProduct
      claim.partial_to_molecule z0 hz0 time htime)

/-- The full truncated fiber-sum operator used in equation (5.7). -/
noncomputable def definition56TruncatedFullFlowOperator
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (time : ℝ≥0) (f : Definition55Density d N)
    (summable : Definition55FlowFiberSummable
      (definition56TruncatedFullFlowMap truncated time) f) :
    Definition55Density d N :=
  definition55FlowOperator
    (definition56TruncatedFullFlowMap truncated time) f summable

/-- The fiber-sum operator for the concrete product `prod_j H_{M_j}(t)`. -/
noncomputable def definition56MoleculeProductFlowOperator
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    (prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed)
    (time : ℝ≥0) (f : Definition55Density d N)
    (summable : Definition55FlowFiberSummable
      (definition56MoleculeProductFlowMap prescribed time) f) :
    Definition55Density d N :=
  definition55FlowOperator
    (definition56MoleculeProductFlowMap prescribed time) f summable

/-- Equation (5.7), with the source quantifier order and every convergence
obligation explicit. -/
theorem lemma56_equation57
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (claim : Lemma56SourceClaim truncated ambient family prescribed)
    (z0 : Definition51FullConfiguration d N)
    (hz0 : z0 ∈ definition56InitialSet truncated family)
    (f : Definition55Density d N)
    (supported : Definition55SupportedOn
      (definition56InitialSet truncated family) f)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau)
    (truncatedSummable : Definition55FlowFiberSummable
      (definition56TruncatedFullFlowMap truncated time) f)
    (moleculeSummable : Definition55FlowFiberSummable
      (definition56MoleculeProductFlowMap prescribed time) f) :
    definition56TruncatedFullFlowMap truncated time z0 =
        definition56MoleculeProductFlowMap prescribed time z0 ∧
      definition56TruncatedFullFlowOperator truncated time f
          truncatedSummable =
        definition56MoleculeProductFlowOperator prescribed time f
          moleculeSummable := by
  refine ⟨claim.flow_factorization z0 hz0 time htime, ?_⟩
  exact definition55FlowOperator_eq_of_agrees_on_support
    (definition56InitialSet truncated family)
    (definition56TruncatedFullFlowMap truncated time)
    (definition56MoleculeProductFlowMap prescribed time)
    (fun input hinput =>
      claim.flow_factorization input hinput time htime)
    f supported truncatedSummable moleculeSummable

/-! ## Lemma 5.5(2): equations (5.3) and (5.4) -/

/-- A strict one-based pair `1 <= j < j' <= k`.  Packaging the strict-order
proof in the index makes the second product in (5.3) literally duplicate-free. -/
abbrev Definition55StrictComponentPair (k : ℕ) :=
  {pair : Definition55ComponentLabel k × Definition55ComponentLabel k //
    pair.1.1 < pair.2.1}

namespace Definition55StrictComponentPair

/-- The first component label of a strict pair. -/
def first {k : ℕ} (pair : Definition55StrictComponentPair k) :
    Definition55ComponentLabel k :=
  pair.1.1

/-- The second component label of a strict pair. -/
def second {k : ℕ} (pair : Definition55StrictComponentPair k) :
    Definition55ComponentLabel k :=
  pair.1.2

/-- The two labels in a strict component pair are distinct. -/
theorem first_ne_second {k : ℕ}
    (pair : Definition55StrictComponentPair k) :
    pair.first ≠ pair.second := by
  intro heq
  have hval : pair.first.1 = pair.second.1 := congrArg Subtype.val heq
  exact (ne_of_lt pair.2) hval

end Definition55StrictComponentPair

/-- The real indicator of an arbitrary proposition. -/
noncomputable def definition55PropositionIndicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

/-- A finite product of real proposition indicators is the indicator of the
universal proposition.  This is the finite algebra used in (5.3) and (5.5). -/
theorem definition55_finiteIndicatorProduct_eq_indicator_forall
    {alpha : Type*} [Fintype alpha] (P : alpha → Prop) [DecidablePred P] :
    (∏ index : alpha, if P index then (1 : ℝ) else 0) =
      if (∀ index : alpha, P index) then 1 else 0 := by
  classical
  by_cases hall : ∀ index : alpha, P index
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    obtain ⟨index, hindex⟩ := not_forall.mp hall
    apply Finset.prod_eq_zero (Finset.mem_univ index)
    simp [hindex]

/-- The component formulation of the two conditions defining Lemma 5.6's
set `S`, indexed by the exact strict-pair type used in (5.3). -/
theorem definition56Conditions_iff_strictPairs
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (z0 : Definition51FullConfiguration d N) :
    Definition56Conditions truncated family z0 ↔
      (∀ index : Definition55ComponentLabel k,
        Definition53TruncatedMoleculeEvent truncated
          (family.component index) z0) ∧
      (∀ pair : Definition55StrictComponentPair k,
        Definition53NoCrossCollision truncated
          (family.pair pair.first pair.second pair.first_ne_second) z0) := by
  constructor
  · intro conditions
    refine ⟨conditions.1, ?_⟩
    intro pair
    exact conditions.2 pair.first pair.second pair.2
  · rintro ⟨componentEvents, pairEvents⟩
    refine ⟨componentEvents, ?_⟩
    intro first second horder
    let pair : Definition55StrictComponentPair k :=
      ⟨(first, second), horder⟩
    simpa only [Definition55StrictComponentPair.first,
      Definition55StrictComponentPair.second] using pairEvents pair

/-- The explicit right-hand side of (5.3).  The first product is over all
components and the second over each unordered pair exactly once, represented
by the source order `j < j'`. -/
noncomputable def definition55Equation53RightHandSide
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  (∏ index : Definition55ComponentLabel k,
      definition53TruncatedMoleculeIndicator truncated
        (family.component index) z0) *
    ∏ pair : Definition55StrictComponentPair k,
      definition53NoCrossCollisionIndicator truncated
        (family.pair pair.first pair.second pair.first_ne_second) z0

/-- The product on the right of (5.3) is exactly the real indicator of the
two conditions defining `S`. -/
theorem definition55Equation53RightHandSide_eq_conditionsIndicator
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (z0 : Definition51FullConfiguration d N) :
    definition55Equation53RightHandSide truncated family z0 =
      definition55PropositionIndicator
        (Definition56Conditions truncated family z0) := by
  classical
  rw [definition55Equation53RightHandSide]
  simp_rw [definition53TruncatedMoleculeIndicator,
    definition53NoCrossCollisionIndicator]
  rw [definition55_finiteIndicatorProduct_eq_indicator_forall,
    definition55_finiteIndicatorProduct_eq_indicator_forall]
  rw [definition55PropositionIndicator]
  have hiff := definition56Conditions_iff_strictPairs
    truncated family z0
  by_cases hconditions : Definition56Conditions truncated family z0
  · have hall := hiff.mp hconditions
    rw [if_pos hconditions, if_pos hall.1, if_pos hall.2]
    norm_num
  · rw [if_neg hconditions]
    by_cases hcomponents : ∀ index : Definition55ComponentLabel k,
        Definition53TruncatedMoleculeEvent truncated
          (family.component index) z0
    · have hpairs : ¬ ∀ pair : Definition55StrictComponentPair k,
          Definition53NoCrossCollision truncated
            (family.pair pair.first pair.second pair.first_ne_second) z0 := by
        intro allPairs
        exact hconditions (hiff.mpr ⟨hcomponents, allPairs⟩)
      rw [if_pos hcomponents, if_neg hpairs]
      norm_num
    · rw [if_neg hcomponents]
      norm_num

/-- Equation (5.3).  The equality is almost everywhere, exactly as inherited
from the opening qualification of Lemma 5.6; no pointwise strengthening is
asserted. -/
theorem lemma55_equation53
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (claim : Lemma56SourceClaim truncated ambient family prescribed) :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      definition53TruncatedMoleculeIndicator truncated ambient.1 z0 =
        definition55Equation53RightHandSide truncated family z0 := by
  filter_upwards [claim.ae_reduction_iff_conditions] with z0 hiff
  classical
  rw [definition55Equation53RightHandSide_eq_conditionsIndicator,
    definition53TruncatedMoleculeIndicator,
    definition55PropositionIndicator]
  by_cases hfull : Definition56FullMoleculeEvent truncated ambient z0
  · have hconditions : Definition56Conditions truncated family z0 :=
      hiff.mp hfull
    have hmolecule : Definition53TruncatedMoleculeEvent
        truncated ambient.1 z0 := hfull
    rw [if_pos hmolecule, if_pos hconditions]
  · have hconditions : ¬ Definition56Conditions truncated family z0 := by
      intro h
      exact hfull (hiff.mpr h)
    have hmolecule : ¬ Definition53TruncatedMoleculeEvent
        truncated ambient.1 z0 := hfull
    rw [if_neg hmolecule, if_neg hconditions]

/-- The representative-level support transfer needed to pass from the
almost-everywhere set equivalence in Lemma 5.6 to the pointwise fiber-sum
operator interface.  This is deliberately explicit: an AE equivalence alone
does not transfer pointwise support for an arbitrary representative. -/
def Lemma55Equation54SupportTransferClaim
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (ambient : Definition55FullOneLayerCMolecule N ell)
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient)
    (f : Definition55Density d N) : Prop :=
  Definition55SupportedOn
      (definition55MoleculeSupportSet truncated ambient.1) f →
    Definition55SupportedOn (definition56InitialSet truncated family) f

/-- Equation (5.4), using the concrete truncated and molecule-product flow
operators.  The only extra premise is the named representative-level support
transfer necessitated by Lemma 5.6's null-set qualification. -/
theorem lemma55_equation54
    {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    {family : Definition55IndexedComponentFamily (k := k)
      IsComponent ambient}
    {IsPrescribed : Definition56ComponentPrescriptionPredicates
      (d := d) (epsilon := epsilon) family}
    {prescribed :
      Definition56MoleculePrescribedDynamicsFamily family IsPrescribed}
    (claim : Lemma56SourceClaim truncated ambient family prescribed)
    (f : Definition55Density d N)
    (supported : Definition55SupportedOn
      (definition55MoleculeSupportSet truncated ambient.1) f)
    (supportTransfer : Lemma55Equation54SupportTransferClaim
      truncated ambient family f)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau)
    (truncatedSummable : Definition55FlowFiberSummable
      (definition56TruncatedFullFlowMap truncated time) f)
    (moleculeSummable : Definition55FlowFiberSummable
      (definition56MoleculeProductFlowMap prescribed time) f) :
    definition56TruncatedFullFlowOperator truncated time f
        truncatedSummable =
      definition56MoleculeProductFlowOperator prescribed time f
        moleculeSummable := by
  exact definition55FlowOperator_eq_of_agrees_on_support
    (definition56InitialSet truncated family)
    (definition56TruncatedFullFlowMap truncated time)
    (definition56MoleculeProductFlowMap prescribed time)
    (fun input hinput => claim.flow_factorization input hinput time htime)
    f (supportTransfer supported) truncatedSummable moleculeSummable

/-! ## Lemma 5.5(3): equation (5.5) -/

/-- The absolute composed trajectory data needed to construct the exact
Definition-5.3(3) context for a fixed disjoint pair.  The two reduction
witnesses are supplied separately by membership in the intersection of the
two molecule-indicator supports. -/
structure Definition55ComposedHistoryRealization
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) where
  absoluteComposedTrajectory : RawTrajectory d
    (Fintype.card
      (Definition51SubsetLabel molecules.unionParticleSet))
  absoluteComposedAdmissible :
    AdmissibleTrajectory epsilon absoluteComposedTrajectory
  agreesWithElapsedComposition : ∀ elapsed : ℝ≥0,
    elapsed ∈ Set.Icc 0 tau →
      absoluteComposedTrajectory
          (definition53AbsoluteTime ell tau elapsed) =
        definition53ComposedUnionTrajectory truncated molecules z0 elapsed

namespace Definition55ComposedHistoryRealization

/-- Construct Definition 5.3's edge-interaction context on the printed
intersection of the two molecule supports. -/
noncomputable def toInteractionContext
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition53DisjointMoleculePair N ell}
    {z0 : Definition51FullConfiguration d N}
    (history : Definition55ComposedHistoryRealization truncated molecules z0)
    (firstEvent : Definition53TruncatedMoleculeEvent
      truncated molecules.first z0)
    (secondEvent : Definition53TruncatedMoleculeEvent
      truncated molecules.second z0) :
    Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule where
  truncated := truncated
  molecules := molecules
  initialConfiguration := z0
  firstReduction := Classical.choice firstEvent
  secondReduction := Classical.choice secondEvent
  absoluteComposedTrajectory := history.absoluteComposedTrajectory
  absoluteComposedAdmissible := history.absoluteComposedAdmissible
  agreesWithElapsedComposition := history.agreesWithElapsedComposition

end Definition55ComposedHistoryRealization

/-- The exact dynamical statement (5.9) used by the paper to prove (5.5),
specialized to the concrete Definition-5.3 interaction context. -/
def Lemma55NoCrossCollisionIffAllEdgeNoninteractions
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition53DisjointMoleculePair N ell}
    {z0 : Definition51FullConfiguration d N}
    (history : Definition55ComposedHistoryRealization truncated molecules z0)
    (firstEvent : Definition53TruncatedMoleculeEvent
      truncated molecules.first z0)
    (secondEvent : Definition53TruncatedMoleculeEvent
      truncated molecules.second z0) : Prop :=
  Definition53NoCrossCollision truncated molecules z0 ↔
    ∀ edges : molecules.first.data.incidence.Edge ×
        molecules.second.data.incidence.Edge,
      Definition53EdgeNoninteraction
        (history.toInteractionContext firstEvent secondEvent)
        edges.1 edges.2

/-- The Cartesian edge product on the right-hand side of (5.5). -/
noncomputable def definition55Equation55EdgeProduct
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition53DisjointMoleculePair N ell}
    {z0 : Definition51FullConfiguration d N}
    (history : Definition55ComposedHistoryRealization truncated molecules z0)
    (firstEvent : Definition53TruncatedMoleculeEvent
      truncated molecules.first z0)
    (secondEvent : Definition53TruncatedMoleculeEvent
      truncated molecules.second z0) : ℝ :=
  ∏ edges : molecules.first.data.incidence.Edge ×
      molecules.second.data.incidence.Edge,
    definition53EdgeNoninteractionIndicator
      (history.toInteractionContext firstEvent secondEvent)
      edges.1 edges.2

/-- Equation (5.5), on the exact intersection of molecule-indicator supports.
All finite-product algebra is proved here; the first-event dynamics is kept in
the precisely typed (5.9) bridge. -/
theorem lemma55_equation55
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition53DisjointMoleculePair N ell}
    {z0 : Definition51FullConfiguration d N}
    (history : Definition55ComposedHistoryRealization truncated molecules z0)
    (firstEvent : Definition53TruncatedMoleculeEvent
      truncated molecules.first z0)
    (secondEvent : Definition53TruncatedMoleculeEvent
      truncated molecules.second z0)
    (collisionBridge : Lemma55NoCrossCollisionIffAllEdgeNoninteractions
      history firstEvent secondEvent) :
    definition53NoCrossCollisionIndicator truncated molecules z0 =
      definition55Equation55EdgeProduct history firstEvent secondEvent := by
  classical
  rw [definition55Equation55EdgeProduct]
  simp_rw [definition53EdgeNoninteractionIndicator]
  rw [definition55_finiteIndicatorProduct_eq_indicator_forall,
    definition53NoCrossCollisionIndicator]
  by_cases hcollision : Definition53NoCrossCollision truncated molecules z0
  · have hedge := collisionBridge.mp hcollision
    rw [if_pos hcollision, if_pos hedge]
  · have hedge : ¬ ∀ edges : molecules.first.data.incidence.Edge ×
        molecules.second.data.incidence.Edge,
        Definition53EdgeNoninteraction
          (history.toInteractionContext firstEvent secondEvent)
          edges.1 edges.2 := by
      intro h
      exact hcollision (collisionBridge.mpr h)
    rw [if_neg hcollision, if_neg hedge]

/-! ## Lemma 5.5(4): the unordered carrier in equation (5.6) -/

/-- An unordered, duplicate-free family of exactly `k` connected components
of one bounded full-particle-set molecule.  The carrier is a `Finset`, not an
ordered tuple.
The equivalence with the ambient edge-incidence quotient certifies that every
connected component occurs exactly once. -/
structure Definition55UnorderedComponentFamily
    (N ell Lambda Gamma k : ℕ)
    (IsComponent : Definition55ComponentRealizationPredicate N ell) where
  ambient : Definition55BoundedFullOneLayerCMolecule N ell Lambda Gamma
  members : Finset (Definition53OneLayerCMolecule N ell)
  card_members : members.card = k
  componentEquiv : {M // M ∈ members} ≃
    ambient.1.1.data.incidence.MoleculeComponent
  realizesComponent : ∀ member : {M // M ∈ members},
    IsComponent ambient.1 (componentEquiv member) member.1
  member_connected : ∀ member : {M // M ∈ members},
    Definition55MoleculeConnected member.1
  particleSet_nonempty : ∀ member : {M // M ∈ members},
    member.1.particleSet.Nonempty
  particleSets_disjoint : ∀ first second : {M // M ∈ members},
    first ≠ second →
      Disjoint first.1.particleSet second.1.particleSet
  particleSets_cover :
    members.biUnion (fun M => M.particleSet) =
      definition51FullParticleSubset N
  member_bounded : ∀ member : {M // M ∈ members},
    member.1.data.incidence.particleLineNumber ≤ Lambda ∧
      definition55MoleculeRecollisionNumber member.1 ≤ (Gamma : ℤ)

/-- The literal source range `k <= N`, encoded without a separate proof
argument.  Its value runs through `0,...,N`. -/
abbrev Definition55ComponentCount (N : ℕ) := Fin (N + 1)

/-- A duplicate-free exact enumeration of unordered `k`-component families. -/
abbrev Definition55UnorderedFamilyEnumeration
    (N ell Lambda Gamma : ℕ)
    (IsComponent : Definition55ComponentRealizationPredicate N ell)
    (count : Definition55ComponentCount N) :=
  Definition55FiniteEnumeration
    (Definition55UnorderedComponentFamily N ell Lambda Gamma count.1
      IsComponent)

/-- The nested finite index `sum_{k <= N} sum_{family}` printed in (5.6). -/
abbrev Definition55Equation56FamilyIndex
    {N ell Lambda Gamma : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (families : (count : Definition55ComponentCount N) →
      Definition55UnorderedFamilyEnumeration N ell Lambda Gamma
        IsComponent count) :=
  Σ count : Definition55ComponentCount N, Fin (families count).card

/-- Exact finite indexing for (5.6).

`ambientIndexEquiv` formalizes the paper's parenthetical statement that the
sum over unordered component families can equivalently be taken over full
molecules.  In particular it proves that no permutation of one family is
counted again, so no hidden `k!` factor occurs. -/
structure Definition55Equation56ExactEnumeration
    {N ell Lambda Gamma : ℕ}
    (IsComponent : Definition55ComponentRealizationPredicate N ell)
    (molecules : Definition55MoleculeEnumeration N ell Lambda Gamma) where
  families : (count : Definition55ComponentCount N) →
    Definition55UnorderedFamilyEnumeration N ell Lambda Gamma
      IsComponent count
  ambientIndexEquiv : Definition55Equation56FamilyIndex families ≃
    Fin molecules.card
  ambient_eq : ∀ index : Definition55Equation56FamilyIndex families,
    ((families index.1).equiv index.2).ambient =
      molecules.equiv (ambientIndexEquiv index)

namespace Definition55Equation56ExactEnumeration

/-- The unordered family selected by one nested `(k,family)` index. -/
def familyAt
    {N ell Lambda Gamma : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {molecules : Definition55MoleculeEnumeration N ell Lambda Gamma}
    (enumeration : Definition55Equation56ExactEnumeration
      IsComponent molecules)
    (index : Definition55Equation56FamilyIndex enumeration.families) :
    Definition55UnorderedComponentFamily N ell Lambda Gamma index.1.1
      IsComponent :=
  (enumeration.families index.1).equiv index.2

end Definition55Equation56ExactEnumeration

/-- A choice of one indexed presentation of an unordered family together
with all concrete Lemma-5.6 dynamics.  This presentation is auxiliary data
attached to a family already selected by the unordered summation carrier; it
does not create another summation index. -/
structure Definition55Equation56FamilyRealization
    {d N ell Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    {k : ℕ}
    (family : Definition55UnorderedComponentFamily
      N ell Lambda Gamma k IsComponent) where
  indexed : Definition55IndexedComponentFamily (k := k)
    IsComponent family.ambient.1
  indexed_members_exact : ∀ M : Definition53OneLayerCMolecule N ell,
    M ∈ family.members ↔
      ∃ index : Definition55ComponentLabel k, indexed.component index = M
  IsPrescribed : Definition56ComponentPrescriptionPredicates
    (d := d) (epsilon := epsilon) indexed
  prescribed : Definition56MoleculePrescribedDynamicsFamily
    indexed IsPrescribed
  lemma56 : Lemma56SourceClaim truncated family.ambient.1 indexed prescribed
  history : ∀ (z0 : Definition51FullConfiguration d N),
    (∀ index : Definition55ComponentLabel k,
      Definition53TruncatedMoleculeEvent truncated
        (indexed.component index) z0) →
      (pair : Definition55StrictComponentPair k) →
        Definition55ComposedHistoryRealization truncated
          (indexed.pair pair.first pair.second pair.first_ne_second) z0
  collisionBridge :
    ∀ (z0 : Definition51FullConfiguration d N)
      (componentEvents : ∀ index : Definition55ComponentLabel k,
        Definition53TruncatedMoleculeEvent truncated
          (indexed.component index) z0)
      (pair : Definition55StrictComponentPair k),
      Lemma55NoCrossCollisionIffAllEdgeNoninteractions
        (history z0 componentEvents pair)
        (componentEvents pair.first) (componentEvents pair.second)

/-- The component-indicator product in the first parenthesis of (5.6). -/
noncomputable def definition55Equation56ComponentIndicatorProduct
    {d N ell k Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family : Definition55UnorderedComponentFamily
      N ell Lambda Gamma k IsComponent}
    (realization : Definition55Equation56FamilyRealization truncated family)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  ∏ index : Definition55ComponentLabel k,
    definition53TruncatedMoleculeIndicator truncated
      (realization.indexed.component index) z0

/-- The complete indicator weight in the summand of (5.6).

Definition 5.3 declares the edge indicators well-defined only on the support
of both component indicators.  Consequently the edge product is evaluated
under the proof that all component events hold and is extended by zero off
that support.  Multiplication by the component-indicator product makes this
exactly the globally defined version of the printed expression. -/
noncomputable def definition55Equation56InteractionWeight
    {d N ell k Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family : Definition55UnorderedComponentFamily
      N ell Lambda Gamma k IsComponent}
    (realization : Definition55Equation56FamilyRealization truncated family)
    (z0 : Definition51FullConfiguration d N) : ℝ := by
  classical
  exact if componentEvents : ∀ index : Definition55ComponentLabel k,
      Definition53TruncatedMoleculeEvent truncated
        (realization.indexed.component index) z0 then
    definition55Equation56ComponentIndicatorProduct realization z0 *
      ∏ pair : Definition55StrictComponentPair k,
        definition55Equation55EdgeProduct
          (realization.history z0 componentEvents pair)
          (componentEvents pair.first) (componentEvents pair.second)
  else 0

/-- Replacing every molecule-pair indicator by its Cartesian edge product
does not change the (5.3) weight.  This proves the complete finite algebra
used in the passage from (5.3) and (5.5) to (5.6). -/
theorem definition55Equation56InteractionWeight_eq_equation53
    {d N ell k Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family : Definition55UnorderedComponentFamily
      N ell Lambda Gamma k IsComponent}
    (realization : Definition55Equation56FamilyRealization truncated family)
    (z0 : Definition51FullConfiguration d N) :
    definition55Equation56InteractionWeight realization z0 =
      definition55Equation53RightHandSide truncated realization.indexed z0 := by
  classical
  by_cases componentEvents : ∀ index : Definition55ComponentLabel k,
      Definition53TruncatedMoleculeEvent truncated
        (realization.indexed.component index) z0
  · rw [definition55Equation56InteractionWeight, dif_pos componentEvents,
      definition55Equation53RightHandSide,
      definition55Equation56ComponentIndicatorProduct]
    congr 1
    apply Finset.prod_congr rfl
    intro pair _
    exact (lemma55_equation55
      (realization.history z0 componentEvents pair)
      (componentEvents pair.first) (componentEvents pair.second)
      (realization.collisionBridge z0 componentEvents pair)).symm
  · rw [definition55Equation56InteractionWeight, dif_neg componentEvents,
      definition55Equation53RightHandSide]
    have hzero : (∏ index : Definition55ComponentLabel k,
        definition53TruncatedMoleculeIndicator truncated
          (realization.indexed.component index) z0) = 0 := by
      simp_rw [definition53TruncatedMoleculeIndicator]
      rw [definition55_finiteIndicatorProduct_eq_indicator_forall,
        if_neg componentEvents]
    rw [hzero]
    norm_num

/-- The density entering one family summand of (5.6). -/
def definition55Equation56RestrictedDensity
    {d N ell k Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family : Definition55UnorderedComponentFamily
      N ell Lambda Gamma k IsComponent}
    (realization : Definition55Equation56FamilyRealization truncated family)
    (f : Definition55Density d N) : Definition55Density d N :=
  definition55IndicatorOperator
    (definition55Equation56InteractionWeight realization) f

/-- The source identity leading to the restricted density in (5.6) holds
almost everywhere.  This follows internally from (5.3), (5.5), and the
pointwise finite-algebra theorem above. -/
theorem definition55Equation56RestrictedDensity_ae_eq
    {d N ell k Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family : Definition55UnorderedComponentFamily
      N ell Lambda Gamma k IsComponent}
    (realization : Definition55Equation56FamilyRealization truncated family)
    (f : Definition55Density d N) :
    definition55IndicatorOperator
        (definition53TruncatedMoleculeIndicator truncated family.ambient.1.1) f
      =ᵐ[volume]
        definition55Equation56RestrictedDensity realization f := by
  filter_upwards [lemma55_equation53 realization.lemma56] with z0 hweight
  rw [definition55IndicatorOperator,
    definition55Equation56RestrictedDensity,
    definition55IndicatorOperator,
    definition55Equation56InteractionWeight_eq_equation53,
    hweight]

/-- Equality of density representatives gives equality of their fiber-sum
transport operators; proof arguments for summability are irrelevant. -/
theorem definition55FlowOperator_eq_of_density_eq
    {X : Type*} {flow : X → X} {f g : X → ℝ}
    (hfg : f = g)
    (fSummable : Definition55FlowFiberSummable flow f)
    (gSummable : Definition55FlowFiberSummable flow g) :
    definition55FlowOperator flow f fSummable =
      definition55FlowOperator flow g gSummable := by
  subst g
  rfl

/-- Finite sums of fiber-summable densities remain fiber-summable. -/
theorem definition55FlowFiberSummable_fintype_sum
    {Index X : Type*} [Fintype Index]
    (flow : X → X) (density : Index → X → ℝ)
    (summable : ∀ index : Index,
      Definition55FlowFiberSummable flow (density index)) :
    Definition55FlowFiberSummable flow
      (fun input => ∑ index : Index, density index input) := by
  classical
  intro output
  have finiteSumSummable : ∀ indices : Finset Index,
      Summable (fun input : Definition55FlowPreimage flow output =>
        ∑ index ∈ indices, density index input.1) := by
    intro indices
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert index indices hnotMem inductionHypothesis =>
        simpa [Finset.sum_insert hnotMem] using
          (summable index output).add inductionHypothesis
  simpa using finiteSumSummable Finset.univ

/-- A fiber-sum flow operator distributes over a finite sum of densities. -/
theorem definition55FlowOperator_fintype_sum
    {Index X : Type*} [Fintype Index]
    (flow : X → X) (density : Index → X → ℝ)
    (summable : ∀ index : Index,
      Definition55FlowFiberSummable flow (density index)) :
    definition55FlowOperator flow
        (fun input => ∑ index : Index, density index input)
        (definition55FlowFiberSummable_fintype_sum flow density summable) =
      fun output => ∑ index : Index,
        definition55FlowOperator flow (density index)
          (summable index) output := by
  classical
  funext output
  rw [definition55FlowOperator_eq_tsum]
  change (∑' input : Definition55FlowPreimage flow output,
      ∑ index : Index, density index input.1) =
    ∑ index : Index,
      ∑' input : Definition55FlowPreimage flow output,
        density index input.1
  simpa using Summable.tsum_finsetSum
    (s := Finset.univ)
    (fun index _ => summable index output)

/-- Restriction of `f` to the full-molecule indicator associated with one
unordered family. -/
noncomputable def definition55Equation56MoleculeRestrictedDensity
    {d N ell Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition55MoleculeEnumeration N ell Lambda Gamma}
    (enumeration : Definition55Equation56ExactEnumeration
      IsComponent molecules)
    (index : Definition55Equation56FamilyIndex enumeration.families)
    (f : Definition55Density d N) : Definition55Density d N :=
  definition55IndicatorOperator
    (definition53TruncatedMoleculeIndicator truncated
      (enumeration.familyAt index).ambient.1.1) f

/-- Multiplication by a molecule indicator is pointwise supported on that
molecule event. -/
theorem definition55Equation56MoleculeRestrictedDensity_supported
    {d N ell Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition55MoleculeEnumeration N ell Lambda Gamma}
    (enumeration : Definition55Equation56ExactEnumeration
      IsComponent molecules)
    (index : Definition55Equation56FamilyIndex enumeration.families)
    (f : Definition55Density d N) :
    Definition55SupportedOn
      (definition55MoleculeSupportSet truncated
        (enumeration.familyAt index).ambient.1.1)
      (definition55Equation56MoleculeRestrictedDensity
        (truncated := truncated) enumeration index f) := by
  intro z0 hnotMem
  have hnotEvent : ¬ Definition53TruncatedMoleculeEvent truncated
      (enumeration.familyAt index).ambient.1.1 z0 := hnotMem
  have hindicator : definition53TruncatedMoleculeIndicator truncated
      (enumeration.familyAt index).ambient.1.1 z0 = 0 :=
    (definition53TruncatedMoleculeIndicator_eq_zero_iff
      truncated (enumeration.familyAt index).ambient.1.1 z0).2 hnotEvent
  rw [definition55Equation56MoleculeRestrictedDensity,
    definition55IndicatorOperator, hindicator, zero_mul]

/-- The exact representative choice needed to feed (5.6) to the pointwise
fiber-sum interface.  The preceding theorem proves this equality almost
everywhere; this boundary records the choice of pointwise representatives
without silently upgrading an AE statement. -/
def Lemma55Equation56RepresentativeClaim
    {d N ell k Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family : Definition55UnorderedComponentFamily
      N ell Lambda Gamma k IsComponent}
    (realization : Definition55Equation56FamilyRealization truncated family)
    (f : Definition55Density d N) : Prop :=
  definition55IndicatorOperator
      (definition53TruncatedMoleculeIndicator truncated family.ambient.1.1) f =
    definition55Equation56RestrictedDensity realization f

/-- The exact partition of a density by the unordered family enumeration,
obtained from (5.2) and the certified bijection with molecules whose particle
set is `[N]`. -/
theorem definition55Equation56_density_partition
    {d N ell Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition55MoleculeEnumeration N ell Lambda Gamma}
    (uniqueReduction : Lemma55UniqueBoundedReductionClaim
      (ell := ell) truncated)
    (enumeration : Definition55Equation56ExactEnumeration
      IsComponent molecules)
    (f : Definition55Density d N) :
    f = fun z0 =>
      ∑ index : Definition55Equation56FamilyIndex enumeration.families,
        definition55Equation56MoleculeRestrictedDensity
          (truncated := truncated) enumeration index f z0 := by
  funext z0
  classical
  have hone := lemma55_equation52 truncated molecules uniqueReduction z0
  rw [definition55Equation52Sum] at hone
  calc
    f z0 = (1 : ℝ) * f z0 := by ring
    _ = (∑ moleculeIndex : Fin molecules.card,
          definition53TruncatedMoleculeIndicator truncated
            (molecules.equiv moleculeIndex).1.1 z0) * f z0 := by
          rw [hone]
    _ = ∑ moleculeIndex : Fin molecules.card,
          definition53TruncatedMoleculeIndicator truncated
              (molecules.equiv moleculeIndex).1.1 z0 * f z0 := by
          rw [Finset.sum_mul]
    _ = ∑ index : Definition55Equation56FamilyIndex enumeration.families,
          definition53TruncatedMoleculeIndicator truncated
              (enumeration.familyAt index).ambient.1.1 z0 * f z0 := by
          rw [← enumeration.ambientIndexEquiv.sum_comp]
          apply Fintype.sum_congr
          intro index
          rw [← enumeration.ambient_eq index]
          rfl
    _ = ∑ index : Definition55Equation56FamilyIndex enumeration.families,
          definition55Equation56MoleculeRestrictedDensity
            (truncated := truncated) enumeration index f z0 := by
          apply Fintype.sum_congr
          intro index
          rfl

/-- One concrete summand on the right of (5.6). -/
noncomputable def definition55Equation56FamilySummand
    {d N ell k Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family : Definition55UnorderedComponentFamily
      N ell Lambda Gamma k IsComponent}
    (realization : Definition55Equation56FamilyRealization truncated family)
    (time : ℝ≥0) (f : Definition55Density d N)
    (summable : Definition55FlowFiberSummable
      (definition56MoleculeProductFlowMap realization.prescribed time)
      (definition55Equation56RestrictedDensity realization f)) :
    Definition55Density d N :=
  definition56MoleculeProductFlowOperator realization.prescribed time
    (definition55Equation56RestrictedDensity realization f) summable

/-- The literal nested right-hand side `sum_{k <= N} sum_{families}` of
equation (5.6). -/
noncomputable def definition55Equation56RightHandSide
    {d N ell Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition55MoleculeEnumeration N ell Lambda Gamma}
    (enumeration : Definition55Equation56ExactEnumeration
      IsComponent molecules)
    (realization :
      (index : Definition55Equation56FamilyIndex enumeration.families) →
        Definition55Equation56FamilyRealization truncated
          (enumeration.familyAt index))
    (time : ℝ≥0) (f : Definition55Density d N)
    (summable : ∀ index : Definition55Equation56FamilyIndex
        enumeration.families,
      Definition55FlowFiberSummable
        (definition56MoleculeProductFlowMap
          (realization index).prescribed time)
        (definition55Equation56RestrictedDensity
          (realization index) f)) :
    Definition55Density d N :=
  fun output =>
    ∑ count : Definition55ComponentCount N,
      ∑ slot : Fin (enumeration.families count).card,
        definition55Equation56FamilySummand
          (realization ⟨count, slot⟩) time f (summable ⟨count, slot⟩)
          output

/-- The sigma-indexed and visibly nested forms of the right-hand side of
(5.6) agree. -/
theorem definition55Equation56RightHandSide_eq_sigmaSum
    {d N ell Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition55MoleculeEnumeration N ell Lambda Gamma}
    (enumeration : Definition55Equation56ExactEnumeration
      IsComponent molecules)
    (realization :
      (index : Definition55Equation56FamilyIndex enumeration.families) →
        Definition55Equation56FamilyRealization truncated
          (enumeration.familyAt index))
    (time : ℝ≥0) (f : Definition55Density d N)
    (summable : ∀ index : Definition55Equation56FamilyIndex
        enumeration.families,
      Definition55FlowFiberSummable
        (definition56MoleculeProductFlowMap
          (realization index).prescribed time)
        (definition55Equation56RestrictedDensity
          (realization index) f)) :
    definition55Equation56RightHandSide enumeration realization time f
        summable =
      fun output =>
        ∑ index : Definition55Equation56FamilyIndex enumeration.families,
          definition55Equation56FamilySummand
            (realization index) time f (summable index) output := by
  funext output
  exact (Fintype.sum_sigma (fun index :
    Definition55Equation56FamilyIndex enumeration.families =>
      definition55Equation56FamilySummand
        (realization index) time f (summable index) output)).symm

/-- Equation (5.6).

The conclusion is the exact finite operator identity printed in the paper:
the outer index is `k <= N`, the inner carrier consists of unordered
duplicate-free component families, and each summand is the concrete product
of molecule-prescribed flows applied to the component and edge indicators.

The hypotheses separate the source's dynamical and measure-theoretic inputs
from the finite algebra proved in this file:

* `uniqueReduction` is Remark 3.9 plus the truncation bounds used in (5.2);
* each family realization contains the exact Lemma-5.6 flow claim and the
  (5.9) first-cross-event bridge used in (5.5);
* `representative` and `supportTransfer` make explicit the passage from the
  paper's null-set convention to pointwise density representatives;
* the three remaining families of hypotheses are precisely the signed
  fiber-summability obligations.
-/
theorem lemma55_equation56
    {d N ell Lambda Gamma : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {molecules : Definition55MoleculeEnumeration N ell Lambda Gamma}
    (uniqueReduction : Lemma55UniqueBoundedReductionClaim
      (ell := ell) truncated)
    (enumeration : Definition55Equation56ExactEnumeration
      IsComponent molecules)
    (realization :
      (index : Definition55Equation56FamilyIndex enumeration.families) →
        Definition55Equation56FamilyRealization truncated
          (enumeration.familyAt index))
    (f : Definition55Density d N)
    (time : ℝ≥0) (htime : time ∈ Set.Icc 0 tau)
    (representative : ∀ index : Definition55Equation56FamilyIndex
        enumeration.families,
      Lemma55Equation56RepresentativeClaim (realization index) f)
    (supportTransfer : ∀ index : Definition55Equation56FamilyIndex
        enumeration.families,
      Lemma55Equation54SupportTransferClaim truncated
        (enumeration.familyAt index).ambient.1
        (realization index).indexed
        (definition55Equation56MoleculeRestrictedDensity
          (truncated := truncated) enumeration index f))
    (fullSummable : Definition55FlowFiberSummable
      (definition56TruncatedFullFlowMap truncated time) f)
    (truncatedRestrictedSummable :
      ∀ index : Definition55Equation56FamilyIndex enumeration.families,
        Definition55FlowFiberSummable
          (definition56TruncatedFullFlowMap truncated time)
          (definition55Equation56MoleculeRestrictedDensity
            (truncated := truncated) enumeration index f))
    (moleculeRestrictedSummable :
      ∀ index : Definition55Equation56FamilyIndex enumeration.families,
        Definition55FlowFiberSummable
          (definition56MoleculeProductFlowMap
            (realization index).prescribed time)
          (definition55Equation56MoleculeRestrictedDensity
            (truncated := truncated) enumeration index f))
    (interactionRestrictedSummable :
      ∀ index : Definition55Equation56FamilyIndex enumeration.families,
        Definition55FlowFiberSummable
          (definition56MoleculeProductFlowMap
            (realization index).prescribed time)
          (definition55Equation56RestrictedDensity
            (realization index) f)) :
    definition56TruncatedFullFlowOperator truncated time f fullSummable =
      definition55Equation56RightHandSide enumeration realization time f
        interactionRestrictedSummable := by
  classical
  let restricted :
      Definition55Equation56FamilyIndex enumeration.families →
        Definition55Density d N :=
    fun index => definition55Equation56MoleculeRestrictedDensity
      (truncated := truncated) enumeration index f
  have restrictedSumSummable : Definition55FlowFiberSummable
      (definition56TruncatedFullFlowMap truncated time)
      (fun input => ∑ index : Definition55Equation56FamilyIndex
        enumeration.families, restricted index input) :=
    definition55FlowFiberSummable_fintype_sum
      (definition56TruncatedFullFlowMap truncated time) restricted
      truncatedRestrictedSummable
  have densityPartition : f = fun input =>
      ∑ index : Definition55Equation56FamilyIndex enumeration.families,
        restricted index input := by
    simpa only [restricted] using
      definition55Equation56_density_partition
        uniqueReduction enumeration f
  have splitTransport :
      definition56TruncatedFullFlowOperator truncated time f fullSummable =
        fun output =>
          ∑ index : Definition55Equation56FamilyIndex enumeration.families,
            definition55FlowOperator
              (definition56TruncatedFullFlowMap truncated time)
              (restricted index) (truncatedRestrictedSummable index) output := by
    calc
      definition56TruncatedFullFlowOperator truncated time f fullSummable =
          definition55FlowOperator
            (definition56TruncatedFullFlowMap truncated time)
            (fun input => ∑ index : Definition55Equation56FamilyIndex
              enumeration.families, restricted index input)
            restrictedSumSummable := by
          exact definition55FlowOperator_eq_of_density_eq densityPartition
            fullSummable restrictedSumSummable
      _ = fun output =>
          ∑ index : Definition55Equation56FamilyIndex enumeration.families,
            definition55FlowOperator
              (definition56TruncatedFullFlowMap truncated time)
              (restricted index) (truncatedRestrictedSummable index) output := by
          exact definition55FlowOperator_fintype_sum
            (definition56TruncatedFullFlowMap truncated time) restricted
            truncatedRestrictedSummable
  have summandEquality : ∀ index : Definition55Equation56FamilyIndex
      enumeration.families,
      definition55FlowOperator
          (definition56TruncatedFullFlowMap truncated time)
          (restricted index) (truncatedRestrictedSummable index) =
        definition55Equation56FamilySummand
          (realization index) time f
          (interactionRestrictedSummable index) := by
    intro index
    have supported : Definition55SupportedOn
        (definition55MoleculeSupportSet truncated
          (enumeration.familyAt index).ambient.1.1)
        (restricted index) := by
      simpa only [restricted] using
        definition55Equation56MoleculeRestrictedDensity_supported
          (truncated := truncated) enumeration index f
    have factorized := lemma55_equation54
      (realization index).lemma56 (restricted index) supported
      (supportTransfer index) time htime
      (truncatedRestrictedSummable index)
      (moleculeRestrictedSummable index)
    have representativeEquality : restricted index =
        definition55Equation56RestrictedDensity (realization index) f := by
      simpa only [restricted,
        definition55Equation56MoleculeRestrictedDensity,
        Lemma55Equation56RepresentativeClaim] using
          representative index
    have transportedRepresentative :=
      definition55FlowOperator_eq_of_density_eq representativeEquality
        (moleculeRestrictedSummable index)
        (interactionRestrictedSummable index)
    exact factorized.trans transportedRepresentative
  calc
    definition56TruncatedFullFlowOperator truncated time f fullSummable =
        fun output =>
          ∑ index : Definition55Equation56FamilyIndex enumeration.families,
            definition55FlowOperator
              (definition56TruncatedFullFlowMap truncated time)
              (restricted index) (truncatedRestrictedSummable index) output :=
      splitTransport
    _ = fun output =>
        ∑ index : Definition55Equation56FamilyIndex enumeration.families,
          definition55Equation56FamilySummand
            (realization index) time f
            (interactionRestrictedSummable index) output := by
      funext output
      apply Fintype.sum_congr
      intro index
      exact congrFun (summandEquality index) output
    _ = definition55Equation56RightHandSide enumeration realization time f
          interactionRestrictedSummable :=
      (definition55Equation56RightHandSide_eq_sigmaSum
        enumeration realization time f interactionRestrictedSummable).symm

end

end Boltzmann.HardSphere
