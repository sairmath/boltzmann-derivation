module

public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedFactorizedWiring
public import Boltzmann.HardSphere.ExactPenroseEquation529RetainedCarrierFactors

/-!
# Bounded retained `AL'(F)` factors for equation (5.29)

Equation (5.29) contains the finite product of noninteraction factors indexed
by the allowed-prime pairs `AL'(F)`.  A retained equation-(5.29) boundary
already provides the literal finite index type
`Definition510AllowedPrimeIndex`, its ambient factors, and their product
theorem.  Factorwise normalization additionally needs the explicit locality
predicate from `ExactPenroseEquation529RetainedCarrierFactors`.

Not every fixed-`N` bounded molecule is a retained `F_Lambda` molecule.  This
module therefore does not require a retained boundary for every bounded
molecule.  Instead, a decidable predicate marks the bounded molecules for
which retained data have actually been supplied.  The total bounded factor
family has an index canonically equivalent to the literal `AL'(F)` index on
that domain and an empty index type off the domain, so its off-domain
multiplier is the canonical empty-product unit.  On the retained branch,
factor and product recovery are literal.

The naturality structure records exactly the remaining cross-molecule data:
invariance of retained-domain membership, transport of the literal `AL'(F)`
indices, and covariance of their chosen interaction contexts.  These are
assumptions, not consequences manufactured from the retained boundary.
In particular, the paper's Part 2 property (3) states invariance of `AL(F)`,
whereas equation (5.29) uses `AL'(F)` after the split in (5.21)-(5.22).
This closes only the bounded `AL'(F)` factor frontier.  It does not identify
the retained data's separately supplied truncated dynamics or associated
transport with a global equation-(5.29) presentation.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

variable {d N ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

namespace Definition510Equation529RetainedBoundary

variable {s : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}

/-- Regard the retained molecule of a retained boundary as a fixed-`N`
bounded molecule, using its certified ambient realization. -/
def toBoundedMolecule
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57BoundedOneLayerMolecule N ell :=
  ⟨realization.retained,
    (definition57ExactAmbientRealization_nonempty_iff_labelsInAmbientRange
      realization.retained).mp
      ⟨realization.equation510Boundary.ambient⟩⟩

end Definition510Equation529RetainedBoundary

/-- All data needed to place the literal retained `AL'(F)` factors on one
specified bounded molecule.

The equality prevents the selection forest and retained boundary from being
silently attached to an unrelated bounded molecule.  The locality field is
the explicit unresolved witness-context locality input required to normalize
each ambient noninteraction factor. -/
structure Definition510Equation529BoundedRetainedAllowedPrimeDatum
    (d N ell Lambda Gamma : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (M : Definition57BoundedOneLayerMolecule N ell) where
  s : ℕ
  s_le_N : s ≤ N
  base : Definition55FullOneLayerCMolecule N ell
  F : Definition510SelectionForest base s_le_N Lambda
  realization : Definition510Equation529RetainedBoundary (d := d)
    base s_le_N Lambda two_le_Lambda Gamma F epsilon tau
  bounded_eq : realization.toBoundedMolecule = M
  locality :
    Definition510Equation529RetainedBoundary.Definition510Equation529AllowedPrimeFactorLocality
      realization

namespace Definition510Equation529BoundedRetainedAllowedPrimeDatum

variable {M : Definition57BoundedOneLayerMolecule N ell}

/-- The paper's literal `AL'(F)` subtype for this retained datum. -/
abbrev Index
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M) :=
  Definition510AllowedPrimeIndex datum.base datum.s_le_N Lambda
    two_le_Lambda datum.F

/-- Transport the retained carrier boundary across the datum's equality with
the specified bounded molecule. -/
def carrierBoundary
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M) :
    Definition57ExactEquation510CarrierBoundary N ell M.1 := by
  rw [← datum.bounded_eq]
  exact datum.realization.equation510Boundary

/-- One literal `AL'(F)` noninteraction factor pulled back to the normalized
carrier of the specified bounded molecule. -/
def normalizedFactor
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
    (index : datum.Index) :
    Definition57Function
      (Boltzmann.Configuration d
        M.1.molecule.data.incidence.lineCount) :=
  definition57ExactEquation510NormalizeAmbientFactor datum.carrierBoundary
    (datum.realization.retainedAllowedPrimeAmbientFactor index)

/-- The supplied locality predicate for a literal `AL'(F)` factor, transported
to the specified bounded molecule. -/
theorem normalizedFactor_dependsOnly
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
    (index : datum.Index) :
    Definition51FunctionDependsOnlyOn
      datum.carrierBoundary.ambient.particleSet
      (datum.realization.retainedAllowedPrimeAmbientFactor index) := by
  cases datum with
  | mk s s_le_N base F realization bounded_eq locality =>
    subst M
    exact locality index

/-- Evaluation through the exact carrier chart recovers the literal ambient
`AL'(F)` noninteraction factor. -/
theorem normalizedFactor_chart_restrict
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
    (index : datum.Index)
    (z0 : Definition51FullConfiguration d N) :
    datum.normalizedFactor index
        (definition57ExactEquation510CarrierChart datum.carrierBoundary
          (definition51RestrictConfiguration
            datum.carrierBoundary.ambient.particleSet z0)) =
      datum.realization.retainedAllowedPrimeAmbientFactor index z0 :=
  definition57ExactEquation510NormalizeAmbientFactor_chart_restrict
    datum.carrierBoundary
    (datum.realization.retainedAllowedPrimeAmbientFactor index)
    (datum.normalizedFactor_dependsOnly index) z0

end Definition510Equation529BoundedRetainedAllowedPrimeDatum

/-- A partial retained-data assignment on the fixed-`N` bounded domain.

Only molecules satisfying `active` carry a retained `F_Lambda` datum.  Thus
this structure does not assert the false total premise that every bounded
molecule is retained. -/
structure Definition510Equation529BoundedRetainedAllowedPrimeDomain
    (d N ell Lambda Gamma : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (epsilon : ℝ) (tau : PositiveLayerWidth) where
  /-- Membership in the explicitly supplied retained-data domain. -/
  active : Definition57BoundedOneLayerMolecule N ell → Prop
  /-- Decidability used to make the total index family finite. -/
  activeDecidable : DecidablePred active
  /-- A literal retained datum for every selected member of the domain. -/
  retained : ∀ (M : Definition57BoundedOneLayerMolecule N ell), active M →
    Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M

namespace Definition510Equation529BoundedRetainedAllowedPrimeDomain

variable (family : Definition510Equation529BoundedRetainedAllowedPrimeDomain
  d N ell Lambda Gamma two_le_Lambda epsilon tau)

/-- A type-valued package of an active-domain proof.  Packaging the proof in
a subtype permits a finite dependent index without assuming all molecules are
active. -/
abbrev ActiveWitness (M : Definition57BoundedOneLayerMolecule N ell) :=
  { _unit : Unit // family.active M }

/-- The total bounded factor index: a retained-domain witness paired with one
literal `AL'(F)` index.  It is empty when the molecule is outside the retained
domain. -/
def Index (M : Definition57BoundedOneLayerMolecule N ell) : Type :=
  Σ active : family.ActiveWitness M,
    (family.retained M active.property).Index

/-- Finiteness of the total bounded factor index. -/
@[reducible] noncomputable def indexFintype
    (M : Definition57BoundedOneLayerMolecule N ell) : Fintype (family.Index M) := by
  letI := family.activeDecidable M
  unfold Index ActiveWitness
  infer_instance

/-- The normalized literal factor selected by a total bounded index. -/
def factor
    (M : Definition57BoundedOneLayerMolecule N ell)
    (entry : family.Index M) :
    Definition57Function
      (Boltzmann.Configuration d
        M.1.molecule.data.incidence.lineCount) :=
  (family.retained M entry.1.property).normalizedFactor entry.2

/-- On an active molecule, the total index is equivalent to the literal
`AL'(F)` index of its retained datum. -/
def activeIndexEquiv
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active : family.active M) :
    family.Index M ≃ (family.retained M active).Index where
  toFun entry := by
    simpa only [Subsingleton.elim entry.1.property active] using entry.2
  invFun index := ⟨⟨(), active⟩, index⟩
  left_inv entry := by
    rcases entry with ⟨⟨unitValue, entryActive⟩, index⟩
    cases unitValue
    simp only
  right_inv index := by
    simp only

/-- Under the active-index equivalence, the total factor is definitionally the
normalized literal `AL'(F)` factor. -/
theorem factor_activeIndexEquiv_symm
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active : family.active M)
    (index : (family.retained M active).Index)
    (z : Boltzmann.Configuration d
      M.1.molecule.data.incidence.lineCount) :
    family.factor M (family.activeIndexEquiv M active |>.symm index) z =
      (family.retained M active).normalizedFactor index z := by
  rfl

/-- On the retained branch, the total factor evaluated through the exact
carrier chart recovers the literal ambient `AL'(F)` factor. -/
theorem factor_chart_restrict_of_active
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active : family.active M)
    (index : (family.retained M active).Index)
    (z0 : Definition51FullConfiguration d N) :
    family.factor M (family.activeIndexEquiv M active |>.symm index)
        (definition57ExactEquation510CarrierChart
          (family.retained M active).carrierBoundary
          (definition51RestrictConfiguration
            (family.retained M active).carrierBoundary.ambient.particleSet z0)) =
      (family.retained M active).realization.retainedAllowedPrimeAmbientFactor
        index z0 := by
  rw [family.factor_activeIndexEquiv_symm M active index]
  exact (family.retained M active).normalizedFactor_chart_restrict index z0

/-- The honest total fixed-`N` bounded factor family: literal retained factors
on the selected domain and no indices off that domain. -/
def factorFamily :
    Definition510Equation529BoundedCarrierExactFactorFamily d N ell where
  Index := family.Index
  indexFintype := family.indexFintype
  factor := family.factor

/-- Outside the retained-data domain, the total multiplier is the empty
product `1`. -/
theorem multiplier_eq_one_of_not_active
    (M : Definition57BoundedOneLayerMolecule N ell)
    (inactive : ¬ family.active M)
    (z : Boltzmann.Configuration d
      M.1.molecule.data.incidence.lineCount) :
    family.factorFamily.multiplier M z = 1 := by
  classical
  letI := family.indexFintype M
  letI : IsEmpty (family.Index M) :=
    ⟨fun entry => inactive entry.1.property⟩
  simp only [Definition510Equation529BoundedCarrierExactFactorFamily.multiplier,
    factorFamily]
  change (∏ entry : family.Index M, family.factor M entry z) = 1
  exact Fintype.prod_empty _

/-- On the retained branch, the total multiplier is exactly the normalized
literal `AL'(F)` noninteraction multiplier. -/
theorem multiplier_eq_of_active
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active : family.active M)
    (z : Boltzmann.Configuration d
      M.1.molecule.data.incidence.lineCount) :
    family.factorFamily.multiplier M z =
      definition57ExactEquation510NormalizeAmbientFactor
        (family.retained M active).carrierBoundary
        (family.retained M active).realization.allowedPrimeNoninteractionMultiplier z := by
  classical
  letI := family.indexFintype M
  simp only [Definition510Equation529BoundedCarrierExactFactorFamily.multiplier,
    factorFamily]
  change (∏ entry : family.Index M, family.factor M entry z) = _
  rw [Fintype.prod_equiv (family.activeIndexEquiv M active)
    (fun entry => family.factor M entry z)
    (fun index => (family.retained M active).normalizedFactor index z)]
  · change (∏ index : (family.retained M active).Index,
        (family.retained M active).realization.retainedAllowedPrimeAmbientFactor
          index
          (definition51MergeConfiguration
            (family.retained M active).carrierBoundary.ambient.particleSet
            ((definition57ExactEquation510CarrierChart (d := d)
              (family.retained M active).carrierBoundary).symm z) 0)) = _
    exact (family.retained M active).realization
      |>.retainedAllowedPrimeAmbientFactor_product_eq
        (definition51MergeConfiguration
          (family.retained M active).carrierBoundary.ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            (family.retained M active).carrierBoundary).symm z) 0)
  · intro entry
    rcases entry with ⟨⟨unitValue, entryActive⟩, index⟩
    cases unitValue
    cases Subsingleton.elim entryActive active
    rfl

/-- On the retained branch and through the exact carrier chart, the total
multiplier recovers the literal ambient `AL'(F)` product used in (5.29). -/
theorem multiplier_chart_restrict_of_active
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active : family.active M)
    (z0 : Definition51FullConfiguration d N) :
    family.factorFamily.multiplier M
        (definition57ExactEquation510CarrierChart
          (family.retained M active).carrierBoundary
          (definition51RestrictConfiguration
            (family.retained M active).carrierBoundary.ambient.particleSet z0)) =
      (family.retained M active).realization.allowedPrimeNoninteractionMultiplier z0 := by
  rw [family.multiplier_eq_of_active M active]
  have multiplierDepends : Definition51FunctionDependsOnlyOn
      (family.retained M active).carrierBoundary.ambient.particleSet
      (family.retained M active).realization.allowedPrimeNoninteractionMultiplier := by
    intro first second hrestriction
    rw [← (family.retained M active).realization
          |>.retainedAllowedPrimeAmbientFactor_product_eq first,
      ← (family.retained M active).realization
          |>.retainedAllowedPrimeAmbientFactor_product_eq second]
    exact (definition51FunctionDependsOnlyOn_fintypeProduct
      (family.retained M active).carrierBoundary.ambient.particleSet
      (family.retained M active).realization.retainedAllowedPrimeAmbientFactor
      (family.retained M active).normalizedFactor_dependsOnly)
        first second hrestriction
  exact definition57ExactEquation510NormalizeAmbientFactor_chart_restrict
    (family.retained M active).carrierBoundary
    (family.retained M active).realization.allowedPrimeNoninteractionMultiplier
    multiplierDepends z0

end Definition510Equation529BoundedRetainedAllowedPrimeDomain

/-- The concrete bounded carrier-exact factor family associated to an honest
selected retained-data domain. -/
def definition510Equation529BoundedRetainedAllowedPrimeFactorFamily
    (family : Definition510Equation529BoundedRetainedAllowedPrimeDomain
      d N ell Lambda Gamma two_le_Lambda epsilon tau) :
    Definition510Equation529BoundedCarrierExactFactorFamily d N ell :=
  family.factorFamily

/-- A sufficient explicit boundary for factorwise naturality of the
retained-domain extension.

Membership invariance is needed to obtain an equivalence of the total index
types.  On the retained branch, index transport and interaction-event
covariance are recorded separately.  The latter deliberately exposes the
remaining dependence on the chosen Definition-5.3 reduction witnesses. -/
structure Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality
    (family : Definition510Equation529BoundedRetainedAllowedPrimeDomain
      d N ell Lambda Gamma two_le_Lambda epsilon tau) where
  /-- Retained-domain membership is invariant under the bounded relabeling. -/
  active_iff : ∀
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (_relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target),
      family.active source ↔ family.active target
  /-- The literal `AL'(F)` index types are equivalent on the retained branch. -/
  indexEquiv_active : ∀
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (_relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (sourceActive : family.active source)
    (targetActive : family.active target),
      (family.retained source sourceActive).Index ≃
        (family.retained target targetActive).Index
  /-- Corresponding allowed-prime interaction events agree after the induced
  ambient relabeling, including the selected interaction contexts. -/
  interaction_iff_active : ∀
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (sourceActive : family.active source)
    (targetActive : family.active target)
    (sourceIndex : (family.retained source sourceActive).Index)
    (targetZ : Definition51FullConfiguration d N),
      (family.retained target targetActive).realization.allowedPrimeInteraction
          (indexEquiv_active source target relabeling sourceActive targetActive
            sourceIndex) targetZ ↔
        (family.retained source sourceActive).realization.allowedPrimeInteraction
          sourceIndex
          (definition51RelabelFullConfiguration
            (definition57ExactEquation510InducedAmbientPermutation relabeling
              (family.retained source sourceActive).carrierBoundary.ambient
              (family.retained target targetActive).carrierBoundary.ambient)
            targetZ)

namespace Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality

variable {family : Definition510Equation529BoundedRetainedAllowedPrimeDomain
  d N ell Lambda Gamma two_le_Lambda epsilon tau}

/-- Extend the retained-branch index equivalence to the total subtype-index
family.  Membership invariance handles the empty off-domain branch. -/
def indexEquiv
    (natural : Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality family)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target) :
    family.Index source ≃ family.Index target where
  toFun entry :=
    let targetActive :=
      (natural.active_iff source target relabeling).mp entry.1.property
    ⟨⟨(), targetActive⟩,
      natural.indexEquiv_active source target relabeling entry.1.property
        targetActive entry.2⟩
  invFun entry :=
    let sourceActive :=
      (natural.active_iff source target relabeling).mpr entry.1.property
    ⟨⟨(), sourceActive⟩,
      (natural.indexEquiv_active source target relabeling sourceActive
        entry.1.property).symm entry.2⟩
  left_inv entry := by
    rcases entry with ⟨⟨unitValue, sourceActive⟩, sourceIndex⟩
    cases unitValue
    simp only
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · simp
  right_inv entry := by
    rcases entry with ⟨⟨unitValue, targetActive⟩, targetIndex⟩
    cases unitValue
    simp only
    apply Sigma.ext
    · exact Subsingleton.elim _ _
    · simp

/-- The retained-branch interaction equivalence implies covariance of each
literal ambient `AL'(F)` noninteraction factor. -/
theorem ambientFactor_covariant_active
    (natural : Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality family)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (sourceActive : family.active source)
    (targetActive : family.active target)
    (sourceIndex : (family.retained source sourceActive).Index)
    (targetZ : Definition51FullConfiguration d N) :
    (family.retained target targetActive).realization.retainedAllowedPrimeAmbientFactor
        (natural.indexEquiv_active source target relabeling sourceActive
          targetActive sourceIndex) targetZ =
      (family.retained source sourceActive).realization.retainedAllowedPrimeAmbientFactor
        sourceIndex
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation relabeling
            (family.retained source sourceActive).carrierBoundary.ambient
            (family.retained target targetActive).carrierBoundary.ambient)
          targetZ) := by
  change (family.retained target targetActive).realization.allowedPrimeNoninteractionFactor
      (natural.indexEquiv_active source target relabeling sourceActive
        targetActive sourceIndex) targetZ =
    (family.retained source sourceActive).realization.allowedPrimeNoninteractionFactor
      sourceIndex
      (definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family.retained source sourceActive).carrierBoundary.ambient
          (family.retained target targetActive).carrierBoundary.ambient)
        targetZ)
  rw [← (family.retained target targetActive).realization
        |>.one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor,
    ← (family.retained source sourceActive).realization
        |>.one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor]
  unfold Definition510Equation529RetainedBoundary.allowedPrimeInteractionIndicator
  unfold Boltzmann.Combinatorics.penroseEventIndicator
  rw [propext (natural.interaction_iff_active source target relabeling
    sourceActive targetActive sourceIndex targetZ)]

/-- The three explicit naturality inputs imply covariance of every normalized
`AL'(F)` factor. -/
theorem normalizedFactor_covariant
    (natural : Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality family)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (sourceIndex : family.Index source)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount) :
    family.factor target
        (natural.indexEquiv source target relabeling sourceIndex) targetZ =
      family.factor source sourceIndex
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  rcases sourceIndex with ⟨⟨unitValue, sourceActive⟩, sourceIndex⟩
  cases unitValue
  have targetActive :=
    (natural.active_iff source target relabeling).mp sourceActive
  change (family.retained target targetActive).normalizedFactor
        (natural.indexEquiv_active source target relabeling sourceActive
          targetActive sourceIndex) targetZ =
    (family.retained source sourceActive).normalizedFactor sourceIndex
      (definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso targetZ)
  unfold Definition510Equation529BoundedRetainedAllowedPrimeDatum.normalizedFactor
  unfold definition57ExactEquation510NormalizeAmbientFactor
  rw [definition57ExactEquation510_permuted_merged_eq
    (family.retained source sourceActive).carrierBoundary
    (family.retained target targetActive).carrierBoundary relabeling targetZ]
  exact natural.ambientFactor_covariant_active source target relabeling
    sourceActive targetActive sourceIndex
    (definition51MergeConfiguration
      (family.retained target targetActive).carrierBoundary.ambient.particleSet
      ((definition57ExactEquation510CarrierChart (d := d)
        (family.retained target targetActive).carrierBoundary).symm targetZ)
      0)

/-- Package the derived factor covariance as bounded carrier-exact factor
naturality. -/
def toFactorNaturality
    (natural : Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality family) :
    Definition510Equation529BoundedCarrierExactFactorNaturality
      family.factorFamily where
  indexEquiv := natural.indexEquiv
  factor_covariant source target relabeling sourceIndex targetZ :=
    natural.normalizedFactor_covariant source target relabeling sourceIndex
      targetZ

/-- The total finite `AL'(F)` multiplier is covariant under every supplied
bounded relabeling. -/
theorem multiplier_covariant
    (natural : Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality family)
    (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (targetZ : Boltzmann.Configuration d
      target.1.molecule.data.incidence.lineCount) :
    family.factorFamily.multiplier target targetZ =
      family.factorFamily.multiplier source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) :=
  natural.toFactorNaturality.multiplier_covariant source target relabeling
    targetZ

end Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality

end

end Boltzmann.HardSphere
