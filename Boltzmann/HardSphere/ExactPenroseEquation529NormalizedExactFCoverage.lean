module

public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedRetainedCommonDynamics

/-!
# Normalized exact-F coverage for the retained equation-(5.29) domain

This module records the strongest retained-domain coverage constructors that
are currently justified without assuming an inverse to the rooted Penrose
construction.

There are two complementary interfaces.  First, the maximal realizable domain
activates precisely the bounded molecules for which the existing retained
datum type is inhabited; its coverage theorem is an `iff`, so it does not hide
any existence claim.  Second, at fixed `N`, the intended exact-sector domain
activates precisely the regular exact-`F` representatives whose particle-line
number is literally `N`.  A pointwise datum supply for that predicate builds
the domain and gives normalized exact-`F` coverage definitionally.

The following mathematical inputs are deliberately *not* constructed here:

* a pointwise `Definition510Equation529BoundedRetainedAllowedPrimeDatum`,
  including its retained-boundary and factor-locality fields;
* a selection inverse showing that an arbitrary regular exact-`F` forest is
  in the range of the selection construction;
* a `Remark513NormalizedLabelSet` witness for an arbitrary exact-`F`
  representative (coverage consumes such a witness); and
* retained-domain naturality, including factorwise `AL'(F)` covariance.

The coherent-supply interface keeps all of those obligations visible.  It
also records common dynamics and ambient carrier-chart coherence for later
retained-multiplier installation.  Those two fields are not inputs to the
normalized equation-(5.15) proof, which is derived from the datum-backed
domain and its naturality rather than stored as an assumption.  The hypothesis
`2 ≤ Lambda` remains explicit throughout.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The maximal domain constructible from existing pointwise data -/

/-- The maximal retained domain available with no new mathematical input:
activate exactly those bounded molecules for which the existing retained
datum type is inhabited. -/
noncomputable def definition510Equation529MaximalRealizableRetainedDomain
    {d N ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth} :
    Definition510Equation529BoundedRetainedAllowedPrimeDomain
      d N ell Lambda Gamma two_le_Lambda epsilon tau where
  active M := Nonempty
    (Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
  activeDecidable := Classical.decPred _
  retained _M active := Classical.choice active

/-- Coverage by the maximal realizable domain is exactly pointwise
inhabitation of the already existing retained-datum type on every normalized
regular exact-`F` representative.  This theorem manufactures no datum. -/
theorem definition510Equation529MaximalRealizableRetainedDomain_covers_iff
    {d ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth} {s : ℕ} :
    Definition510Equation529RetainedDomainCoversNormalizedExactF
        (fun _N ↦
          definition510Equation529MaximalRealizableRetainedDomain
            (d := d) (ell := ell) (Lambda := Lambda) (Gamma := Gamma)
            (two_le_Lambda := two_le_Lambda) (epsilon := epsilon)
            (tau := tau)) s ↔
      ∀ (M : Definition57ExactF ⟨Lambda, Gamma⟩ ell s)
        (normalized : Remark513NormalizedLabelSet M.1),
        Nonempty
          (Definition510Equation529BoundedRetainedAllowedPrimeDatum
            d M.1.data.incidence.particleLineNumber ell Lambda Gamma
              two_le_Lambda epsilon tau
              (definition57NormalizedExactFToExactBoundedSector
                ⟨Lambda, Gamma⟩ s M normalized)) := by
  rfl

/-- The precise fixed-sector regular exact-`F` carrier.

The equality `|M|_p = N` rules out activating a molecule merely because its
labels happen to fit in a larger ambient cap.  This predicate does not assert
that the label order is canonical.  It does not store normalization as a
conjunct, but boundedness and the exact-sector equality imply the normalized
label-set law below. -/
def Definition510Equation529NormalizedRegularExactFAtSector
    (N ell s Lambda Gamma : ℕ)
    (M : Definition57BoundedOneLayerMolecule N ell) : Prop :=
  M.1.molecule.data.incidence.particleLineNumber = N ∧
    Definition57ExactIsFRepresentative
      ⟨Lambda, Gamma⟩ ell s M.1.molecule

/-- A bounded molecule with exactly `N` particle lines uses every label in
the one-based ambient interval `[N]`.  Thus exact-sector activity implies the
set normalization of Remark 5.13, without choosing a canonical label order. -/
theorem definition510Equation529NormalizedRegularExactFAtSector_normalized
    {N ell s Lambda Gamma : ℕ}
    {M : Definition57BoundedOneLayerMolecule N ell}
    (active : Definition510Equation529NormalizedRegularExactFAtSector
      N ell s Lambda Gamma M) :
    Remark513NormalizedLabelSet M.1.molecule := by
  unfold Definition510Equation529NormalizedRegularExactFAtSector at active
  unfold Remark513NormalizedLabelSet
  rw [active.1]
  apply Finset.eq_of_subset_of_card_le M.2
  rw [LineLabeling.card_labelSet, Nat.card_Icc, active.1]
  omega

/-- The exact missing pointwise input for constructing the retained active
domain on all regular exact-`F` representatives in their own sectors. -/
abbrev Definition510Equation529NormalizedExactFDatumSupply
    (d ell s Lambda Gamma : ℕ) (two_le_Lambda : 2 ≤ Lambda)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :=
  ∀ (N : ℕ) (M : Definition57BoundedOneLayerMolecule N ell),
    Definition510Equation529NormalizedRegularExactFAtSector
        N ell s Lambda Gamma M →
      Definition510Equation529BoundedRetainedAllowedPrimeDatum
        d N ell Lambda Gamma two_le_Lambda epsilon tau M

/-- Build the honest partial retained domain with active predicate exactly the
fixed-sector regular exact-`F` predicate. -/
noncomputable def definition510Equation529NormalizedExactFDomain
    {d ell s Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (supply : Definition510Equation529NormalizedExactFDatumSupply
      d ell s Lambda Gamma two_le_Lambda epsilon tau)
    (N : ℕ) :
    Definition510Equation529BoundedRetainedAllowedPrimeDomain
      d N ell Lambda Gamma two_le_Lambda epsilon tau where
  active := Definition510Equation529NormalizedRegularExactFAtSector
    N ell s Lambda Gamma
  activeDecidable := Classical.decPred _
  retained := supply N

/-- The preceding exact-sector domain covers every normalized regular
exact-`F` representative.  Normalization is used only to place the molecule
on the bounded carrier; the active proof itself is exactly `rfl` plus the
representative's stored regularity certificate. -/
theorem definition510Equation529NormalizedExactFDomain_covers
    {d ell s Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (supply : Definition510Equation529NormalizedExactFDatumSupply
      d ell s Lambda Gamma two_le_Lambda epsilon tau) :
    Definition510Equation529RetainedDomainCoversNormalizedExactF
      (fun N ↦ definition510Equation529NormalizedExactFDomain supply N) s := by
  intro M normalized
  exact ⟨rfl, M.2⟩

/-! ## Honest full wiring boundary -/

/-- All still-missing data for installing the precise exact-`F` domain into
the canonical sector construction.

The first field is the pointwise selection-inverse realization problem.  The
second is factorwise `AL'(F)` naturality.  The last two identify the
independently chosen retained dynamics and ambient chart with the canonical
outer choices for the separate common-dynamics and retained-multiplier APIs;
they are not used to derive coverage or normalized equation (5.15).  No
assembled equation-(5.15) statement is assumed. -/
structure Definition510Equation529NormalizedExactFCoherentSupply
    {d ell s Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (core : Definition510Equation529CanonicalBoundedExactSectorCore
      d ell epsilon tau Lambda Gamma) where
  datum : Definition510Equation529NormalizedExactFDatumSupply
    d ell s Lambda Gamma two_le_Lambda epsilon tau
  natural : (N : ℕ) →
    Definition510Equation529BoundedRetainedAllowedPrimeDomainNaturality
      (definition510Equation529NormalizedExactFDomain datum N)
  common : ∀ (N : ℕ)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active :
      (definition510Equation529NormalizedExactFDomain datum N).active M),
    Definition510Equation529ActiveRetainedCommonDynamics
      ((definition510Equation529NormalizedExactFDomain datum N).retained
        M active)
      (core.rule N) (core.truncated N) (core.associated N M)
  chart : ∀ (N : ℕ)
    (M : Definition57BoundedOneLayerMolecule N ell)
    (active :
      (definition510Equation529NormalizedExactFDomain datum N).active M),
    Definition510Equation529ActiveRetainedCarrierChartCoherence
      ((definition510Equation529NormalizedExactFDomain datum N).retained
        M active)
      (definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
        (core.globalDeletion N) M)

namespace Definition510Equation529NormalizedExactFCoherentSupply

variable {d ell s Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}
  {core : Definition510Equation529CanonicalBoundedExactSectorCore
    d ell epsilon tau Lambda Gamma}

/-- The coherent supply gives literal normalized exact-`F` coverage. -/
theorem covers
    (supply : Definition510Equation529NormalizedExactFCoherentSupply
      (s := s) (two_le_Lambda := two_le_Lambda) core) :
    Definition510Equation529RetainedDomainCoversNormalizedExactF
      (fun N ↦ definition510Equation529NormalizedExactFDomain
        supply.datum N) s :=
  definition510Equation529NormalizedExactFDomain_covers supply.datum

/-- Package the pointwise common-dynamics fields in the existing sectorwise
certificate. -/
theorem toCommonDynamics
    (supply : Definition510Equation529NormalizedExactFCoherentSupply
      (s := s) (two_le_Lambda := two_le_Lambda) core) :
    Definition510Equation529CanonicalBoundedRetainedCommonDynamics core
      (fun N ↦ definition510Equation529NormalizedExactFDomain
        supply.datum N) where
  active_coherence := supply.common

/-- Package the ambient-chart fields separately, as required by the current
retained multiplier theorem. -/
theorem toCarrierChartCoherence
    (supply : Definition510Equation529NormalizedExactFCoherentSupply
      (s := s) (two_le_Lambda := two_le_Lambda) core) :
    Definition510Equation529CanonicalBoundedRetainedCarrierChartCoherence core
      (fun N ↦ definition510Equation529NormalizedExactFDomain
        supply.datum N) where
  active_coherence := supply.chart

/-- Install the precise exact-`F` active domain into the canonical bounded
sector family.  Equation (5.15) remains a derived theorem of this output. -/
def toExactSectorFamily
    (supply : Definition510Equation529NormalizedExactFCoherentSupply
      (s := s) (two_le_Lambda := two_le_Lambda) core) :
    Definition510Equation529CanonicalBoundedExactSectorFamily
      d ell epsilon tau Lambda Gamma :=
  core.withRetainedAllowedPrime
    (fun N ↦ definition510Equation529NormalizedExactFDomain supply.datum N)
    supply.natural

/-- The coherent supply derives, rather than assumes, the normalized
equation-(5.15) covariance consumed by Proposition 5.12. -/
theorem normalizedPhysicalEquation515
    (supply : Definition510Equation529NormalizedExactFCoherentSupply
      (s := s) (two_le_Lambda := two_le_Lambda) core) :
    Definition57ExactFNormalizedPhysicalEquation515 ⟨Lambda, Gamma⟩ s
      (definition57NIndexedBoundedPenroseExactSectorExtension
        supply.toExactSectorFamily.penrose) :=
  core.withRetainedAllowedPrime_normalizedPhysicalEquation515
    (fun N ↦ definition510Equation529NormalizedExactFDomain supply.datum N)
    supply.natural ⟨Lambda, Gamma⟩ s

end Definition510Equation529NormalizedExactFCoherentSupply

end

end Boltzmann.HardSphere
