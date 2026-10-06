module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationAmbientTail
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointBirthChart
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPaperSum
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationPhysicalCover
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationQualification
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationSplice
public import Boltzmann.HardSphere.Section5ExceptionalTerminalClassPrefixFaithfulness
public import Boltzmann.HardSphere.Section5ExceptionalTerminalSourceRecovery
public import Boltzmann.HardSphere.Section5InitialGainSourceFaithfulness
public import Boltzmann.Molecule.Definition73Equation78PlusIntegral
public import Boltzmann.Molecule.Definition73IncidenceIsoEpsilonFactor
public import Boltzmann.Molecule.Definition73LiteralLabelFactorChoice
public import Boltzmann.Molecule.Definition73MoleculeIsoLiteralBottomWeight
public import Boltzmann.Molecule.InitialGainIsomorphismQuotient
public import Boltzmann.Molecule.InitialGainWeight
public import Boltzmann.Molecule.Section10.Proposition72AuxiliaryStructuralCaps
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Actual placement orbits and qualified whole-class PLUS readback

Use the line image of genuine rooted top automorphisms. Its free action
on physical root-fixed placements preserves the same actual source event
at each ambient initial point. The original sector mass, inverse factorial,
physical width and preceding correlation are unchanged.

Genuine whole gain isomorphisms recover the original top and source row.
The resulting finite source-fiber bound cancels the placement average,
reaching the qualified whole-class FULL PLUS sum with the strictly earlier
residual retained. No numerical integral rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Section6ActualTruncationPreviousCorrelationSource
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourcePaperSum
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section6ActualPositiveLayerTruncationPhysicalCover
open Section6ActualPositiveLayerTruncationAmbientTail
open Section6ActualPositiveLayerTruncationSplice (nextIndex)
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- `Perm` multiplication is function composition, so the genuine iso
witness for `first * second` is `secondIso.trans firstIso`. -/
def topLineAutomorphismGroup (M : LabeledMolecule) :
    Subgroup (Equiv.Perm M.data.incidence.Line) where
  carrier := {g | ∃ iso : LabeledMoleculeIso M M,
    iso.dataIso.incidenceIso.lineEquiv = g}
  one_mem' := ⟨LabeledMoleculeIso.refl M, rfl⟩
  mul_mem' {first second} firstMember secondMember := by
    obtain ⟨firstIso, firstRead⟩ := firstMember
    obtain ⟨secondIso, secondRead⟩ := secondMember
    refine ⟨secondIso.trans firstIso, ?_⟩
    rw [← firstRead, ← secondRead]
    rfl
  inv_mem' {g} member := by
    obtain ⟨iso, read⟩ := member
    refine ⟨iso.symm, ?_⟩
    rw [← read]
    rfl

private instance topLineAutomorphismGroup_finite (M : LabeledMolecule) :
    Finite (topLineAutomorphismGroup M) := inferInstance

private theorem topLineAutomorphismGroup_exists_iso (M : LabeledMolecule)
    (g : topLineAutomorphismGroup M) :
    ∃ iso : LabeledMoleculeIso M M, iso.dataIso.incidenceIso.lineEquiv = g.val :=
  g.property

private theorem topLineAutomorphismGroup_isRootLine_iff (M : LabeledMolecule)
    (g : topLineAutomorphismGroup M) (line : M.data.incidence.Line) :
    M.data.layers.IsRootLine (g.val line) ↔ M.data.layers.IsRootLine line := by
  obtain ⟨iso, read⟩ := topLineAutomorphismGroup_exists_iso M g
  rw [← read]
  exact iso.dataIso.isRootLine_iff line

private theorem topLineAutomorphismGroup_rootLabel (M : LabeledMolecule)
    (g : topLineAutomorphismGroup M) (line : M.data.incidence.Line)
    (root : M.data.layers.IsRootLine line) : M.labels (g.val line) = M.labels line := by
  obtain ⟨iso, read⟩ := topLineAutomorphismGroup_exists_iso M g
  rw [← read]
  exact iso.rootLabel_map line root

private theorem topLineAutomorphismGroup_root_fixed (M : LabeledMolecule)
    (g : topLineAutomorphismGroup M) (line : M.data.incidence.Line)
    (root : M.data.layers.IsRootLine line) : g.val line = line :=
  M.labels.injective (topLineAutomorphismGroup_rootLabel M g line root)

/-- A genuine left action: the placement is precomposed with the inverse
line permutation. Every original root is fixed, using its true label. -/
private def topPlacementAction (M : LabeledMolecule) (N : ℕ)
    (g : topLineAutomorphismGroup M) (p : RootFixedPlacement N M) :
    RootFixedPlacement N M :=
  ⟨g.val.symm.toEmbedding.trans p.1, by
    intro line root
    change (p.1 (g.val.symm line)).val + 1 = M.labels line
    have fixed := topLineAutomorphismGroup_root_fixed M (g⁻¹) line root
    change g.val.symm line = line at fixed
    rw [fixed]
    exact p.2 line root⟩

private instance topPlacementMulAction (M : LabeledMolecule) (N : ℕ) :
    MulAction (topLineAutomorphismGroup M) (RootFixedPlacement N M) where
  smul := topPlacementAction M N
  one_smul p := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro line
    rfl
  mul_smul first second p := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro line
    rfl

private theorem topPlacement_action_apply (M : LabeledMolecule) (N : ℕ)
    (g : topLineAutomorphismGroup M) (p : RootFixedPlacement N M)
    (line : M.data.incidence.Line) : (g • p).1 line = p.1 (g.val.symm line) := rfl

/-- The action is free because an actual placement is an embedding.
Kernel automorphisms of the other incidence carriers were already removed
by taking their line image, so no structural-faithfulness premise is needed. -/
private theorem topPlacement_action_free (M : LabeledMolecule) (N : ℕ)
    (p : RootFixedPlacement N M) (g : topLineAutomorphismGroup M) :
    g • p = p → g = 1 := by
  intro fixed
  apply Subtype.ext
  apply Equiv.ext
  intro line
  have same := congrArg (fun q : RootFixedPlacement N M => q.1 line) fixed
  rw [topPlacement_action_apply] at same
  have inverseFix : g.val.symm line = line := p.1.injective same
  change g.val line = line
  calc
    g.val line = g.val (g.val.symm line) := congrArg g.val inverseFix.symm
    _ = line := g.val.apply_symm_apply line


/-- SAME top, canonical physical labels and original strict clock domain.
This is the sector-cover placement event, before any ambient integration. -/
def topPlacementPhysicalEvent
    {d N ell : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (placement : RootFixedPlacement N M.molecule) : Set (Configuration d N) :=
  let labels := remark513CanonicalPhysicalNormalizedLineLabeling M s roots
  {initial | (fun internal => initial (placement.1 (labels.symm internal))) ∈
    definition73PhysicalLabeledReductionTimeSet M.molecule.data epsilon tau labels
      (definition73RealAssociatedTimeDomain M.molecule.data.layers tau)}

/-- A true top automorphism transports the placement by its INVERSE line
map, at the SAME ambient initial point. The source transport is proved by
the published complete physical reduction isomorphism, not postulated. -/
private theorem topPlacementPhysicalEvent_smul_mem
    {d N ell : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (g : topLineAutomorphismGroup M.molecule) (placement : RootFixedPlacement N M.molecule)
    (initial : Configuration d N)
    (member : initial ∈ topPlacementPhysicalEvent epsilon tau M s roots placement) :
    initial ∈ topPlacementPhysicalEvent epsilon tau M s roots (g • placement) := by
  obtain ⟨iso, lineMap⟩ := topLineAutomorphismGroup_exists_iso M.molecule g
  let labels := remark513CanonicalPhysicalNormalizedLineLabeling M s roots
  let particles : Equiv.Perm (Fin M.molecule.data.incidence.lineCount) :=
    labels.symm.trans (g.val.trans labels)
  let input : Configuration d M.molecule.data.incidence.lineCount :=
    fun internal => initial (placement.1 (labels.symm internal))
  have naming (line : M.molecule.data.incidence.Line) :
      labels (iso.dataIso.incidenceIso.lineEquiv line) = particles (labels line) := by
    rw [lineMap]
    simp only [particles, Equiv.trans_apply, Equiv.symm_apply_apply]
  change input ∈ definition73PhysicalLabeledReductionTimeSet M.molecule.data epsilon tau labels
    (definition73RealAssociatedTimeDomain M.molecule.data.layers tau) at member
  have moved := physicalLabeledReductionSource_iso iso.dataIso M.molecule.wellFormed tau
    labels labels particles naming input member
  have read : (fun internal => input (particles.symm internal)) =
      (fun internal => initial ((g • placement).1 (labels.symm internal))) := by
    funext internal
    rw [topPlacement_action_apply M.molecule N g placement]
    simp only [input, particles, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  rw [read] at moved
  exact moved

/-- The complete placement event is constant on the G_M orbit. Both
directions use an attained genuine automorphism; all input points, canonical
labels, atoms, original time domain and initial-link identities are kept. -/
private theorem topPlacementPhysicalEvent_smul_eq
    {d N ell : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (g : topLineAutomorphismGroup M.molecule) (placement : RootFixedPlacement N M.molecule) :
    topPlacementPhysicalEvent (d := d) epsilon tau M s roots (g • placement) =
      topPlacementPhysicalEvent epsilon tau M s roots placement := by
  ext initial
  constructor
  · intro member
    have restored := topPlacementPhysicalEvent_smul_mem epsilon tau M s roots g⁻¹
      (g • placement) initial member
    simpa only [inv_smul_smul] using restored
  · exact topPlacementPhysicalEvent_smul_mem epsilon tau M s roots g placement initial


abbrev topPlacementOrbit (N : ℕ) (M : LabeledMolecule) :=
  Quotient (MulAction.orbitRel (topLineAutomorphismGroup M) (RootFixedPlacement N M))

private theorem topPlacement_stabilizer_eq_bot (M : LabeledMolecule) (N : ℕ)
    (placement : RootFixedPlacement N M) :
    MulAction.stabilizer (topLineAutomorphismGroup M) placement = ⊥ := by
  apply Subgroup.ext
  intro g
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · exact topPlacement_action_free M N placement g
  · intro same
    subst g
    exact one_smul _ _

/-- Exact free placement cardinality; no quotient-size estimate is used. -/
private theorem topPlacement_card_eq_group_mul_orbits (M : LabeledMolecule) (N : ℕ) :
    Nat.card (RootFixedPlacement N M) =
      Nat.card (topLineAutomorphismGroup M) * Nat.card (topPlacementOrbit N M) := by
  let chart := MulAction.selfEquivOrbitsQuotientProd
    (G := topLineAutomorphismGroup M) (X := RootFixedPlacement N M)
    (topPlacement_stabilizer_eq_bot M N)
  calc
    _ = Nat.card (topPlacementOrbit N M × topLineAutomorphismGroup M) := Nat.card_congr chart
    _ = _ := by rw [Nat.card_prod, Nat.mul_comm]

private def topPlacementFiberOrbitEquiv (M : LabeledMolecule) (N : ℕ)
    (orbit : topPlacementOrbit N M) :
    {placement : RootFixedPlacement N M //
      Quotient.mk (MulAction.orbitRel (topLineAutomorphismGroup M)
        (RootFixedPlacement N M)) placement = orbit} ≃
      MulAction.orbit (topLineAutomorphismGroup M) (Quotient.out orbit) :=
  Equiv.subtypeEquivRight fun placement => by
    constructor
    · intro same
      exact Quotient.exact (same.trans (Quotient.out_eq orbit).symm)
    · intro member
      exact (Quotient.sound member).trans (Quotient.out_eq orbit)

private theorem topPlacement_fiber_card (M : LabeledMolecule) (N : ℕ)
    (orbit : topPlacementOrbit N M) :
    Nat.card {placement : RootFixedPlacement N M //
      Quotient.mk (MulAction.orbitRel (topLineAutomorphismGroup M)
        (RootFixedPlacement N M)) placement = orbit} =
      Nat.card (topLineAutomorphismGroup M) := by
  let chart := (topPlacementFiberOrbitEquiv M N orbit).trans
    ((MulAction.orbitEquivQuotientStabilizer (topLineAutomorphismGroup M)
      (Quotient.out orbit)).trans
      ((Subgroup.quotientEquivOfEq (topPlacement_stabilizer_eq_bot M N
        (Quotient.out orbit))).trans
        (QuotientGroup.quotientEquivSelf (topLineAutomorphismGroup M))))
  exact Nat.card_congr chart

/-- The invariant is a private algebra input, discharged by the physical
event covariance below in the only actual mass consumer. -/
private theorem topPlacement_tsum_eq_group_mul_orbits (M : LabeledMolecule) (N : ℕ)
    (weight : RootFixedPlacement N M → ℝ≥0∞)
    (covariant : ∀ (g : topLineAutomorphismGroup M) placement,
      weight (g • placement) = weight placement) :
    (∑' placement : RootFixedPlacement N M, weight placement) =
      (Nat.card (topLineAutomorphismGroup M) : ℝ≥0∞) *
        ∑' orbit : topPlacementOrbit N M, weight (Quotient.out orbit) := by
  let projection := Quotient.mk
    (MulAction.orbitRel (topLineAutomorphismGroup M) (RootFixedPlacement N M))
  let chart := Equiv.sigmaFiberEquiv projection
  have fiberRead (orbit : topPlacementOrbit N M) :
      (∑' placement : {placement : RootFixedPlacement N M // projection placement = orbit},
        weight placement.1) =
      (Nat.card (topLineAutomorphismGroup M) : ℝ≥0∞) * weight (Quotient.out orbit) := by
    letI := Fintype.ofFinite
      {placement : RootFixedPlacement N M // projection placement = orbit}
    have same (placement : {placement : RootFixedPlacement N M // projection placement = orbit}) :
        weight placement.1 = weight (Quotient.out orbit) := by
      have member : placement.1 ∈
          MulAction.orbit (topLineAutomorphismGroup M) (Quotient.out orbit) :=
        (topPlacementFiberOrbitEquiv M N orbit placement).2
      obtain ⟨g, moved⟩ := MulAction.mem_orbit_iff.mp member
      rw [← moved]
      exact covariant g (Quotient.out orbit)
    calc
      _ = ∑' _ : {placement : RootFixedPlacement N M // projection placement = orbit},
          weight (Quotient.out orbit) := tsum_congr same
      _ = (Nat.card {placement : RootFixedPlacement N M // projection placement = orbit} :
          ℝ≥0∞) * weight (Quotient.out orbit) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.card_eq_fintype_card]
      _ = _ := by rw [topPlacement_fiber_card M N orbit]
  calc
    _ = ∑' point : Σ orbit : topPlacementOrbit N M,
        {placement : RootFixedPlacement N M // projection placement = orbit},
        weight point.2.1 := (chart.tsum_eq weight).symm
    _ = ∑' orbit : topPlacementOrbit N M,
        ∑' placement : {placement : RootFixedPlacement N M // projection placement = orbit},
          weight placement.1 := ENNReal.tsum_sigma
            (fun (orbit : topPlacementOrbit N M)
              (placement : {placement : RootFixedPlacement N M // projection placement = orbit}) =>
              weight placement.1)
    _ = ∑' orbit : topPlacementOrbit N M,
        (Nat.card (topLineAutomorphismGroup M) : ℝ≥0∞) * weight (Quotient.out orbit) :=
      tsum_congr fiberRead
    _ = _ := ENNReal.tsum_mul_left

/-- The actual original prior-sector orbit mass is precisely the free
placement average. Event covariance is proved, not assumed; no L1, marginal
law, source matching, finite mass or numerical rate is a premise. -/
theorem actualPositiveLayer_topPlacementOrbit_mass_eq_average
    {d s N : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (i : PositiveCumulantLayerIndex parameters.L)
    (nextBound : i.1 + 1 ≤ parameters.L)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s) :
    let M := (Quotient.out fiber.1).1
    let roots := (Quotient.out fiber.1).2.2.2.2
    let mass (placement : RootFixedPlacement N M.molecule) :=
      ∫⁻ initial : Configuration d N in
        topPlacementPhysicalEvent parameters.epsilon parameters.tau M s roots placement,
        ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
          parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0 N initial|
    (∑' orbit : topPlacementOrbit N M.molecule, mass (Quotient.out orbit)) =
      (Nat.card (topLineAutomorphismGroup M.molecule) : ℝ≥0∞)⁻¹ *
        ∑' placement : RootFixedPlacement N M.molecule, mass placement := by
  dsimp only
  let M := (Quotient.out fiber.1).1
  let roots := (Quotient.out fiber.1).2.2.2.2
  let mass (placement : RootFixedPlacement N M.molecule) :=
    ∫⁻ initial : Configuration d N in
      topPlacementPhysicalEvent parameters.epsilon parameters.tau M s roots placement,
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
        parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0 N initial|
  have covariance (g : topLineAutomorphismGroup M.molecule) placement :
      mass (g • placement) = mass placement := by
    unfold mass
    rw [topPlacementPhysicalEvent_smul_eq]
  have grouped := topPlacement_tsum_eq_group_mul_orbits M.molecule N mass covariance
  have nonzero : (Nat.card (topLineAutomorphismGroup M.molecule) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := topLineAutomorphismGroup M.molecule)).ne'
  have finite : (Nat.card (topLineAutomorphismGroup M.molecule) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have cancel : (Nat.card (topLineAutomorphismGroup M.molecule) : ℝ≥0∞)⁻¹ *
      (Nat.card (topLineAutomorphismGroup M.molecule) : ℝ≥0∞) = 1 := by
    rw [mul_comm]
    exact ENNReal.mul_inv_cancel nonzero finite
  change (∑' orbit : topPlacementOrbit N M.molecule, mass (Quotient.out orbit)) =
    (Nat.card (topLineAutomorphismGroup M.molecule) : ℝ≥0∞)⁻¹ *
      ∑' placement : RootFixedPlacement N M.molecule, mass placement
  rw [grouped, ← mul_assoc, cancel, one_mul]


/-- The whole original ambient tail over placement orbits reads the SAME
preceding correlation with the exact inverse top-automorphism cardinality.
All factorials, epsilon factors, source clocks and original densities are
the ones in the proved placement-tail identity. -/
theorem positiveLayer_physicalSource_orbitSeries_eq_correlationMass
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s) :
    let M := (Quotient.out fiber.1).1
    let roots := (Quotient.out fiber.1).2.2.2.2
    let labels := remark513CanonicalPhysicalNormalizedLineLabeling M s roots
    let prior := actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 i.1 f0
    let event := definition73PhysicalLabeledReductionTimeSet (d := d) M.molecule.data
      parameters.epsilon parameters.tau labels
      (definition73RealAssociatedTimeDomain M.molecule.data.layers parameters.tau)
    (∑' n : ℕ, inverseFactorial n * ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      ∑' orbit : topPlacementOrbit (s + n) M.molecule,
        ∫⁻ initial : Configuration d (s + n) in
          topPlacementPhysicalEvent parameters.epsilon parameters.tau M s roots (Quotient.out orbit),
          ENNReal.ofReal |prior (s + n) initial|) =
      (Nat.card (topLineAutomorphismGroup M.molecule) : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (associatedIntegralEpsilonFactor d M.molecule.data parameters.epsilon) *
          ENNReal.ofReal (∫ current : Configuration d M.molecule.data.incidence.lineCount in event,
            |actualSignedCorrelation parameters.epsilon prior
              M.molecule.data.incidence.lineCount current|)) := by
  dsimp only
  let M := (Quotient.out fiber.1).1
  let roots := (Quotient.out fiber.1).2.2.2.2
  let inverseCard := (Nat.card (topLineAutomorphismGroup M.molecule) : ℝ≥0∞)⁻¹
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let prior := actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
    parameters.Gamma parameters.tau.1 i.1 f0
  let mass (n : ℕ) (placement : RootFixedPlacement (s + n) M.molecule) :=
    ∫⁻ initial : Configuration d (s + n) in
      topPlacementPhysicalEvent parameters.epsilon parameters.tau M s roots placement,
      ENNReal.ofReal |prior (s + n) initial|
  have average (n : ℕ) :
      (∑' orbit : topPlacementOrbit (s + n) M.molecule, mass n (Quotient.out orbit)) =
        inverseCard * ∑' placement : RootFixedPlacement (s + n) M.molecule, mass n placement :=
    actualPositiveLayer_topPlacementOrbit_mass_eq_average parameters hd f0 i nextBound fiber
  have ambient := positiveLayer_physicalSource_placementSeries_eq_correlationMass
    parameters hd two f0 finite i M roots
  dsimp only at ambient
  calc
    _ = ∑' n : ℕ, inverseCard * (inverseFactorial n * rootScale *
        ∑' placement : RootFixedPlacement (s + n) M.molecule, mass n placement) := by
      apply tsum_congr
      intro n
      change inverseFactorial n * rootScale *
        (∑' orbit : topPlacementOrbit (s + n) M.molecule, mass n (Quotient.out orbit)) = _
      rw [average n]
      ac_rfl
    _ = inverseCard * (∑' n : ℕ, inverseFactorial n * rootScale *
        ∑' placement : RootFixedPlacement (s + n) M.molecule, mass n placement) :=
      ENNReal.tsum_mul_left
    _ = _ := congrArg (fun value : ℝ≥0∞ => inverseCard * value) ambient

/-- The original next-layer bad event is covered directly by placement
orbits. The actual E realization and attained top provenance are supplied
on original volume; covariance moves each witness to its orbit reader at
the SAME ambient point. No cover or invariant-density law is an input. -/
theorem positiveLayer_badMass_le_orbitSum
    {d s n : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
    (rootBound : s ≤ parameters.Lambda (i.1 + 1)) (f0 : OneParticleProbabilityDensity d) :
    (∫⁻ initial : Configuration d (s + n) in
      section15PhysicalBadWordSource parameters.epsilon_positive
        (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1)) parameters.Gamma
        (parameters.tau.1 : ℝ),
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
        parameters.Gamma parameters.tau.1 i.1 f0 (s + n) initial|) ≤
      ∑' fiber : actualSourceTopClass d parameters.epsilon parameters.tau
          (parameters.fParameters (nextIndex i nextBound)) s,
        ∑' orbit : topPlacementOrbit (s + n) (Quotient.out fiber.1).1.molecule,
          ∫⁻ initial : Configuration d (s + n) in
            topPlacementPhysicalEvent parameters.epsilon parameters.tau
              (Quotient.out fiber.1).1 s (Quotient.out fiber.1).2.2.2.2 (Quotient.out orbit),
            ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
              parameters.Gamma parameters.tau.1 i.1 f0 (s + n) initial| := by
  let extended := alexanderExtendedInvariantRegularRealization (N := s + n)
    hd parameters.epsilon_positive
  let event (source : Σ fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s,
      topPlacementOrbit (s + n) (Quotient.out fiber.1).1.molecule) :
      Set (Configuration d (s + n)) :=
    topPlacementPhysicalEvent parameters.epsilon parameters.tau (Quotient.out source.1.1).1 s
      (Quotient.out source.1.1).2.2.2.2 (Quotient.out source.2)
  have cover : section15PhysicalBadWordSource parameters.epsilon_positive
      (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1)) parameters.Gamma
      (parameters.tau.1 : ℝ) ≤ᵐ[volume] ⋃ source, event source := by
    filter_upwards [ae_actualPositiveLayer_physicalBadSource_topClassCover hd parameters.epsilon_positive,
      measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null] with initial source outside
    intro bad
    let certificate : ExtendedDynamicsCertificate parameters.epsilon initial :=
      extended.certificate initial outside
    obtain ⟨_index, fiber, _iso, placement, member⟩ := source certificate parameters.tau.1
      (certificate.regularTrajectoryOn parameters.tau.1) parameters.tau le_rfl
      (parameters.fParameters (nextIndex i nextBound))
      (by change 1 ≤ i.1 + 1; omega)
      (by
        change 1 ≤ parameters.Lambda (i.1 + 1)
        exact (by omega : 1 ≤ 2).trans (two (i.1 + 1) (by omega) nextBound))
      parameters.Gamma_positive s rootBound (by change s ≤ s + n; omega) bad
    let orbit : topPlacementOrbit (s + n) (Quotient.out fiber.1).1.molecule :=
      Quotient.mk _ placement
    have related : Quotient.out orbit ∈ MulAction.orbit
        (topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule) placement :=
      Quotient.exact (Quotient.out_eq orbit)
    obtain ⟨g, moved⟩ := MulAction.mem_orbit_iff.mp related
    apply Set.mem_iUnion.mpr
    refine ⟨⟨fiber, orbit⟩, ?_⟩
    change initial ∈ topPlacementPhysicalEvent parameters.epsilon parameters.tau
      (Quotient.out fiber.1).1 s (Quotient.out fiber.1).2.2.2.2 (Quotient.out orbit)
    have movedMember := topPlacementPhysicalEvent_smul_mem (d := d) (N := s + n)
      parameters.epsilon parameters.tau (Quotient.out fiber.1).1 s
      (Quotient.out fiber.1).2.2.2.2 g placement initial member
    exact (congrArg (fun selected : RootFixedPlacement (s + n) (Quotient.out fiber.1).1.molecule =>
      initial ∈ topPlacementPhysicalEvent parameters.epsilon parameters.tau
        (Quotient.out fiber.1).1 s (Quotient.out fiber.1).2.2.2.2 selected) moved).mp movedMember
  calc
    _ ≤ ∫⁻ initial : Configuration d (s + n) in ⋃ source, event source,
        ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 i.1 f0 (s + n) initial| := lintegral_mono_set' cover
    _ ≤ ∑' source, ∫⁻ initial : Configuration d (s + n) in event source,
        ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 i.1 f0 (s + n) initial| := lintegral_iUnion_le _ _
    _ = _ := by
      simpa only [event] using (ENNReal.tsum_sigma
        (fun (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
            (parameters.fParameters (nextIndex i nextBound)) s)
          (orbit : topPlacementOrbit (s + n) (Quotient.out fiber.1).1.molecule) =>
          ∫⁻ initial : Configuration d (s + n) in
            topPlacementPhysicalEvent parameters.epsilon parameters.tau
              (Quotient.out fiber.1).1 s (Quotient.out fiber.1).2.2.2.2 (Quotient.out orbit),
            ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
              parameters.Gamma parameters.tau.1 i.1 f0 (s + n) initial|))


section NativeReadback
open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Section15StructuralEngine

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem classReadback_interface_owner
    (sequence : Section15StructuralSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (root : RootLine (sequence.pieces current).1.data.layers) :
    equation588PieceLineToCandidateRaw sequence current root.1 =
      equation588PieceLineToCandidateRaw sequence next
        (sequence.interfaceLineEquiv current next adjacent root).1 :=
  congrArg (equation588PushoutLineEquivIdentity sequence)
    (equation588PushoutLineMk_interface_eq sequence current next adjacent root)

private theorem classReadback_previous_iff_crossing
    (sequence : Section15StructuralSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : (sequence.pieces next).1.data.incidence.Line) :
    (sequence.pieces next).1.labels line ∈ sequence.roots (equation587PreviousRootIndex next) ↔
      (equation588CandidateLayerData sequence).LineCrossesAt
        (equation588PieceLineToCandidateRaw sequence next line) (Section15StructuralEngine.equation588CandidatePieceLayer current) := by
  have indices := equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent
  constructor
  · intro member
    have selected : line ∈ (sequence.pieces next).1.labels.linesLabeledBy
        (sequence.roots (equation587CurrentRootIndex current)) := by
      rw [indices]
      exact ((sequence.pieces next).1.labels.mem_linesLabeledBy _ _).mpr member
    let root := (sequence.interfaceLineEquiv current next adjacent).symm ⟨line, selected⟩
    have owner : equation588PieceLineToCandidateRaw sequence current root.1 =
        equation588PieceLineToCandidateRaw sequence next line := by
      rw [classReadback_interface_owner sequence current next adjacent root]
      exact congrArg (equation588PieceLineToCandidateRaw sequence next)
        (congrArg Subtype.val ((sequence.interfaceLineEquiv current next adjacent).apply_symm_apply
          ⟨line, selected⟩))
    rw [← owner]
    exact ((equation588CandidateLayerData sequence).mem_linesCrossingAt _ _).mp
      (equation588RootLineEquivCandidateLinesCrossingAt sequence current root).2
  · intro crossing
    obtain ⟨root, same⟩ := (equation588RootLineEquivCandidateLinesCrossingAt sequence current).surjective
      ⟨equation588PieceLineToCandidateRaw sequence next line,
        ((equation588CandidateLayerData sequence).mem_linesCrossingAt _ _).mpr crossing⟩
    have owner : equation588PieceLineToCandidateRaw sequence current root.1 =
        equation588PieceLineToCandidateRaw sequence next line := congrArg Subtype.val same
    have sameLine : (sequence.interfaceLineEquiv current next adjacent root).1 = line :=
      equation588PieceLineToCandidateRaw_injective sequence next
        ((classReadback_interface_owner sequence current next adjacent root).symm.trans owner)
    have member := ((sequence.pieces next).1.labels.mem_linesLabeledBy _ _).mp
      (sequence.interfaceLineEquiv current next adjacent root).2
    simpa only [sameLine, indices] using member

/-- The SAME genuine whole isomorphism produces complete native piece
maps, their owner/interface squares, every transported previous mark and
terminal root labels. Fullness is supplied by the actual append pieces.
No terminal FError qualification or preassigned cut/coherent map is used. -/
private theorem fullStructural_previousMarked_readback
    (source target : Section15StructuralSequence parameters ell H)
    (sourceFull : ∀ piece, (source.pieces piece).1.data.IsFull)
    (targetFull : ∀ piece, (target.pieces piece).1.data.IsFull)
    (globalIso : LabeledMoleculeIso source.terminalAnchoredCandidate target.terminalAnchoredCandidate) :
    ∃ pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
        MoleculeDataIso (source.pieces piece).1.data (target.pieces piece).1.data,
      (∀ piece line,
        equation588PieceLineToCandidateRaw target piece ((pieceIso piece).incidenceIso.lineEquiv line) =
          globalIso.dataIso.incidenceIso.lineEquiv (equation588PieceLineToCandidateRaw source piece line)) ∧
      (∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
          (root : RootLine (source.pieces current).1.data.layers),
        (pieceIso next).incidenceIso.lineEquiv ((source.interfaceLineEquiv current next adjacent root).1) =
          (target.interfaceLineEquiv current next adjacent ((pieceIso current).rootLineEquiv root)).1) ∧
      (∀ (current next : PositiveCumulantLayerIndex ell.1) (_adjacent : current.1 + 1 = next.1)
          (line : (source.pieces next).1.data.incidence.Line),
        (target.pieces next).1.labels ((pieceIso next).incidenceIso.lineEquiv line) ∈
            target.roots (equation587PreviousRootIndex next) ↔
          (source.pieces next).1.labels line ∈ source.roots (equation587PreviousRootIndex next)) ∧
      (∀ line : (source.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
        (source.pieces (equation587TerminalPositiveLayer ell)).1.data.layers.IsRootLine line →
        (target.pieces (equation587TerminalPositiveLayer ell)).1.labels
          ((pieceIso (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv line) =
            (source.pieces (equation587TerminalPositiveLayer ell)).1.labels line) := by
  choose sourceCut sourceLine _sourceLink using fun piece =>
    Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso source piece sourceFull
  choose targetCut targetLine _targetLink using fun piece =>
    Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso target piece targetFull
  let pieceIso := fun piece => ((sourceCut piece).symm.trans
    (MoleculeDataIso.Section5LayerCut.dataIso globalIso.dataIso
      (Section15StructuralEngine.equation588CandidatePieceLayer piece) (Section15StructuralEngine.equation588CandidatePieceLayer piece) rfl
      (equation588CandidateMoleculeData_wellFormed source) (equation588CandidateMoleculeData_wellFormed target))).trans
        (targetCut piece)
  have owners (piece : PositiveCumulantLayerIndex ell.1)
      (line : (source.pieces piece).1.data.incidence.Line) :
      equation588PieceLineToCandidateRaw target piece ((pieceIso piece).incidenceIso.lineEquiv line) =
        globalIso.dataIso.incidenceIso.lineEquiv (equation588PieceLineToCandidateRaw source piece line) := by
    let cutLine := (sourceCut piece).incidenceIso.lineEquiv.symm line
    let cutMap := MoleculeDataIso.Section5LayerCut.rawLineEquiv globalIso.dataIso
      (Section15StructuralEngine.equation588CandidatePieceLayer piece) (Section15StructuralEngine.equation588CandidatePieceLayer piece) rfl
      (equation588CandidateMoleculeData_wellFormed source) (equation588CandidateMoleculeData_wellFormed target)
    change equation588PieceLineToCandidateRaw target piece
      ((targetCut piece).incidenceIso.lineEquiv (cutMap cutLine)) = _
    rw [targetLine piece]
    have decoded := MoleculeDataIso.Section5LayerCut.rawLineEquiv_decode globalIso.dataIso
      (Section15StructuralEngine.equation588CandidatePieceLayer piece) (Section15StructuralEngine.equation588CandidatePieceLayer piece) rfl
      (equation588CandidateMoleculeData_wellFormed source) (equation588CandidateMoleculeData_wellFormed target) cutLine
    refine decoded.trans (congrArg globalIso.dataIso.incidenceIso.lineEquiv ?_)
    exact (sourceLine piece cutLine).symm.trans
      (congrArg (equation588PieceLineToCandidateRaw source piece)
        ((sourceCut piece).incidenceIso.lineEquiv.apply_symm_apply line))
  have interfaces (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (root : RootLine (source.pieces current).1.data.layers) :
      (pieceIso next).incidenceIso.lineEquiv ((source.interfaceLineEquiv current next adjacent root).1) =
        (target.interfaceLineEquiv current next adjacent ((pieceIso current).rootLineEquiv root)).1 := by
    apply equation588PieceLineToCandidateRaw_injective target next
    rw [owners next]
    rw [← classReadback_interface_owner source current next adjacent root]
    rw [← owners current]
    exact classReadback_interface_owner target current next adjacent ((pieceIso current).rootLineEquiv root)
  have marks (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (line : (source.pieces next).1.data.incidence.Line) :
      (target.pieces next).1.labels ((pieceIso next).incidenceIso.lineEquiv line) ∈
          target.roots (equation587PreviousRootIndex next) ↔
        (source.pieces next).1.labels line ∈ source.roots (equation587PreviousRootIndex next) := by
    rw [classReadback_previous_iff_crossing target current next adjacent, classReadback_previous_iff_crossing source current next adjacent]
    rw [owners next]
    exact MoleculeDataIso.Section5LayerCut.lineCrossesAt_iff globalIso.dataIso
      (Section15StructuralEngine.equation588CandidatePieceLayer current) (Section15StructuralEngine.equation588CandidatePieceLayer current) rfl
      (equation588PieceLineToCandidateRaw source next line)
  let top := equation587TerminalPositiveLayer ell
  have terminalRoots (line : (source.pieces top).1.data.incidence.Line)
      (root : (source.pieces top).1.data.layers.IsRootLine line) :
      (target.pieces top).1.labels ((pieceIso top).incidenceIso.lineEquiv line) =
        (source.pieces top).1.labels line := by
    have globalRoot : source.terminalAnchoredCandidate.data.layers.IsRootLine
        (equation588PieceLineToCandidateRaw source top line) :=
      ((equation588CandidateLayerData source).mem_rootLines _).mp
        (equation588TerminalRootLineEquivCandidateRootLines source ⟨line, root⟩).2
    have labels := globalIso.rootLabel_map (equation588PieceLineToCandidateRaw source top line) globalRoot
    rw [← owners top line] at labels
    exact (target.terminalAnchoredCandidate_label_terminal ((pieceIso top).incidenceIso.lineEquiv line)).symm.trans
      (labels.trans (source.terminalAnchoredCandidate_label_terminal line))
  exact ⟨pieceIso, owners, interfaces, marks, terminalRoots⟩
end NativeReadback


section ActualClass
open Classical Boltzmann.Molecule MoleculeData Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourcePaperSum Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5ExceptionalTerminalClassPrefixFaithfulness
open Section6ActualTruncationPreviousCorrelationSource
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationQualification
open Section6ActualPositiveLayerTruncationJointBirthChart
open Section6ActualPositiveLayerTruncationPhysicalCover

/-- Qualified full truncation representatives retain the actual gain set. -/
abbrev ActualPositiveTruncationWholeRepresentative
    (parameters : Definition320Parameters) (s : ℕ) :=
  {M : InitialGainMolecule // M.ExactIsFTruncationErrorRepresentative parameters ∧
    M.molecule.data.IsFull ∧ M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s}

/-- The quotient uses the existing complete gain-preserving relation. -/
abbrev ActualPositiveTruncationWholeClass (parameters : Definition320Parameters) (s : ℕ) :=
  Quotient (Setoid.comap
    (Subtype.val : ActualPositiveTruncationWholeRepresentative parameters s → InitialGainMolecule)
    initialGainMoleculeSetoid)

/-- Every literal retained subset and every original full lower choice. -/
abbrev ActualPositiveTruncationSource (parameters : Proposition325Parameters)
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
    (d s : ℕ) :=
  Σ fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s,
    Σ H : RetainedSets (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
      FullSource parameters i H.1

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}

/-- The published actual append; no piece, root index or lower choice changes. -/
private abbrev actualSequence (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :=
  actualJointBirthSequence nextBound M roots H source

private theorem actualSequence_allFull (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (topFull : M.molecule.data.IsFull)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    ∀ piece, ((actualSequence nextBound M roots H source).pieces piece).1.data.IsFull := by
  intro piece
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  change (appendPiece regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt piece).1.data.IsFull
  by_cases bounded : piece.1 ≤ i.1
  · rw [appendPiece_lower regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt piece bounded]
    exact source.2 (priorIndex nextBound piece bounded)
  · rw [appendPiece_terminal regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt piece bounded]
    change M.molecule.data.IsFull
    exact topFull

private theorem actualSequence_terminalPiece_eq (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    ((actualSequence nextBound M roots H source).pieces
      (equation587TerminalPositiveLayer (nextIndex i nextBound))).1 = actualJointBirthTop M roots := by
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  change (appendPiece regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt
    (equation587TerminalPositiveLayer (nextIndex i nextBound))).1 = _
  exact appendPiece_terminal regular nextBound (actualJointBirthTop M roots) M.isSingleLayerAt _
    (by change ¬ i.1 + 1 ≤ i.1; omega)

private theorem actualSequence_terminalPrevious_eq (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    (actualSequence nextBound M roots H source).roots
      (equation587PreviousRootIndex (equation587TerminalPositiveLayer (nextIndex i nextBound))) = H.1 := by
  let regular := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1
  let top := equation587TerminalPositiveLayer (nextIndex i nextBound)
  have previousValue : (equation587PreviousRootIndex top).1 = i.1 := by
    change i.1 + 1 - 1 = i.1
    omega
  have previousBound : (equation587PreviousRootIndex top).1 ≤ i.1 := previousValue.le
  change appendRoots regular nextBound (actualJointBirthTop M roots) (equation587PreviousRootIndex top) = _
  rw [appendRoots_lower regular nextBound (actualJointBirthTop M roots) _ previousBound]
  have sameIndex : (⟨(equation587PreviousRootIndex top).1,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, previousBound⟩⟩ : CumulantLayerIndex i.1) =
      equation587TerminalRootIndex i := Subtype.ext previousValue
  rw [sameIndex]
  exact regular.terminalRoot_eq

private theorem actualSequence_decorated_molecule (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    (actualPositiveLayerTruncationDecorated nextBound M roots H source).molecule =
      (actualSequence nextBound M roots H source).terminalAnchoredCandidate := by
  rfl

/-- Only literal equality transports the type of a real labeled isomorphism. -/
private def classReadback_castLabeledIso {first second first' second' : LabeledMolecule}
    (firstEq : first = first') (secondEq : second = second')
    (iso : LabeledMoleculeIso first second) : LabeledMoleculeIso first' second' := by
  cases firstEq
  cases secondEq
  exact iso

/-- A proved equality of the two terminal root carriers only aligns their
sequence indices before invoking the existing full native-cut reader. -/
private def classReadback_fullTerminalIso_of_rootEq
    {ell : PositiveCumulantLayerIndex parameters.L} {firstRoots secondRoots : Finset ℕ}
    (first : Section15StructuralSequence parameters ell firstRoots)
    (second : Section15StructuralSequence parameters ell secondRoots)
    (rootsEq : firstRoots = secondRoots)
    (firstFull : ∀ piece, (first.pieces piece).1.data.IsFull)
    (secondFull : ∀ piece, (second.pieces piece).1.data.IsFull)
    (wholeIso : LabeledMoleculeIso first.terminalAnchoredCandidate second.terminalAnchoredCandidate) :
    LabeledMoleculeIso (first.pieces (equation587TerminalPositiveLayer ell)).1
      (second.pieces (equation587TerminalPositiveLayer ell)).1 := by
  cases rootsEq
  exact full_terminalPiece_labeledIso first second firstFull secondFull wholeIso

/-- The actual source supplies every corrected FTrc/full/root qualification;
the representative is the original append with precisely its original gain. -/
def actualPositiveTruncationSourceRepresentative {d : ℕ}
    (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (source : ActualPositiveTruncationSource parameters i nextBound d s) :
    ActualPositiveTruncationWholeRepresentative (parameters.fParameters (nextIndex i nextBound)) s :=
  let M := (Quotient.out source.1.1).1
  let roots := (Quotient.out source.1.1).2.2.2.2
  let qualified := actualPositiveLayerTruncation_exactRepresentative nextBound two M roots
    (Quotient.out source.1.1).2.1 (Quotient.out source.1.1).2.2.2.1 source.2.1 source.2.2
  ⟨actualPositiveLayerTruncationDecorated nextBound M roots source.2.1 source.2.2,
    qualified.1, qualified.2.2.1, qualified.2.1⟩

/-- The SAME qualified gain-preserving whole class attained by the source. -/
def actualPositiveTruncationSourceToWholeClass {d : ℕ}
    (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (source : ActualPositiveTruncationSource parameters i nextBound d s) :
    ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s :=
  Quotient.mk _ (actualPositiveTruncationSourceRepresentative nextBound two source)

/-- The complete native top cut of a whole decorated isomorphism determines
the original TOP class. Nonroot labels, retained sets and lower choices are
not asserted equal: their remaining finite action is handled separately. -/
theorem actualPositiveTruncationSource_topClass_eq_of_wholeIso {d : ℕ}
    (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (first second : ActualPositiveTruncationSource parameters i nextBound d s)
    (wholeIso : InitialGainMoleculeIso
      (actualPositiveTruncationSourceRepresentative nextBound two first).1
      (actualPositiveTruncationSourceRepresentative nextBound two second).1) :
    first.1 = second.1 := by
  let firstM := (Quotient.out first.1.1).1
  let secondM := (Quotient.out second.1.1).1
  let firstRoots := (Quotient.out first.1.1).2.2.2.2
  let secondRoots := (Quotient.out second.1.1).2.2.2.2
  let firstS := actualSequence nextBound firstM firstRoots first.2.1 first.2.2
  let secondS := actualSequence nextBound secondM secondRoots second.2.1 second.2.2
  have globalIso := wholeIso.moleculeIso
  change LabeledMoleculeIso
    (actualPositiveLayerTruncationDecorated nextBound firstM firstRoots first.2.1 first.2.2).molecule
    (actualPositiveLayerTruncationDecorated nextBound secondM secondRoots second.2.1 second.2.2).molecule
    at globalIso
  rw [actualSequence_decorated_molecule, actualSequence_decorated_molecule] at globalIso
  have rootCarriersEq : (actualJointBirthTop firstM firstRoots).labels.rootLabelSet
      (actualJointBirthTop firstM firstRoots).data.layers =
      (actualJointBirthTop secondM secondRoots).labels.rootLabelSet
        (actualJointBirthTop secondM secondRoots).data.layers :=
    (remark513CanonicalOneLayerRootLabelSet firstM s firstRoots).trans
      (remark513CanonicalOneLayerRootLabelSet secondM s secondRoots).symm
  let terminalIso := classReadback_fullTerminalIso_of_rootEq firstS secondS rootCarriersEq
    (actualSequence_allFull nextBound firstM firstRoots (Quotient.out first.1.1).2.1 first.2.1 first.2.2)
    (actualSequence_allFull nextBound secondM secondRoots (Quotient.out second.1.1).2.1 second.2.1 second.2.2)
    globalIso
  let normalizedIso := classReadback_castLabeledIso
    (actualSequence_terminalPiece_eq nextBound firstM firstRoots first.2.1 first.2.2)
    (actualSequence_terminalPiece_eq nextBound secondM secondRoots second.2.1 second.2.2)
    terminalIso
  let firstNormalizer := remark513NormalizedRepresentativeIso firstM.molecule s firstRoots
  let secondNormalizer := remark513NormalizedRepresentativeIso secondM.molecule s secondRoots
  let originalIso : LabeledMoleculeIso firstM.molecule secondM.molecule :=
    (firstNormalizer.trans normalizedIso).trans secondNormalizer.symm
  apply Subtype.ext
  calc
    first.1.1 = Quotient.mk _ (Quotient.out first.1.1) := (Quotient.out_eq first.1.1).symm
    _ = Quotient.mk _ (Quotient.out second.1.1) := Quotient.sound ⟨originalIso⟩
    _ = second.1.1 := Quotient.out_eq second.1.1
end ActualClass


section ActualFiberIdentity
open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainRecursiveSource Section5InitialGainSourceFaithfulness
open Section5InitialGainFullSourcePaperSum
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationQualification
open Section6ActualPositiveLayerTruncationJointBirthChart

private def wholeFiber_equalPieceIso {first second : LabeledMolecule} (same : first = second) :
    MoleculeDataIso first.data second.data := by
  subst second
  exact MoleculeDataIso.refl first.data

private theorem wholeFiber_equalPieceIso_labels {first second : LabeledMolecule}
    (same : first = second) (line : first.data.incidence.Line) :
    second.labels ((wholeFiber_equalPieceIso same).incidenceIso.lineEquiv line) = first.labels line := by
  subst second
  rfl

private theorem wholeFiber_gain_support_transport {first second : LabeledMolecule}
    {firstGain : InitialGainSet first.data} {secondGain : InitialGainSet second.data}
    (pieceEq : first = second) (gainEq : HEq firstGain secondGain) :
    firstGain.supportLabelSet first = secondGain.supportLabelSet second := by
  cases pieceEq
  cases eq_of_heq gainEq
  rfl

private def wholeFiber_firstEmbedding {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {K : Finset ℕ}
    (S : Section15StructuralSequence parameters ell K) :
    (S.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.BottomEnd ↪
      S.terminalAnchoredCandidate.data.incidence.BottomEnd :=
  ⟨equation588FirstPieceBottomEndToCandidateRaw S,
    equation588FirstPieceBottomEndToCandidateRaw_injective⟩

variable {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
  {s : ℕ} (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)

private abbrev wholeFiber_prior {H : Finset ℕ}
    (source : FullSource parameters i H) :=
  sequence (ell := i) (normalizedSections parameters) source.1

private def wholeFiber_lowerReader (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) (piece : PositiveCumulantLayerIndex i.1) :
    MoleculeDataIso ((wholeFiber_prior source).pieces piece).1.data
      ((actualSequence nextBound M roots H source).pieces
        (actualJointBirthLowerPieceIndex nextBound piece)).1.data :=
  wholeFiber_equalPieceIso (actualJointBirthLowerPiece_eq nextBound M roots H source piece).symm

private theorem wholeFiber_lowerReader_labels (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) (piece : PositiveCumulantLayerIndex i.1)
    (line : ((wholeFiber_prior source).pieces piece).1.data.incidence.Line) :
    ((actualSequence nextBound M roots H source).pieces
      (actualJointBirthLowerPieceIndex nextBound piece)).1.labels
        ((wholeFiber_lowerReader nextBound M roots H source piece).incidenceIso.lineEquiv line) =
      ((wholeFiber_prior source).pieces piece).1.labels line :=
  wholeFiber_equalPieceIso_labels _ line

private theorem wholeFiber_lowerReader_interface (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1)
    (current next : PositiveCumulantLayerIndex i.1) (adjacent : current.1 + 1 = next.1)
    (root : RootLine ((wholeFiber_prior source).pieces current).1.data.layers) :
    (wholeFiber_lowerReader nextBound M roots H source next).incidenceIso.lineEquiv
      (((wholeFiber_prior source).interfaceLineEquiv current next adjacent root).1) =
    ((actualSequence nextBound M roots H source).interfaceLineEquiv
      (actualJointBirthLowerPieceIndex nextBound current) (actualJointBirthLowerPieceIndex nextBound next)
      adjacent ((wholeFiber_lowerReader nextBound M roots H source current).rootLineEquiv root)).1 := by
  apply ((actualSequence nextBound M roots H source).pieces
    (actualJointBirthLowerPieceIndex nextBound next)).1.labels.injective
  rw [wholeFiber_lowerReader_labels, Equation587ExactRegularRepresentativeSequence.interfaceLineEquiv_label,
    Section15StructuralSequence.interfaceLineEquiv_label]
  exact (wholeFiber_lowerReader_labels nextBound M roots H source current root.1).symm

private theorem wholeFiber_first_support (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :
    (actualPositiveLayerTruncationFirstGain nextBound M roots H source).supportLabelSet
      ((actualSequence nextBound M roots H source).pieces
        (equation588FirstPositiveLayer (nextIndex i nextBound))).1 =
      (wholeFiber_prior source).roots (equation588ZeroRootIndex i) := by
  have pieceEq : ((actualSequence nextBound M roots H source).pieces
      (equation588FirstPositiveLayer (nextIndex i nextBound))).1 =
      ((wholeFiber_prior source).pieces (equation588FirstPositiveLayer i)).1 :=
    actualJointBirthLowerPiece_eq nextBound M roots H source (equation588FirstPositiveLayer i)
  have gainEq : HEq (actualPositiveLayerTruncationFirstGain nextBound M roots H source)
      (initialGain (normalizedSections parameters) source.1) := by
    dsimp only [actualPositiveLayerTruncationFirstGain]
    exact cast_heq _ _
  exact (wholeFiber_gain_support_transport pieceEq gainEq).trans
    (initialGain_support_labels (normalizedSections parameters) source.1)

section SamePrevious
variable (H : RetainedSets M.molecule.data.incidence.lineCount)
  (first second : FullSource parameters i H.1)

private abbrev wholeFiber_source := actualSequence nextBound M roots H first
private abbrev wholeFiber_target := actualSequence nextBound M roots H second

variable (pieceIso : ∀ piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1,
    MoleculeDataIso ((wholeFiber_source nextBound M roots H first).pieces piece).1.data
      ((wholeFiber_target nextBound M roots H second).pieces piece).1.data)
  (interfaces : ∀ (current next : PositiveCumulantLayerIndex (nextIndex i nextBound).1)
      (adjacent : current.1 + 1 = next.1)
      (root : RootLine ((wholeFiber_source nextBound M roots H first).pieces current).1.data.layers),
    (pieceIso next).incidenceIso.lineEquiv
      (((wholeFiber_source nextBound M roots H first).interfaceLineEquiv current next adjacent root).1) =
    ((wholeFiber_target nextBound M roots H second).interfaceLineEquiv current next adjacent
      ((pieceIso current).rootLineEquiv root)).1)
  (terminalLabels : ∀ line : ((wholeFiber_source nextBound M roots H first).pieces
      (equation587TerminalPositiveLayer (nextIndex i nextBound))).1.data.incidence.Line,
    ((wholeFiber_target nextBound M roots H second).pieces
      (equation587TerminalPositiveLayer (nextIndex i nextBound))).1.labels
        ((pieceIso (equation587TerminalPositiveLayer (nextIndex i nextBound))).incidenceIso.lineEquiv line) =
      ((wholeFiber_source nextBound M roots H first).pieces
        (equation587TerminalPositiveLayer (nextIndex i nextBound))).1.labels line)

include interfaces terminalLabels in
private theorem wholeFiber_prefix_coherent :
    ∃ _ : Section5Equation588.CoherentIso (wholeFiber_prior first) (wholeFiber_prior second),
      ∀ (piece : PositiveCumulantLayerIndex i.1)
        (line : ((wholeFiber_source nextBound M roots H first).pieces
          (actualJointBirthLowerPieceIndex nextBound piece)).1.data.incidence.Line),
        ((wholeFiber_target nextBound M roots H second).pieces
          (actualJointBirthLowerPieceIndex nextBound piece)).1.labels
            ((pieceIso (actualJointBirthLowerPieceIndex nextBound piece)).incidenceIso.lineEquiv line) =
        ((wholeFiber_source nextBound M roots H first).pieces
          (actualJointBirthLowerPieceIndex nextBound piece)).1.labels line := by
  let sourceRead := wholeFiber_lowerReader nextBound M roots H first
  let targetRead := wholeFiber_lowerReader nextBound M roots H second
  let prefixIso := fun piece => (sourceRead piece).trans
    ((pieceIso (actualJointBirthLowerPieceIndex nextBound piece)).trans (targetRead piece).symm)
  have cancellation (piece : PositiveCumulantLayerIndex i.1)
      (line : ((wholeFiber_prior first).pieces piece).1.data.incidence.Line) :
      (targetRead piece).incidenceIso.lineEquiv ((prefixIso piece).incidenceIso.lineEquiv line) =
        (pieceIso (actualJointBirthLowerPieceIndex nextBound piece)).incidenceIso.lineEquiv
          ((sourceRead piece).incidenceIso.lineEquiv line) :=
    (targetRead piece).incidenceIso.lineEquiv.apply_symm_apply _
  have cancellationRoot (piece : PositiveCumulantLayerIndex i.1)
      (root : RootLine ((wholeFiber_prior first).pieces piece).1.data.layers) :
      (targetRead piece).rootLineEquiv ((prefixIso piece).rootLineEquiv root) =
        (pieceIso (actualJointBirthLowerPieceIndex nextBound piece)).rootLineEquiv
          ((sourceRead piece).rootLineEquiv root) := Subtype.ext (cancellation piece root.1)
  have compatible : Boltzmann.HardSphere.Equation588PiecewiseInterfaceCompatible
      (wholeFiber_prior first) (wholeFiber_prior second) prefixIso := by
    intro current next adjacent root
    apply (targetRead next).incidenceIso.lineEquiv.injective
    rw [cancellation next, wholeFiber_lowerReader_interface, interfaces,
      wholeFiber_lowerReader_interface, cancellationRoot]
  have terminalRootLabel (line : ((wholeFiber_prior first).pieces
      (equation587TerminalPositiveLayer i)).1.data.incidence.Line)
      (root : ((wholeFiber_prior first).pieces
        (equation587TerminalPositiveLayer i)).1.data.layers.IsRootLine line) :
      ((wholeFiber_prior second).pieces (equation587TerminalPositiveLayer i)).1.labels
        ((prefixIso (equation587TerminalPositiveLayer i)).incidenceIso.lineEquiv line) =
      ((wholeFiber_prior first).pieces (equation587TerminalPositiveLayer i)).1.labels line := by
    let current := actualJointBirthLowerPieceIndex nextBound (equation587TerminalPositiveLayer i)
    let top := equation587TerminalPositiveLayer (nextIndex i nextBound)
    have adjacent : current.1 + 1 = top.1 := rfl
    let sourceRoot := (sourceRead (equation587TerminalPositiveLayer i)).rootLineEquiv ⟨line, root⟩
    have square := congrArg ((wholeFiber_target nextBound M roots H second).pieces top).1.labels
      (interfaces current top adjacent sourceRoot)
    rw [Section15StructuralSequence.interfaceLineEquiv_label] at square
    have label := square.symm.trans ((terminalLabels
      ((wholeFiber_source nextBound M roots H first).interfaceLineEquiv current top adjacent sourceRoot).1).trans
        ((wholeFiber_source nextBound M roots H first).interfaceLineEquiv_label current top adjacent sourceRoot))
    change ((wholeFiber_target nextBound M roots H second).pieces current).1.labels
        ((pieceIso current).incidenceIso.lineEquiv
          ((sourceRead (equation587TerminalPositiveLayer i)).incidenceIso.lineEquiv line)) =
      ((wholeFiber_source nextBound M roots H first).pieces current).1.labels
        ((sourceRead (equation587TerminalPositiveLayer i)).incidenceIso.lineEquiv line) at label
    rw [← cancellation (equation587TerminalPositiveLayer i) line] at label
    rw [wholeFiber_lowerReader_labels, wholeFiber_lowerReader_labels] at label
    exact label
  let coherent : Section5Equation588.CoherentIso (wholeFiber_prior first) (wholeFiber_prior second) :=
    ⟨prefixIso, compatible, terminalRootLabel⟩
  refine ⟨coherent, ?_⟩
  intro piece line
  obtain ⟨old, rfl⟩ := (sourceRead piece).incidenceIso.lineEquiv.surjective line
  rw [← cancellation piece old, wholeFiber_lowerReader_labels, wholeFiber_lowerReader_labels]
  exact coherent_piece_labels (ell := i) (H := H.1)
    (normalizedSections parameters) first.1 second.1 coherent piece old

variable (globalIso : InitialGainMoleculeIso
    (actualPositiveLayerTruncationDecorated nextBound M roots H first)
    (actualPositiveLayerTruncationDecorated nextBound M roots H second))
  (owners : ∀ piece line,
    equation588PieceLineToCandidateRaw (wholeFiber_target nextBound M roots H second) piece
        ((pieceIso piece).incidenceIso.lineEquiv line) =
      globalIso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (equation588PieceLineToCandidateRaw (wholeFiber_source nextBound M roots H first) piece line))

include owners in
private theorem wholeFiber_first_end_owner
    (edge : ((wholeFiber_source nextBound M roots H first).pieces
      (equation588FirstPositiveLayer (nextIndex i nextBound))).1.data.incidence.BottomEnd) :
    wholeFiber_firstEmbedding (wholeFiber_target nextBound M roots H second)
        ((pieceIso (equation588FirstPositiveLayer (nextIndex i nextBound))).incidenceIso.bottomEndEquiv edge) =
      globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv
        (wholeFiber_firstEmbedding (wholeFiber_source nextBound M roots H first) edge) := by
  let piece := equation588FirstPositiveLayer (nextIndex i nextBound)
  apply (wholeFiber_target nextBound M roots H second).terminalAnchoredCandidate.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
  change (wholeFiber_target nextBound M roots H second).terminalAnchoredCandidate.data.incidence.lineOfEdge
      (wholeFiber_firstEmbedding (wholeFiber_target nextBound M roots H second)
        ((pieceIso piece).incidenceIso.bottomEndEquiv edge)).1 =
    (wholeFiber_target nextBound M roots H second).terminalAnchoredCandidate.data.incidence.lineOfEdge
      (globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv
        (wholeFiber_firstEmbedding (wholeFiber_source nextBound M roots H first) edge)).1
  have localMap := (pieceIso piece).incidenceIso.lineOfEdge_map edge.1
  have globalMap := globalIso.moleculeIso.dataIso.incidenceIso.lineOfEdge_map
    (wholeFiber_firstEmbedding (wholeFiber_source nextBound M roots H first) edge).1
  exact (equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge (wholeFiber_target nextBound M roots H second)
      ((pieceIso piece).incidenceIso.bottomEndEquiv edge)).trans
    ((congrArg (equation588PieceLineToCandidateRaw (wholeFiber_target nextBound M roots H second) piece)
      localMap).trans ((owners piece _).trans
      ((congrArg globalIso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge
          (wholeFiber_source nextBound M roots H first) edge)).symm.trans globalMap.symm)))

include globalIso owners in
private theorem wholeFiber_first_gain_map :
    (actualPositiveLayerTruncationFirstGain nextBound M roots H first).ends.map
        (pieceIso (equation588FirstPositiveLayer (nextIndex i nextBound))).incidenceIso.bottomEndEquiv.toEmbedding =
      (actualPositiveLayerTruncationFirstGain nextBound M roots H second).ends := by
  apply Finset.map_injective (wholeFiber_firstEmbedding (wholeFiber_target nextBound M roots H second))
  have commuting : ((actualPositiveLayerTruncationFirstGain nextBound M roots H first).ends.map
        (pieceIso (equation588FirstPositiveLayer (nextIndex i nextBound))).incidenceIso.bottomEndEquiv.toEmbedding).map
        (wholeFiber_firstEmbedding (wholeFiber_target nextBound M roots H second)) =
      ((actualPositiveLayerTruncationFirstGain nextBound M roots H first).ends.map
        (wholeFiber_firstEmbedding (wholeFiber_source nextBound M roots H first))).map
        globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv.toEmbedding :=
    Finset.map_comm (fun edge =>
      wholeFiber_first_end_owner nextBound M roots H first second pieceIso globalIso owners edge)
  exact commuting.trans globalIso.gain_map

include interfaces terminalLabels globalIso owners in
private theorem wholeFiber_sameH_source_eq_of_recovered : first = second := by
  obtain ⟨coherent, labels⟩ := wholeFiber_prefix_coherent
    nextBound M roots H first second pieceIso interfaces terminalLabels
  let piece := equation588FirstPositiveLayer (nextIndex i nextBound)
  have gains := wholeFiber_first_gain_map nextBound M roots H first second pieceIso globalIso owners
  have gainLabels : (actualPositiveLayerTruncationFirstGain nextBound M roots H first).labelSet
      ((wholeFiber_source nextBound M roots H first).pieces piece).1 =
    (actualPositiveLayerTruncationFirstGain nextBound M roots H second).labelSet
      ((wholeFiber_target nextBound M roots H second).pieces piece).1 := by
    unfold InitialGainSet.labelSet
    rw [← gains, Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro edge _
    simp only [Function.comp_apply, Equiv.toEmbedding_apply, RawIncidenceIso.coe_bottomEndEquiv,
      RawIncidenceIso.lineOfEdge_map]
    exact (labels (equation588FirstPositiveLayer i) _).symm
  have pieces : ((wholeFiber_source nextBound M roots H first).pieces piece).1 =
      ((wholeFiber_target nextBound M roots H second).pieces piece).1 :=
    (actualJointBirthLowerPiece_eq nextBound M roots H first (equation588FirstPositiveLayer i)).trans
      ((coherent_piece_eq (ell := i) (H := H.1) (normalizedSections parameters) first.1 second.1 coherent
        (equation588FirstPositiveLayer i)).trans
        (actualJointBirthLowerPiece_eq nextBound M roots H second (equation588FirstPositiveLayer i)).symm)
  have initialRoots : (wholeFiber_prior first).roots (equation588ZeroRootIndex i) =
      (wholeFiber_prior second).roots (equation588ZeroRootIndex i) := by
    rw [← wholeFiber_first_support nextBound M roots H first,
      ← wholeFiber_first_support nextBound M roots H second]
    exact congrArg₂ (fun (left right : Finset ℕ) => left ∪ right)
      (congrArg initialLinkLabelSet pieces) gainLabels
  exact Subtype.ext (sourceChoice_eq_of_coherent_and_initialRoots (ell := i) (H := H.1)
    (normalizedSections parameters) first.1 second.1 coherent initialRoots)

end SamePrevious

/-- The native terminal embedding of the SAME original top carrier.
It uses only the actual terminal piece equality, never a selected cut map. -/
private def wholeFiber_terminalEmbedding
    (H : RetainedSets M.molecule.data.incidence.lineCount) (source : FullSource parameters i H.1) :
    (actualJointBirthTop M roots).data.incidence.Line ↪
      (actualPositiveLayerTruncationDecorated nextBound M roots H source).molecule.data.incidence.Line :=
  (wholeFiber_equalPieceIso (actualSequence_terminalPiece_eq nextBound M roots H source).symm).incidenceIso.lineEquiv.toEmbedding.trans
      ⟨equation588PieceLineToCandidateRaw (actualSequence nextBound M roots H source)
        (equation587TerminalPositiveLayer (nextIndex i nextBound)),
        equation588PieceLineToCandidateRaw_injective _ _⟩

/-- A same-top whole decorated isomorphism whose native terminal owners
are identical determines the entire actual row. The identity is a LOCAL
fiber condition; no cut-choice functoriality or final rate premise is used. -/
private theorem wholeFiber_rows_eq_of_terminalOwner_identity
    (topFull : M.molecule.data.IsFull)
    (first second : Σ H : RetainedSets M.molecule.data.incidence.lineCount, FullSource parameters i H.1)
    (globalIso : InitialGainMoleculeIso
      (actualPositiveLayerTruncationDecorated nextBound M roots first.1 first.2)
      (actualPositiveLayerTruncationDecorated nextBound M roots second.1 second.2))
    (topOwnerIdentity : ∀ line : (actualJointBirthTop M roots).data.incidence.Line,
      globalIso.moleculeIso.dataIso.incidenceIso.lineEquiv
          (wholeFiber_terminalEmbedding nextBound M roots first.1 first.2 line) =
        wholeFiber_terminalEmbedding nextBound M roots second.1 second.2 line) : first = second := by
  rcases first with ⟨Hfirst, first⟩
  rcases second with ⟨Hsecond, second⟩
  let S := actualSequence nextBound M roots Hfirst first
  let T := actualSequence nextBound M roots Hsecond second
  let top := equation587TerminalPositiveLayer (nextIndex i nextBound)
  let prior := actualJointBirthLowerPieceIndex nextBound (equation587TerminalPositiveLayer i)
  let sourceRead := wholeFiber_equalPieceIso (actualSequence_terminalPiece_eq nextBound M roots Hfirst first).symm
  let targetRead := wholeFiber_equalPieceIso (actualSequence_terminalPiece_eq nextBound M roots Hsecond second).symm
  obtain ⟨pieceIso, owners, interfaces, marks, _terminalRootLabels⟩ :=
    fullStructural_previousMarked_readback S T
      (actualSequence_allFull nextBound M roots topFull Hfirst first)
      (actualSequence_allFull nextBound M roots topFull Hsecond second) globalIso.moleculeIso
  have terminalMap (line : (actualJointBirthTop M roots).data.incidence.Line) :
      (pieceIso top).incidenceIso.lineEquiv (sourceRead.incidenceIso.lineEquiv line) =
        targetRead.incidenceIso.lineEquiv line := by
    apply equation588PieceLineToCandidateRaw_injective T top
    exact (owners top (sourceRead.incidenceIso.lineEquiv line)).trans (topOwnerIdentity line)
  have sourceLabels (line : (actualJointBirthTop M roots).data.incidence.Line) :
      (S.pieces top).1.labels (sourceRead.incidenceIso.lineEquiv line) =
        (actualJointBirthTop M roots).labels line := wholeFiber_equalPieceIso_labels _ line
  have targetLabels (line : (actualJointBirthTop M roots).data.incidence.Line) :
      (T.pieces top).1.labels (targetRead.incidenceIso.lineEquiv line) =
        (actualJointBirthTop M roots).labels line := wholeFiber_equalPieceIso_labels _ line
  have terminalLabels (line : (S.pieces top).1.data.incidence.Line) :
      (T.pieces top).1.labels ((pieceIso top).incidenceIso.lineEquiv line) =
        (S.pieces top).1.labels line := by
    obtain ⟨old, rfl⟩ := sourceRead.incidenceIso.lineEquiv.surjective line
    rw [terminalMap old, targetLabels, sourceLabels]
  have markEqual (line : (actualJointBirthTop M roots).data.incidence.Line) :
      (actualJointBirthTop M roots).labels line ∈ Hsecond.1 ↔
        (actualJointBirthTop M roots).labels line ∈ Hfirst.1 := by
    have read := marks prior top (show prior.1 + 1 = top.1 from rfl)
      (sourceRead.incidenceIso.lineEquiv line)
    rw [terminalMap line, targetLabels, sourceLabels,
      actualSequence_terminalPrevious_eq nextBound M roots Hsecond second,
      actualSequence_terminalPrevious_eq nextBound M roots Hfirst first] at read
    exact read
  have labelSet : (actualJointBirthTop M roots).labels.labelSet =
      Finset.Icc 1 M.molecule.data.incidence.lineCount := by
    have normalized := remark513CanonicalOneLayerNormalizedLabelSet M s roots
    rw [normalized]
    change Finset.Icc 1 M.molecule.data.incidence.particleLineNumber =
      Finset.Icc 1 M.molecule.data.incidence.lineCount
    rw [M.molecule.data.incidence.particleLineNumber_eq_lineCount]
  have previousEq : Hfirst = Hsecond := by
    apply Subtype.ext
    ext label
    by_cases bounded : label ∈ Finset.Icc 1 M.molecule.data.incidence.lineCount
    · have present : label ∈ (actualJointBirthTop M roots).labels.labelSet := by
        rw [labelSet]
        exact bounded
      obtain ⟨line, named⟩ := ((actualJointBirthTop M roots).labels.mem_labelSet label).mp present
      rw [← named]
      exact (markEqual line).symm
    · have firstAbsent : label ∉ Hfirst.1 := fun member => bounded (Hfirst.2 member)
      have secondAbsent : label ∉ Hsecond.1 := fun member => bounded (Hsecond.2 member)
      simp only [firstAbsent, secondAbsent]
  subst Hsecond
  have sourceEq := wholeFiber_sameH_source_eq_of_recovered nextBound M roots Hfirst first second
    pieceIso interfaces terminalLabels globalIso owners
  cases sourceEq
  rfl
end ActualFiberIdentity


section ActualTopOwners
open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourcePaperSum
open Section15StructuralEngine Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationQualification
open Section6ActualPositiveLayerTruncationJointBirthChart

variable {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
  {s : ℕ} (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)

/-- The actual terminal line map of the SAME whole iso belongs to the
original-top genuine automorphism group and retains its native owner square. -/
private theorem wholeFiber_exists_topAutomorphism_of_wholeIso
    (topFull : M.molecule.data.IsFull)
    (first second : Σ H : RetainedSets M.molecule.data.incidence.lineCount,
      FullSource parameters i H.1)
    (wholeIso : InitialGainMoleculeIso
      (actualPositiveLayerTruncationDecorated nextBound M roots first.1 first.2)
      (actualPositiveLayerTruncationDecorated nextBound M roots second.1 second.2)) :
    ∃ g : topLineAutomorphismGroup M.molecule,
      ∀ line : (actualJointBirthTop M roots).data.incidence.Line,
        wholeFiber_terminalEmbedding nextBound M roots second.1 second.2 (g.val line) =
          wholeIso.moleculeIso.dataIso.incidenceIso.lineEquiv
            (wholeFiber_terminalEmbedding nextBound M roots first.1 first.2 line) := by
  let S := actualSequence nextBound M roots first.1 first.2
  let T := actualSequence nextBound M roots second.1 second.2
  let top := equation587TerminalPositiveLayer (nextIndex i nextBound)
  let sourceRead := wholeFiber_equalPieceIso
    (actualSequence_terminalPiece_eq nextBound M roots first.1 first.2).symm
  let targetRead := wholeFiber_equalPieceIso
    (actualSequence_terminalPiece_eq nextBound M roots second.1 second.2).symm
  obtain ⟨pieceIso, owners, _interfaces, _marks, terminalRootLabels⟩ :=
    fullStructural_previousMarked_readback S T
      (actualSequence_allFull nextBound M roots topFull first.1 first.2)
      (actualSequence_allFull nextBound M roots topFull second.1 second.2) wholeIso.moleculeIso
  let terminalDataIso := (sourceRead.trans (pieceIso top)).trans targetRead.symm
  have terminalMap (line : (actualJointBirthTop M roots).data.incidence.Line) :
      targetRead.incidenceIso.lineEquiv (terminalDataIso.incidenceIso.lineEquiv line) =
        (pieceIso top).incidenceIso.lineEquiv (sourceRead.incidenceIso.lineEquiv line) := by
    change targetRead.incidenceIso.lineEquiv
      (targetRead.incidenceIso.lineEquiv.symm
        ((pieceIso top).incidenceIso.lineEquiv (sourceRead.incidenceIso.lineEquiv line))) = _
    exact targetRead.incidenceIso.lineEquiv.apply_symm_apply _
  let normalizedIso : LabeledMoleculeIso (actualJointBirthTop M roots) (actualJointBirthTop M roots) :=
    { dataIso := terminalDataIso
      rootLabel_map := by
        intro line root
        have nativeRoot : (S.pieces top).1.data.layers.IsRootLine
            (sourceRead.incidenceIso.lineEquiv line) := (sourceRead.isRootLine_iff line).mpr root
        calc
          (actualJointBirthTop M roots).labels (terminalDataIso.incidenceIso.lineEquiv line) =
              (T.pieces top).1.labels
                (targetRead.incidenceIso.lineEquiv (terminalDataIso.incidenceIso.lineEquiv line)) :=
            (wholeFiber_equalPieceIso_labels _ _).symm
          _ = (T.pieces top).1.labels
                ((pieceIso top).incidenceIso.lineEquiv (sourceRead.incidenceIso.lineEquiv line)) :=
            congrArg (T.pieces top).1.labels (terminalMap line)
          _ = (S.pieces top).1.labels (sourceRead.incidenceIso.lineEquiv line) :=
            terminalRootLabels (sourceRead.incidenceIso.lineEquiv line) nativeRoot
          _ = (actualJointBirthTop M roots).labels line := wholeFiber_equalPieceIso_labels _ _ }
  let normalizer := remark513NormalizedRepresentativeIso M.molecule s roots
  let originalIso : LabeledMoleculeIso M.molecule M.molecule :=
    (normalizer.trans normalizedIso).trans normalizer.symm
  let g : topLineAutomorphismGroup M.molecule :=
    ⟨originalIso.dataIso.incidenceIso.lineEquiv, ⟨originalIso, rfl⟩⟩
  have gRead (line : (actualJointBirthTop M roots).data.incidence.Line) :
      g.val line = terminalDataIso.incidenceIso.lineEquiv line := by
    rfl
  refine ⟨g, ?_⟩
  intro line
  change equation588PieceLineToCandidateRaw T top (targetRead.incidenceIso.lineEquiv (g.val line)) =
    wholeIso.moleculeIso.dataIso.incidenceIso.lineEquiv
      (equation588PieceLineToCandidateRaw S top (sourceRead.incidenceIso.lineEquiv line))
  rw [gRead, terminalMap]
  exact owners top (sourceRead.incidenceIso.lineEquiv line)
end ActualTopOwners

section ActualFiberCard
open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section6ActualPositiveLayerTruncationPhysicalCover
open Section6ActualTruncationPreviousCorrelationSource
open Section5InitialGainFullSourcePaperSum
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationQualification
open Section6ActualPositiveLayerTruncationJointBirthChart

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {d s : ℕ}

private abbrev wholeSourceRows (nextBound : i.1 + 1 ≤ parameters.L)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s) :=
  Σ H : RetainedSets (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
    FullSource parameters i H.1

private abbrev wholeSourceFiber (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (base : ActualPositiveTruncationSource parameters i nextBound d s) :=
  {other : ActualPositiveTruncationSource parameters i nextBound d s //
    actualPositiveTruncationSourceToWholeClass nextBound two other =
      actualPositiveTruncationSourceToWholeClass nextBound two base}

private abbrev wholeSourceRowFiber (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber) :=
  {other : wholeSourceRows nextBound fiber //
    actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, other⟩ =
      actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, base⟩}

/-- The quotient equality provides an actual gain-preserving whole map
from the member to the base, with all source choices still unchanged. -/
private def wholeSourceFiberIso (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (base : ActualPositiveTruncationSource parameters i nextBound d s)
    (point : wholeSourceFiber nextBound two base) :
    InitialGainMoleculeIso
      (actualPositiveTruncationSourceRepresentative nextBound two point.1).1
      (actualPositiveTruncationSourceRepresentative nextBound two base).1 := by
  have realIso := Quotient.exact point.2
  change Nonempty (InitialGainMoleculeIso
    (actualPositiveTruncationSourceRepresentative nextBound two point.1).1
    (actualPositiveTruncationSourceRepresentative nextBound two base).1) at realIso
  exact Classical.choice realIso

private theorem wholeSourceFiber_exists_sameTopRow (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber)
    (point : wholeSourceFiber nextBound two ⟨fiber, base⟩) :
    ∃ row : wholeSourceRows nextBound fiber,
      (⟨fiber, row⟩ : ActualPositiveTruncationSource parameters i nextBound d s) = point.1 := by
  have topEq := actualPositiveTruncationSource_topClass_eq_of_wholeIso nextBound two
    point.1 ⟨fiber, base⟩ (wholeSourceFiberIso nextBound two ⟨fiber, base⟩ point)
  rcases point with ⟨⟨otherFiber, row⟩, _sameWhole⟩
  change otherFiber = fiber at topEq
  subst otherFiber
  exact ⟨row, rfl⟩

private def wholeSourceFiberToRow (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber)
    (point : wholeSourceFiber nextBound two ⟨fiber, base⟩) :
    wholeSourceRowFiber nextBound two fiber base := by
  let row := Classical.choose (wholeSourceFiber_exists_sameTopRow nextBound two fiber base point)
  have read := Classical.choose_spec
    (wholeSourceFiber_exists_sameTopRow nextBound two fiber base point)
  refine ⟨row, ?_⟩
  rw [read]
  exact point.2

private theorem wholeSourceFiberToRow_read (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber)
    (point : wholeSourceFiber nextBound two ⟨fiber, base⟩) :
    (⟨fiber, (wholeSourceFiberToRow nextBound two fiber base point).1⟩ :
      ActualPositiveTruncationSource parameters i nextBound d s) = point.1 :=
  Classical.choose_spec (wholeSourceFiber_exists_sameTopRow nextBound two fiber base point)

private theorem wholeSourceFiberToRow_injective (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber) :
    Function.Injective (wholeSourceFiberToRow nextBound two fiber base) := by
  intro first second sameRow
  apply Subtype.ext
  calc
    first.1 = ⟨fiber, (wholeSourceFiberToRow nextBound two fiber base first).1⟩ :=
      (wholeSourceFiberToRow_read nextBound two fiber base first).symm
    _ = ⟨fiber, (wholeSourceFiberToRow nextBound two fiber base second).1⟩ :=
      congrArg (fun row : wholeSourceRowFiber nextBound two fiber base =>
        (⟨fiber, row.1⟩ : ActualPositiveTruncationSource parameters i nextBound d s)) sameRow
    _ = second.1 := wholeSourceFiberToRow_read nextBound two fiber base second

private def wholeSourceRowFiberIso (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber)
    (point : wholeSourceRowFiber nextBound two fiber base) :
    InitialGainMoleculeIso
      (actualPositiveLayerTruncationDecorated nextBound (Quotient.out fiber.1).1
        (Quotient.out fiber.1).2.2.2.2 point.1.1 point.1.2)
      (actualPositiveLayerTruncationDecorated nextBound (Quotient.out fiber.1).1
        (Quotient.out fiber.1).2.2.2.2 base.1 base.2) :=
  wholeSourceFiberIso nextBound two ⟨fiber, base⟩ ⟨⟨fiber, point.1⟩, point.2⟩

private def wholeSourceRowFiberToGroup (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber)
    (point : wholeSourceRowFiber nextBound two fiber base) :
    topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule :=
  Classical.choose (wholeFiber_exists_topAutomorphism_of_wholeIso nextBound
    (Quotient.out fiber.1).1 (Quotient.out fiber.1).2.2.2.2 (Quotient.out fiber.1).2.1
    point.1 base (wholeSourceRowFiberIso nextBound two fiber base point))

private theorem wholeSourceRowFiberToGroup_owner (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber)
    (point : wholeSourceRowFiber nextBound two fiber base)
    (line : (actualJointBirthTop (Quotient.out fiber.1).1
      (Quotient.out fiber.1).2.2.2.2).data.incidence.Line) :
    wholeFiber_terminalEmbedding nextBound (Quotient.out fiber.1).1
        (Quotient.out fiber.1).2.2.2.2 base.1 base.2
        ((wholeSourceRowFiberToGroup nextBound two fiber base point).val line) =
      (wholeSourceRowFiberIso nextBound two fiber base point).moleculeIso.dataIso.incidenceIso.lineEquiv
        (wholeFiber_terminalEmbedding nextBound (Quotient.out fiber.1).1
          (Quotient.out fiber.1).2.2.2.2 point.1.1 point.1.2 line) :=
  Classical.choose_spec (wholeFiber_exists_topAutomorphism_of_wholeIso nextBound
    (Quotient.out fiber.1).1 (Quotient.out fiber.1).2.2.2.2 (Quotient.out fiber.1).2.1
    point.1 base (wholeSourceRowFiberIso nextBound two fiber base point)) line

/-- The two genuine maps to the SAME base are compared on their actual
native owners. Their composite fixes these owners because their read-back
line-image group elements agree, independently of all chosen cut maps. -/
private theorem wholeSourceRowFiberToGroup_injective (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s)
    (base : wholeSourceRows nextBound fiber) :
    Function.Injective (wholeSourceRowFiberToGroup nextBound two fiber base) := by
  intro first second sameGroup
  let firstIso := wholeSourceRowFiberIso nextBound two fiber base first
  let secondIso := wholeSourceRowFiberIso nextBound two fiber base second
  let composite := firstIso.trans secondIso.symm
  let M := (Quotient.out fiber.1).1
  let roots := (Quotient.out fiber.1).2.2.2.2
  have owners (line : (actualJointBirthTop M roots).data.incidence.Line) :
      composite.moleculeIso.dataIso.incidenceIso.lineEquiv
          (wholeFiber_terminalEmbedding nextBound M roots first.1.1 first.1.2 line) =
        wholeFiber_terminalEmbedding nextBound M roots second.1.1 second.1.2 line := by
    have sameImage : firstIso.moleculeIso.dataIso.incidenceIso.lineEquiv
          (wholeFiber_terminalEmbedding nextBound M roots first.1.1 first.1.2 line) =
        secondIso.moleculeIso.dataIso.incidenceIso.lineEquiv
          (wholeFiber_terminalEmbedding nextBound M roots second.1.1 second.1.2 line) :=
      (wholeSourceRowFiberToGroup_owner nextBound two fiber base first line).symm.trans
        ((congrArg (fun g : topLineAutomorphismGroup M.molecule =>
          wholeFiber_terminalEmbedding nextBound M roots base.1 base.2 (g.val line)) sameGroup).trans
            (wholeSourceRowFiberToGroup_owner nextBound two fiber base second line))
    change secondIso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm
      (firstIso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (wholeFiber_terminalEmbedding nextBound M roots first.1.1 first.1.2 line)) = _
    rw [sameImage]
    exact secondIso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm_apply_apply _
  apply Subtype.ext
  exact wholeFiber_rows_eq_of_terminalOwner_identity nextBound M roots
    (Quotient.out fiber.1).2.1 first.1 second.1 composite owners

/-- Every actual gain-FTrc whole-class fiber is finite by the explicit
injection into the genuine finite top LINE-image group. -/
private theorem wholeSourceFiber_finite (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (base : ActualPositiveTruncationSource parameters i nextBound d s) :
    Finite (wholeSourceFiber nextBound two base) := by
  rcases base with ⟨fiber, base⟩
  exact Finite.of_injective
    ((wholeSourceRowFiberToGroup nextBound two fiber base) ∘
      wholeSourceFiberToRow nextBound two fiber base)
    ((wholeSourceRowFiberToGroup_injective nextBound two fiber base).comp
      (wholeSourceFiberToRow_injective nextBound two fiber base))

/-- The original source choices attaining one qualified whole class have
multiplicity at most the top line-image automorphism count. Every selected
retained subset, lower forest and initial gain remains in the source. -/
theorem actualPositiveTruncationSource_wholeFiber_card_le_topLineAutomorphismGroup
    (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (base : ActualPositiveTruncationSource parameters i nextBound d s) :
    Nat.card {other : ActualPositiveTruncationSource parameters i nextBound d s //
      actualPositiveTruncationSourceToWholeClass nextBound two other =
        actualPositiveTruncationSourceToWholeClass nextBound two base} ≤
      Nat.card (topLineAutomorphismGroup (Quotient.out base.1.1).1.molecule) := by
  haveI := wholeSourceFiber_finite nextBound two base
  rcases base with ⟨fiber, base⟩
  exact Nat.card_le_card_of_injective
    ((wholeSourceRowFiberToGroup nextBound two fiber base) ∘
      wholeSourceFiberToRow nextBound two fiber base)
    ((wholeSourceRowFiberToGroup_injective nextBound two fiber base).comp
      (wholeSourceFiberToRow_injective nextBound two fiber base))
end ActualFiberCard

section ActualPLUS
open Classical MeasureTheory Boltzmann.Molecule
open scoped ENNReal NNReal BigOperators

private theorem plusBottom_transport
    {source target : MoleculeData} {d : ℕ}
    (iso : MoleculeDataIso source target) (wellFormed : source.WellFormed)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73Equation78PlusBottomWeight
        (by simpa only [← iso.bounds_eq] using lowest)
        (iso.definition73TransportNormalizedLineLabeling labels) tau fA
        (iso.definition73TransportAdmissibleInitialLinkFactor wellFormed labels epsilon factor)
        (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom) =
      definition73Equation78PlusBottomWeight lowest labels tau fA factor bottom := by
  unfold definition73Equation78PlusBottomWeight
  rw [iso.definition73NormalizedConfiguration_bottomPhaseMeasurableEquiv wellFormed,
    iso.definition73TransportAdmissibleInitialLinkFactor_value wellFormed]
  congr 1
  rw [← iso.incidenceIso.bottomEndEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro edge _
  rw [iso.definition73BottomEndStartTime_bottomEndEquiv]
  have phase := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d)
    iso.incidenceIso.bottomEndEquiv bottom edge
  change _ = _ at phase
  rw [show iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom
    (iso.incidenceIso.bottomEndEquiv edge) = bottom edge from phase]

private theorem plusBottom_labelFactor_ae_eq
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (firstLabels secondLabels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (first : AdmissibleInitialLinkFactor (d := d) wellFormed firstLabels epsilon)
    (second : AdmissibleInitialLinkFactor (d := d) wellFormed secondLabels epsilon)
    (positive : 0 < epsilon) :
    definition73Equation78PlusBottomWeight lowest firstLabels tau fA first =ᵐ[volume]
      definition73Equation78PlusBottomWeight lowest secondLabels tau fA second := by
  have away :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) wellFormed.lineEndWellFormed firstLabels).quasiMeasurePreserving.ae
        (ae_forall_initialLinkDistance_ne (d := d) wellFormed firstLabels positive)
  filter_upwards [away] with bottom haway
  have secondAtFirst :=
    (initialLinkFactorRelation_normalizedBottom_label_iff wellFormed firstLabels secondLabels
      epsilon bottom (second.value (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        wellFormed.lineEndWellFormed secondLabels d bottom))).mpr (second.satisfies _)
  have values := InitialLinkFactorRelation.eq_of_forall_distance_ne haway
    (first.satisfies _) secondAtFirst
  unfold definition73Equation78PlusBottomWeight
  rw [values]

attribute [local instance 100] Fintype.ofFinite

/-- Independent target labels and factor are discharged by genuine link
relation uniqueness on ALL bottoms; schedules and branch choices are the
original independent ones, with target fullness and lowest layer derived. -/
private theorem fullPLUS_iso_lintegral_eq
    {source target : MoleculeData} {d : ℕ}
    (iso : MoleculeDataIso source target) (wellFormed : source.WellFormed)
    (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (sourceFactor : AdmissibleInitialLinkFactor (d := d) wellFormed sourceLabels epsilon)
    (targetFactor : AdmissibleInitialLinkFactor (d := d)
      (iso.wellFormed wellFormed) targetLabels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
        sourcePresentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput full lowest sourceLabels tau fA sourceFactor)
            input)) =
      targetSchedule.definition73FullRegularAssociatedLIntegral (iso.isFull_iff.mpr full)
        (iso.wellFormed wellFormed).linePathWellFormed targetPresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput (iso.isFull_iff.mpr full)
            (by simpa only [← iso.bounds_eq] using lowest) targetLabels tau fA targetFactor)
          input)) := by
  let targetLowest : 1 ≤ target.layers.bounds.ellLo := by
    simpa only [← iso.bounds_eq] using lowest
  let transportedLabels := iso.definition73TransportNormalizedLineLabeling sourceLabels
  let transportedFactor :=
    iso.definition73TransportAdmissibleInitialLinkFactor wellFormed sourceLabels epsilon sourceFactor
  let sourceWeight := definition73Equation78PlusBottomWeight lowest sourceLabels tau fA sourceFactor
  let transportedWeight :=
    definition73Equation78PlusBottomWeight targetLowest transportedLabels tau fA transportedFactor
  let targetWeight := definition73Equation78PlusBottomWeight targetLowest targetLabels tau fA targetFactor
  let chart := iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d
  have measurableWeight : Measurable transportedWeight :=
    measurable_definition73Equation78PlusBottomWeight
      targetLowest transportedLabels tau fA transportedFactor
  have measurableNonnegative : Measurable (fun bottom => ENNReal.ofReal (transportedWeight bottom)) :=
    ENNReal.measurable_ofReal.comp measurableWeight
  rw [sourceSchedule.definition73FullRegularAssociatedLIntegral_equation78Plus
      full lowest sourceLabels tau fA sourceFactor sourcePresentations,
    targetSchedule.definition73FullRegularAssociatedLIntegral_equation78Plus
      (iso.isFull_iff.mpr full) targetLowest targetLabels tau fA targetFactor targetPresentations,
    iso.incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon]
  congr 1
  have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
      Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
      Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource, sameTarget]
  change (∫⁻ bottom in definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
      (definition73RealAssociatedTimeDomain source.layers tau), ENNReal.ofReal (sourceWeight bottom)
      ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence))) =
    ∫⁻ bottom in definition73RegularTimeExtensionBottomSet targetPresentations epsilon
      (definition73RealAssociatedTimeDomain target.layers tau), ENNReal.ofReal (targetWeight bottom)
      ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d target.incidence))
  have weights : (fun bottom => ENNReal.ofReal (sourceWeight bottom)) =
      fun bottom => ENNReal.ofReal (transportedWeight (chart bottom)) := by
    funext bottom
    exact congrArg ENNReal.ofReal
      (plusBottom_transport iso wellFormed lowest sourceLabels tau fA epsilon sourceFactor bottom).symm
  calc
    _ = ∫⁻ bottom in definition73RegularTimeExtensionBottomSet targetPresentations epsilon
          (definition73RealAssociatedTimeDomain target.layers tau),
        ENNReal.ofReal (transportedWeight bottom)
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d target.incidence)) := by
      rw [weights, ← lintegral_map measurableNonnegative chart.measurable,
        iso.definition73RegularBottomEventVolume_map_eq wellFormed.linePathWellFormed
          sourcePresentations targetPresentations epsilon tau]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (plusBottom_labelFactor_ae_eq
        targetLowest transportedLabels targetLabels tau fA transportedFactor targetFactor positive)]
        with bottom same
      exact congrArg ENNReal.ofReal same

/-- A true gain-preserving whole isomorphism preserves the approved FULL
PLUS lower functional with its SAME selected-end gain factor consumed once.
The two actual labelings, admissible factors, schedules and presentations
are independent; no Q-L1 or requested integral equality is a hypothesis. -/
theorem actualInitialGainFullPLUS_iso_lintegral_eq
    {source target : InitialGainMolecule} {d : ℕ}
    (iso : InitialGainMoleculeIso source target)
    (full : source.molecule.data.IsFull)
    (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
    (sourceLabels : NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels : NormalizedLineLabeling target.molecule.data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (sourceFactor : AdmissibleInitialLinkFactor (d := d)
      source.molecule.wellFormed sourceLabels epsilon)
    (targetFactor : AdmissibleInitialLinkFactor (d := d)
      target.molecule.wellFormed targetLabels epsilon)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (targetSchedule : target.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    ENNReal.ofReal (source.gain.factor d epsilon) *
        sourceSchedule.definition73FullRegularAssociatedLIntegral full
          source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput full lowest sourceLabels tau fA sourceFactor)
            input)) =
      ENNReal.ofReal (target.gain.factor d epsilon) *
        targetSchedule.definition73FullRegularAssociatedLIntegral
          (iso.moleculeIso.dataIso.isFull_iff.mpr full)
          target.molecule.wellFormed.linePathWellFormed targetPresentations epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput (iso.moleculeIso.dataIso.isFull_iff.mpr full)
              (by simpa only [← iso.moleculeIso.dataIso.bounds_eq] using lowest)
              targetLabels tau fA targetFactor) input)) := by
  have integralRead := fullPLUS_iso_lintegral_eq iso.moleculeIso.dataIso
    source.molecule.wellFormed full lowest sourceLabels targetLabels tau fA epsilon positive
    sourceFactor targetFactor sourceSchedule targetSchedule sourcePresentations targetPresentations
  have gainRead : source.gain.factor d epsilon = target.gain.factor d epsilon := by
    unfold InitialGainSet.factor
    rw [iso.gain_card]
  rw [gainRead]
  exact congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (target.gain.factor d epsilon) * value) integralRead
end ActualPLUS


section ActualClassWeight
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationPaperSum
open Section6ActualPositiveLayerTruncationQualification
open Section5ActualAE.Topological
open scoped ENNReal BigOperators

/-- The actual all-bottom FULL PLUS with its original gain factor once. -/
private def actualWholeRepresentativePLUS {d : ℕ} {caps : MoleculeData.Definition320Parameters}
    {s : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (representative : ActualPositiveTruncationWholeRepresentative caps s) : ℝ≥0∞ :=
  let decorated := representative.1
  let full := representative.2.2.1
  let lowest := representative.2.1.1.symm.le
  ENNReal.ofReal (decorated.gain.factor d epsilon) *
    decorated.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      full decorated.molecule.wellFormed.linePathWellFormed
      decorated.molecule.wellFormed.definition73AtomBranchPresentationFamily epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput full lowest Identity.equivFin tau fA
          (AdmissibleInitialLinkFactor.ofBoundary decorated.molecule.wellFormed Identity.equivFin
            epsilon (fun _ => convention))) input))

/-- The quotient value is justified by genuine transport of the original
PLUS functional, all initial links and the gain set. No invariant weight
or equality of integrals is supplied by the caller. -/
def actualPositiveTruncationWholeClassPLUS {d : ℕ} {caps : MoleculeData.Definition320Parameters}
    {s : ℕ} (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention) :
    ActualPositiveTruncationWholeClass caps s → ℝ≥0∞ :=
  Quotient.lift (actualWholeRepresentativePLUS epsilon tau fA convention) (by
    intro first second equivalent
    obtain ⟨iso⟩ := equivalent
    exact actualInitialGainFullPLUS_iso_lintegral_eq iso first.2.2.1 first.2.1.1.symm.le
      Identity.equivFin Identity.equivFin tau fA epsilon positive
      (AdmissibleInitialLinkFactor.ofBoundary first.1.molecule.wellFormed Identity.equivFin
        epsilon (fun _ => convention))
      (AdmissibleInitialLinkFactor.ofBoundary second.1.molecule.wellFormed Identity.equivFin
        epsilon (fun _ => convention))
      first.1.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
      second.1.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
      first.1.molecule.wellFormed.definition73AtomBranchPresentationFamily
      second.1.molecule.wellFormed.definition73AtomBranchPresentationFamily)

private instance actualPositiveTruncationSource_finite {parameters : Proposition325Parameters}
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
    (d s : ℕ) : Finite (ActualPositiveTruncationSource parameters i nextBound d s) := by
  dsimp only [ActualPositiveTruncationSource]
  infer_instance

/-- The true source-fiber multiplicity is canceled by the original
placement average. The value on the qualified whole quotient is the actual
FULL PLUS above, rather than a caller-supplied invariant scalar function. -/
theorem actualPositiveTruncationSource_averagedPLUS_le_wholeClassSum
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau fA convention
    (∑' source : ActualPositiveTruncationSource parameters i nextBound d s,
      (Nat.card (topLineAutomorphismGroup (Quotient.out source.1.1).1.molecule) : ℝ≥0∞)⁻¹ *
        W (actualPositiveTruncationSourceToWholeClass nextBound two source)) ≤
      ∑' target : ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s,
        W target := by
  dsimp only
  let Source := ActualPositiveTruncationSource parameters i nextBound d s
  let Target := ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s
  let project : Source → Target := actualPositiveTruncationSourceToWholeClass nextBound two
  let W : Target → ℝ≥0∞ := actualPositiveTruncationWholeClassPLUS
    parameters.epsilon parameters.epsilon_positive parameters.tau
    (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
  let inverseCard (source : Source) :=
    (Nat.card (topLineAutomorphismGroup (Quotient.out source.1.1).1.molecule) : ℝ≥0∞)⁻¹
  let term (source : Source) := inverseCard source * W (project source)
  have fiberBound (target : Target) : (∑' source : project ⁻¹' {target}, term source.1) ≤ W target := by
    by_cases attained : Nonempty (project ⁻¹' {target})
    · let base := Classical.choice attained
      let G := topLineAutomorphismGroup (Quotient.out base.1.1.1).1.molecule
      have sameTerm (source : project ⁻¹' {target}) :
          term source.1 = (Nat.card G : ℝ≥0∞)⁻¹ * W target := by
        have sameClass : project source.1 = project base.1 := source.2.trans base.2.symm
        obtain ⟨iso⟩ : InitialGainMoleculeEquivalent
            (actualPositiveTruncationSourceRepresentative nextBound two source.1).1
            (actualPositiveTruncationSourceRepresentative nextBound two base.1).1 :=
          Quotient.exact sameClass
        have topEqual := actualPositiveTruncationSource_topClass_eq_of_wholeIso
          nextBound two source.1 base.1 iso
        change inverseCard source.1 * W (project source.1) = _
        rw [source.2]
        unfold inverseCard
        rw [topEqual]
      have upper := actualPositiveTruncationSource_wholeFiber_card_le_topLineAutomorphismGroup
        nextBound two base.1
      have fiberUpper : Nat.card (project ⁻¹' {target}) ≤ Nat.card G := by
        change Nat.card {source : Source // project source = project base.1} ≤ Nat.card G at upper
        rw [base.2] at upper
        exact upper
      have castUpper : (Nat.card (project ⁻¹' {target}) : ℝ≥0∞) ≤ (Nat.card G : ℝ≥0∞) := by
        exact_mod_cast fiberUpper
      have ratio : (Nat.card (project ⁻¹' {target}) : ℝ≥0∞) * (Nat.card G : ℝ≥0∞)⁻¹ ≤ 1 :=
        (mul_le_mul' castUpper le_rfl).trans (ENNReal.mul_inv_le_one _)
      letI := Fintype.ofFinite (project ⁻¹' {target})
      calc
        _ = (Nat.card (project ⁻¹' {target}) : ℝ≥0∞) *
            ((Nat.card G : ℝ≥0∞)⁻¹ * W target) := by
          simp_rw [sameTerm]
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Nat.card_eq_fintype_card]
        _ = ((Nat.card (project ⁻¹' {target}) : ℝ≥0∞) * (Nat.card G : ℝ≥0∞)⁻¹) * W target :=
          (mul_assoc _ _ _).symm
        _ ≤ 1 * W target := mul_le_mul' ratio le_rfl
        _ = W target := one_mul _
    · letI : IsEmpty (project ⁻¹' {target}) := ⟨fun source => attained ⟨source⟩⟩
      simp
  change (∑' source : Source, term source) ≤ ∑' target : Target, W target
  rw [← ENNReal.tsum_fiberwise term project]
  exact ENNReal.tsum_le_tsum fiberBound
end ActualClassWeight

section ActualWholeBadMass
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation Section5ActualResidualFamilyIteration
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationPhysicalCover
open Section6ActualPositiveLayerTruncationPaperSum
open scoped NNReal ENNReal BigOperators

/-- The actual paper root cutoff supplies the next-layer cluster cap. -/
private theorem actualWholeBadMass_root_le_nextLambda
    {d : ℕ} (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (i : PositiveCumulantLayerIndex parameters.L)
    (nextBound : i.1 + 1 ≤ parameters.L) (s : ℕ)
    (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|) :
    s ≤ parameters.Lambda (i.1 + 1) := by
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    rw [compatible]
    omega
  exact ((parameters.A_terminal_spec s).mpr logRange).trans
    ((parameters.terminal_le_A dimension nextBound).trans
      (parameters.A_le_Lambda dimension nextBound))

/-- The PAPER finite H/source sum is exactly the literal actual source
row sum of the SAME gain times all-bottom FULL PLUS quotient value. -/
private theorem actualWholeBadMass_fullPLUSSum_readback
    {d s : ℕ} {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L}
    (nextBound : i.1 + 1 ≤ parameters.L) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s) :
    let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
    actualPositiveLayerTruncationFullPLUSSum nextBound (Quotient.out fiber.1).1
      (Quotient.out fiber.1).2.2.2.2 hd two f0 finite convention
      (Quotient.out fiber.1).2.1 (Quotient.out fiber.1).2.2.2.1 =
      ∑' row : Σ H : RetainedSets (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
          FullSource parameters i H.1,
        W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, row⟩) := by
  dsimp only
  let M : Definition57OneLayerMolecule (i.1 + 1) := (Quotient.out fiber.1).1
  let roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s :=
    (Quotient.out fiber.1).2.2.2.2
  let W : ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s → ℝ≥0∞ :=
    actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
    parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
  change actualPositiveLayerTruncationFullPLUSSum nextBound M roots hd two f0 finite convention
    (Quotient.out fiber.1).2.1 (Quotient.out fiber.1).2.2.2.1 =
    ∑' row : Σ H : RetainedSets M.molecule.data.incidence.lineCount, FullSource parameters i H.1,
      W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, row⟩)
  rw [ENNReal.tsum_sigma
    (fun (H : RetainedSets M.molecule.data.incidence.lineCount) (source : FullSource parameters i H.1) =>
      W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, ⟨H, source⟩⟩))]
  simp_rw [tsum_fintype]
  unfold actualPositiveLayerTruncationFullPLUSSum
  apply Finset.sum_congr rfl
  intro H _
  apply Finset.sum_congr rfl
  intro source _
  rfl

/-- The original bad-sector mass, with the original factorial and root
epsilon, is bounded by the qualified whole-class FULL PLUS sum and the
actual strictly earlier residual weighted by the original orbit average.
The epsilon threshold precedes all compatible parameters and actual data.
No source qualification, whole-fiber bound, invariant integrand or rate is
a premise: all are supplied by the actual published predecessors. -/
theorem exists_pos_positiveLayer_physicalBadMass_le_wholeClassPLUSSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        (compatible : parameters.DimensionCompatible d) → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
            (s : ℕ), (s : ℝ) ≤ |Real.log parameters.epsilon| →
            let C := actualSourceTopClass d parameters.epsilon parameters.tau
              (parameters.fParameters (nextIndex i nextBound)) s
            let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
            let prior := actualTruncatedInitialSector hd parameters.epsilon_positive
              parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0
            let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
              parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
            rootScale * (∑' n : ℕ, inverseFactorial n *
              ∫⁻ current : Configuration d (s + n) in
                section15PhysicalBadWordSource parameters.epsilon_positive
                  (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1))
                  parameters.Gamma (parameters.tau.1 : ℝ),
                ENNReal.ofReal |prior (s + n) current|) ≤
              rootScale * (∑' target : ActualPositiveTruncationWholeClass
                  (parameters.fParameters (nextIndex i nextBound)) s, W target) +
              ∑' fiber : C,
                (Nat.card (topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule) : ℝ≥0∞)⁻¹ *
                  (ENNReal.ofReal (associatedIntegralEpsilonFactor d
                    (Quotient.out fiber.1).1.molecule.data parameters.epsilon) *
                    ENNReal.ofReal (∫ current : Configuration d
                      (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
                      |actualLayerResidualFamily parameters hd two f0 i.1
                        (Quotient.out fiber.1).1.molecule.data.incidence.lineCount current|)) := by
  obtain ⟨epsilon0, positive0, paper⟩ :=
    exists_pos_actualPositiveTruncationCorrelationSource_le_fullPLUSSum_fixedScales
      d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial convention i nextBound s logRange
  dsimp only
  let C := actualSourceTopClass d parameters.epsilon parameters.tau
    (parameters.fParameters (nextIndex i nextBound)) s
  let Source := ActualPositiveTruncationSource parameters i nextBound d s
  let Target := ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s
  let representative (fiber : C) := Quotient.out fiber.1
  let M (fiber : C) := (representative fiber).1
  let roots (fiber : C) := (representative fiber).2.2.2.2
  let inverseCard (fiber : C) := (Nat.card (topLineAutomorphismGroup (M fiber).molecule) : ℝ≥0∞)⁻¹
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let W : Target → ℝ≥0∞ := actualPositiveTruncationWholeClassPLUS
    parameters.epsilon parameters.epsilon_positive parameters.tau
    (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
  let prior := actualTruncatedInitialSector hd parameters.epsilon_positive
    parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0
  let badMass (n : ℕ) := ∫⁻ current : Configuration d (s + n) in
    section15PhysicalBadWordSource parameters.epsilon_positive
      (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1))
      parameters.Gamma (parameters.tau.1 : ℝ), ENNReal.ofReal |prior (s + n) current|
  let orbitMass (fiber : C) (n : ℕ) :=
    ∑' orbit : topPlacementOrbit (s + n) (M fiber).molecule,
      ∫⁻ current : Configuration d (s + n) in
        topPlacementPhysicalEvent parameters.epsilon parameters.tau (M fiber) s (roots fiber)
          (Quotient.out orbit), ENNReal.ofReal |prior (s + n) current|
  let tail (fiber : C) := ∑' n : ℕ, inverseFactorial n * rootScale * orbitMass fiber n
  let plus (fiber : C) := actualPositiveLayerTruncationFullPLUSSum nextBound (M fiber)
    (roots fiber) hd two f0 finite convention
    (representative fiber).2.1 (representative fiber).2.2.2.1
  let residual (fiber : C) :=
    ENNReal.ofReal (associatedIntegralEpsilonFactor d (M fiber).molecule.data parameters.epsilon) *
      ENNReal.ofReal (∫ current : Configuration d (M fiber).molecule.data.incidence.lineCount,
        |actualLayerResidualFamily parameters hd two f0 i.1
          (M fiber).molecule.data.incidence.lineCount current|)
  have rootBound := actualWholeBadMass_root_le_nextLambda parameters compatible hd i nextBound s logRange
  have cover (n : ℕ) : badMass n ≤ ∑' fiber : C, orbitMass fiber n :=
    positiveLayer_badMass_le_orbitSum parameters hd two i nextBound rootBound f0
  have sourceBound (fiber : C) :
      tail fiber ≤ rootScale * (inverseCard fiber * plus fiber) + inverseCard fiber * residual fiber := by
    have orbit := positiveLayer_physicalSource_orbitSeries_eq_correlationMass
      parameters hd two f0 finite i nextBound fiber
    have current := paper parameters compatible sameL small two f0 finite spatial convention
      i nextBound s (M fiber) (roots fiber)
      (representative fiber).2.1 (representative fiber).2.2.2.1
    dsimp only at orbit current
    calc
      tail fiber = inverseCard fiber *
          (ENNReal.ofReal (associatedIntegralEpsilonFactor d (M fiber).molecule.data parameters.epsilon) *
            ENNReal.ofReal (∫ current : Configuration d (M fiber).molecule.data.incidence.lineCount in
              definition73PhysicalLabeledReductionTimeSet (M fiber).molecule.data
                parameters.epsilon parameters.tau
                (remark513CanonicalPhysicalNormalizedLineLabeling (M fiber) s (roots fiber))
                (definition73RealAssociatedTimeDomain (M fiber).molecule.data.layers parameters.tau),
              |actualSignedCorrelation parameters.epsilon prior
                (M fiber).molecule.data.incidence.lineCount current|)) := by
        exact orbit
      _ ≤ inverseCard fiber * (rootScale * plus fiber + residual fiber) :=
        mul_le_mul' le_rfl current.2
      _ = rootScale * (inverseCard fiber * plus fiber) + inverseCard fiber * residual fiber := by
        rw [mul_add]
        congr 1
        ac_rfl
  have averagedRead : (∑' fiber : C, inverseCard fiber * plus fiber) =
      ∑' source : Source,
        inverseCard source.1 * W (actualPositiveTruncationSourceToWholeClass nextBound two source) := by
    calc
      _ = ∑' fiber : C, ∑' row : Σ H : RetainedSets (M fiber).molecule.data.incidence.lineCount,
          FullSource parameters i H.1,
          inverseCard fiber * W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, row⟩) := by
        apply tsum_congr
        intro fiber
        have read := actualWholeBadMass_fullPLUSSum_readback nextBound hd two f0 finite convention fiber
        change plus fiber = _ at read
        rw [read]
        exact ENNReal.tsum_mul_left.symm
      _ = _ := (ENNReal.tsum_sigma
        (fun (fiber : C) (row : Σ H : RetainedSets (M fiber).molecule.data.incidence.lineCount,
          FullSource parameters i H.1) =>
          inverseCard fiber * W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, row⟩))).symm
  have averaged : (∑' fiber : C, inverseCard fiber * plus fiber) ≤ ∑' target : Target, W target := by
    rw [averagedRead]
    exact actualPositiveTruncationSource_averagedPLUS_le_wholeClassSum
      parameters hd two f0 finite convention i nextBound
  change rootScale * (∑' n, inverseFactorial n * badMass n) ≤
    rootScale * (∑' target : Target, W target) + ∑' fiber : C, inverseCard fiber * residual fiber
  calc
    _ = ∑' n : ℕ, inverseFactorial n * rootScale * badMass n := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr (fun _ => by ac_rfl)
    _ ≤ ∑' n : ℕ, ∑' fiber : C,
        inverseFactorial n * rootScale * orbitMass fiber n := by
      apply ENNReal.tsum_le_tsum
      intro n
      calc
        _ ≤ (inverseFactorial n * rootScale) * (∑' fiber : C, orbitMass fiber n) :=
          mul_le_mul' le_rfl (cover n)
        _ = _ := by rw [ENNReal.tsum_mul_left]
    _ = ∑' fiber : C, tail fiber := ENNReal.tsum_comm
    _ ≤ ∑' fiber : C,
        (rootScale * (inverseCard fiber * plus fiber) + inverseCard fiber * residual fiber) :=
      ENNReal.tsum_le_tsum sourceBound
    _ = rootScale * (∑' fiber : C, inverseCard fiber * plus fiber) +
        ∑' fiber : C, inverseCard fiber * residual fiber := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl averaged) le_rfl
end ActualWholeBadMass

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
