module

public import Boltzmann.Estimates.Section92TruncationMemberOuter

/-!
# The per-leaf (9.81) bounds on the source facts

Locked arXiv:2408.07818v3: the per-leaf (9.81) and the paragraph after it (printed
p. 90), the (9.54) counts (pp. 85–86), Proposition 9.8 (pp. 90–94), and the remark
of Section 15 that the Section 9.2 analysis applies to `F^trc.err` "with slightly
worse constants".

Copies of three declarations of `Section92ActualLinkWitnessDeficit2B` with the source
membership replaced by `PerLeafSourceFacts` (`Section92TruncationMemberFacts`). The
proofs are the published ones, with the (9.75) assembly
`exists_actual_word_975_capped_assembly_of_weighted_sectorWF`
(`Section92TruncationMemberOuter`) and the canonical deficit bound
`canonicalUnpaid_bounds_of_facts` (`Section92TruncationMemberPrefactor`). The constant
`C` of (9.81) is `nineEightyOneConstant d (2 Γ) γ Bq` (the clock constant of the wide
envelope); the log exponent is unchanged.

## What is proved

* `exists_actual_word_981_capped_per_leaf_of_sectorWF`,
  `exists_actual_word_981_capped_per_leaf_ledgerWF`,
  `exists_actual_word_981_capped_per_leaf_ledger_canonicalWF`.

## Nonclaims

No node or terminal transfer is produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92TruncationMemberPerLeaf

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open scoped ENNReal BigOperators
open Section92TruncationMemberFacts Section92TruncationMemberOuter
open Section92ActualLinkWitnessDeficit2B

noncomputable section

/-! ## The per-leaf (9.81) bounds at incoming-witness choices -/

section PerLeafW

open ProbabilityTheory BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB IncomingWitnessB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualWordPairingB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedPaymentB
open Section92ActualLinkAssignmentB Section92ActualLinkWeightedTerminalB
open Section92ActualLinkWeightedSectorB Section92ActualLinkEmptyLedgerB

section PerLeaf

variable {d : ℕ}

/-- (Copy of
`Section92ActualLinkWitnessDeficit2B.exists_actual_word_981_capped_per_leaf_of_sectorW`
on `PerLeafSourceFacts`, with the constants of the wide envelope at `2 Γ`.)
**The per-leaf (9.81) assembly from a sector bound at incoming-witness choices
and a sector-constant bound.** The statement of
`Section92ActualLinkEmptyLedgerB.exists_actual_word_981_capped_per_leaf_of_sectorB`
with its per-leaf sector bound required only at choices and orientations satisfying
`IncomingWitnessB`: per leaf a link set `A leaf` and a constant `Csec leaf` bounding
the word pairing of the link-weighted Gaussian test at witness choices, with
`Csec leaf ≤ ((Bq+1)^2)^m |log ε|^(Ks(#good+ρ)) ε^(ex leaf)`; then the
normalized original integral of the radius-and-cap restricted covered payload is
at most the sum over the leaves of
`|log ε|^(ledgerLogExponentB … Ks (ρ + #good)) ε^(ex leaf) (C Δ)^m ∏ X_e^d`. The
proof is the published one with
`exists_actual_word_975_capped_assembly_of_weighted_sectorW`. -/
theorem exists_actual_word_981_capped_per_leaf_of_sectorWF
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      PerLeafSourceFacts (p.fParameters capLayer) source →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (_before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (_highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Ks : ℝ) (A : Leaf output.word → Finset source.molecule.data.incidence.Link)
          (Csec : Leaf output.word → ℝ≥0∞) (ex : Leaf output.word → ℝ),
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d),
            wordPairingB output leaf (normalThreeSelectCore output leaf) noTwo choices schedule
                input.presentations theta
              (fun obs => sourceLinkWeightB input (A leaf) obs.2 *
                Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                  f0 finite output leaf (normalThreeSelectCore output leaf) noTwo choices
                  orientations theta beta Bq alpha Cv obs) ≤ Csec leaf) →
          (∀ leaf : Leaf output.word, Csec leaf ≤ ENNReal.ofReal
            (((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ (Ks * ((goodCount input output.word leaf : ℝ) +
                (source.definition71Rho : ℝ))) * p.epsilon ^ ex leaf)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (ledgerLogExponentB d layers C954 Cv Ks *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ ex leaf *
                (nineEightyOneConstant d (2 * Gamma) gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, assembly⟩ :=
    exists_actual_word_975_capped_assembly_of_weighted_sectorWF
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (Real.exp (-1)), lt_min positive0 (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    facts
  have smallAssembly : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe : Real.log p.epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨B, oneB, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq smallAssembly
    two f0 finite source family constants input capLayer facts
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound Ks A Csec ex sectors sectorConstant count954 sourceCount terminalCount
    sourceSchedule X one
  have finiteSec : ∀ leaf, Csec leaf ≠ ⊤ := fun leaf =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sectorConstant leaf)
  have bound := perOutput output (normalThreeSelectCore output) noTwo separated tau_same q ell
    before highest T horizon Bq BqNonnegative solutionBound A Csec finiteSec sectors sourceSchedule
    X one
  refine bound.trans ?_
  apply Finset.sum_le_sum
  intro leaf _
  -- The per-leaf term.
  set L := |Real.log p.epsilon| with LDef
  set m := source.molecule.data.incidence.atomCount with mDef
  set g := goodCount input output.word leaf with gDef
  set ρ := source.definition71Rho with ρDef
  set e := ex leaf with eDef
  set spine := (outputCoSpineBCore output leaf (normalThreeSelectCore output leaf) noTwo).2
    with spineDef
  set omitted := (Finset.univ : Finset source.molecule.data.incidence.Atom) \
    Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
      (normalThreeSelectCore output leaf) noTwo with omittedDef
  set u := (Finset.univ \ Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card
    with uDef
  set P := ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d with PDef
  set σ' := max 1 (HardSphere.collisionSphereMeasure d Set.univ).toReal with σDef
  set KB := clockLogExponent d layers Cv with KBDef
  set a := 1 + 8 * (d : ℝ) * max 0 Cv with aDef
  set cc := clockConstant (2 * Gamma) gamma with ccDef
  set c₃ := (6 * Real.exp (2 * Real.pi)) ^ (5 * d) with c₃Def
  set Δ := (Delta.1 : ℝ) with ΔDef
  have LPositive : 0 < L := zero_lt_one.trans_le logOne
  have ΔNonnegative : 0 ≤ Δ := NNReal.coe_nonneg _
  have ccNonnegative : 0 ≤ cc := clockConstant_nonneg (2 * Gamma) gamma
  have KBNonnegative : 0 ≤ KB := clockLogExponent_nonneg d layers Cv
  have aNonnegative : 0 ≤ a := by
    have : 0 ≤ max 0 Cv := le_max_left 0 Cv
    have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    positivity
  have σOne : 1 ≤ σ' := le_max_left _ _
  have c₃Nonnegative : 0 ≤ c₃ := pow_nonneg (by positivity) _
  have PNonnegative : 0 ≤ P :=
    Finset.prod_nonneg fun edge _ => pow_nonneg (zero_le_one.trans (one edge)) d
  have epsilonPowerNonnegative : 0 ≤ p.epsilon ^ e := Real.rpow_nonneg epsilonPositive.le e
  have AbNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m := pow_nonneg (pow_nonneg (by linarith) 2) m
  -- The clock payment of Proposition 9.8.
  have tauLe : input.tau.1 ≤ Delta.1 := by rw [tau_same]; exact tauRange
  have clock := clocks input.tau tauLe omitted
  -- The collision sphere mass of the selected terminals.
  have selectedCard :
      (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤ m := by
    rw [Section92ActualSelectedAtomsB.card_selectedTerminalComponentsB,
      ← Section92ActualSelectedAtomsB.card_selectedAtomsB]
    have mapped : (Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
        (normalThreeSelectCore output leaf) noTwo).card =
        (Section92ActualSelectedAtomsB.selectedAtomsB spine).card := Finset.card_map _
    rw [← mapped]
    calc
      _ ≤ (Finset.univ : Finset source.molecule.data.incidence.Atom).card := Finset.card_le_univ _
      _ = m := by simp [mDef]
  have sphere : (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB
      spine) => HardSphere.collisionSphereMeasure d)) Set.univ ≤ ENNReal.ofReal (σ' ^ m) := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have sphereLe : HardSphere.collisionSphereMeasure d Set.univ ≤ ENNReal.ofReal σ' := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (HardSphere.collisionSphereMeasure d) Set.univ)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have oneLe : 1 ≤ ENNReal.ofReal σ' := ENNReal.one_le_ofReal.mpr σOne
    calc
      HardSphere.collisionSphereMeasure d Set.univ ^
          (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤
          ENNReal.ofReal σ' ^
            (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card :=
        pow_le_pow_left₀ zero_le sphereLe _
      _ ≤ ENNReal.ofReal σ' ^ m := pow_le_pow_right₀ oneLe selectedCard
      _ = ENNReal.ofReal (σ' ^ m) := (ENNReal.ofReal_pow (zero_le_one.trans σOne) m).symm
  -- The (9.54) counts of the clock and end-radius exponents.
  have counts := count954 leaf
  have omittedCount : (omitted.card : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : omitted.card ≤ 3 * C954 * (g + ρ) := by
      have bound := sourceCount leaf
      have head := counts.notNormalThree_le
      have deleted := counts.deleted_le
      calc
        omitted.card ≤ 2 * notNormalThreeCountCore output leaf + leafDeletedCountCore output leaf :=
          bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) deleted
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have terminalCountReal : (u : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : u ≤ 3 * C954 * (g + ρ) := by
      have bound := terminalCount leaf
      have head := counts.notNormalThree_le
      have empty := counts.emptyEnd_le
      calc
        u ≤ 2 * notNormalThreeCountCore output leaf +
            GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) empty
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have exponentBound : KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
      a * (u : ℝ) ≤ ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ)) := by
    have gNonnegative : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h1 : KB * (omitted.card : ℝ) ≤ KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left omittedCount KBNonnegative
    have h2 : a * (u : ℝ) ≤ a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left terminalCountReal aNonnegative
    have h3 : KB * (ρ : ℝ) ≤ KB * ((g : ℝ) + (ρ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) KBNonnegative
    calc
      KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) =
          KB * (ρ : ℝ) + KB * (omitted.card : ℝ) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) := by
        ring
      _ ≤ KB * ((g : ℝ) + (ρ : ℝ)) + KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) +
          Ks * ((g : ℝ) + (ρ : ℝ)) + a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) := by
        linarith
      _ = ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ)) := by
        simp only [ledgerLogExponentB, ← KBDef, ← aDef]
        ring
  -- Assembly of the four factors.
  have clockNonnegative : 0 ≤ (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) :=
    mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
      (Real.rpow_nonneg LPositive.le _)
  have sectorNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e :=
    mul_nonneg (mul_nonneg AbNonnegative (Real.rpow_nonneg LPositive.le _))
      epsilonPowerNonnegative
  have radiusNonnegative : 0 ≤ c₃ ^ m * L ^ (a * (u : ℝ)) * P :=
    mul_nonneg (mul_nonneg (pow_nonneg c₃Nonnegative m) (Real.rpow_nonneg LPositive.le _))
      PNonnegative
  have sectorLe : Csec leaf ≤ ENNReal.ofReal (((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) := by
    exact sectorConstant leaf
  calc
    ENNReal.ofReal B * Csec leaf * ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
        volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
          input.tau omitted) *
        (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
          HardSphere.collisionSphereMeasure d)) Set.univ =
        (ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau omitted)) * Csec leaf *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
          (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
            HardSphere.collisionSphereMeasure d)) Set.univ := by
      ring
    _ ≤ ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)))) *
          ENNReal.ofReal (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * ENNReal.ofReal (σ' ^ m) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' clock sectorLe) le_rfl) sphere
    _ = ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
          (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg clockNonnegative sectorNonnegative)
          radiusNonnegative),
        ENNReal.ofReal_mul (mul_nonneg clockNonnegative sectorNonnegative),
        ENNReal.ofReal_mul clockNonnegative]
    _ ≤ ENNReal.ofReal (L ^ (ledgerLogExponentB d layers C954 Cv Ks *
          ((ρ : ℝ) + (g : ℝ))) * p.epsilon ^ e *
          (nineEightyOneConstant d (2 * Gamma) gamma Bq * Δ) ^ m * P) := by
      apply ENNReal.ofReal_le_ofReal
      have split : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) = L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * L ^ (a * (u : ℝ)) := by
        rw [Real.rpow_add LPositive, Real.rpow_add LPositive]
      have constantSplit : (nineEightyOneConstant d (2 * Gamma) gamma Bq * Δ) ^ m =
          (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m := by
        simp only [nineEightyOneConstant, ← ccDef, ← c₃Def, ← σDef]
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        ring
      have monotone : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) ≤ L ^ (ledgerLogExponentB d layers C954 Cv Ks *
            ((ρ : ℝ) + (g : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le logOne exponentBound
      have constantNonnegative : 0 ≤ (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
          AbNonnegative) (pow_nonneg c₃Nonnegative m)) (pow_nonneg (zero_le_one.trans σOne) m)
      calc
        (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
            (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m =
            L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
              a * (u : ℝ)) * p.epsilon ^ e *
              ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          rw [split]
          ring
        _ ≤ L ^ (ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          apply mul_le_mul_of_nonneg_right _ PNonnegative
          apply mul_le_mul_of_nonneg_right _ constantNonnegative
          exact mul_le_mul_of_nonneg_right monotone epsilonPowerNonnegative
        _ = L ^ (ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * (nineEightyOneConstant d (2 * Gamma) gamma Bq * Δ) ^ m * P := by
          rw [constantSplit]

/-- (Copy of
`Section92ActualLinkWitnessDeficit2B.exists_actual_word_981_capped_per_leaf_ledgerW`
on `PerLeafSourceFacts`, with the constants of the wide envelope at `2 Γ`.)
**The per-leaf (9.81) bound from multi-link weighted transfers at
incoming-witness choices and the global ledger of the good empty ends.** The
statement of `Section92ActualLinkEmptyLedgerB.exists_actual_word_981_capped_per_leaf_ledgerB`
with the node and terminal transfers of the MULTI-link assignment `a leaf` required
only at choices and orientations satisfying `IncomingWitnessB`; the node and
terminal bounds of the ledger `ledger leaf` (`sector_constant_le_nineEightyOneB_ledger`,
at `c₁² ≤ |log ε|`) are unchanged: every leaf term is at most
`|log ε|^(K (ρ + #good)) ε^(υ(#good - #unpaid) - (d-1)#bad) (C Δ)^m ∏ X_e^d`
with `K = nineEightyOneLogExponent d layers C954 Cv (2 K₁)`. The proof is the
published one with `wordPairing_multiLink_weighted_le_terminal_costW` and
`exists_actual_word_981_capped_per_leaf_of_sectorW`. -/
theorem exists_actual_word_981_capped_per_leaf_ledgerWF
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      PerLeafSourceFacts (p.fParameters capLayer) source →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (gammaFold : ℝ), gammaFold ≤ beta / 10 →
        ∀ (c₁ K₁ : ℝ), 1 ≤ c₁ → 0 ≤ K₁ → c₁ ^ 2 ≤ |Real.log p.epsilon| →
          Bq + 1 ≤ |Real.log p.epsilon| →
        ∀ (a : ∀ leaf : Leaf output.word,
            MultiLinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (ledger : ∀ leaf : Leaf output.word,
            EmptyEndLedgerB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d)
              (n : ℕ) (more : n + 1 < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length),
            Section92ActualLinkWeightedFoldB.PrefixNodeWeightedTransferB p dimension two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv ((a leaf).weight n)
              ((a leaf).weight (n + 1)) n more (cost leaf n)) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d),
            PrefixTerminalWeightedTransferB p dimension two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv
              ((a leaf).weight ((refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1))
              (a leaf).terminalFactor (t leaf)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁ *
                  p.epsilon ^ upsilon d) ^ (ledger leaf).count n)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n *
                      (c₁ * |Real.log p.epsilon| ^ K₁ * p.epsilon ^ upsilon d) ^
                        (ledger leaf).count n)) →
          (∀ (leaf : Leaf output.word),
            ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf)
                ((refinePlanB (normalThreeSelectCore output leaf)
                  (outputMolecule output.word leaf)).length - 1) *
                emptyGainWeightCore output leaf) * t leaf ≤
              ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁) ^
                (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
              ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
                  ((refinePlanB (normalThreeSelectCore output leaf)
                    (outputMolecule output.word leaf)).length - 1) *
                ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                  (ledger leaf).relievedFactor e)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          1 ≤ source.definition71Rho →
          (∀ (leaf : Leaf output.word), source.molecule.data.incidence.lineCount ≤
            2 * source.molecule.data.incidence.atomCount +
              GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (nineEightyOneLogExponent d layers C954 Cv (2 * K₁) *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
                    ((ledger leaf).unpaid.card : ℝ)) -
                  ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
                (nineEightyOneConstant d (2 * Gamma) gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, generic⟩ := exists_actual_word_981_capped_per_leaf_of_sectorWF
    layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
    C954
  refine ⟨min epsilon0 (Real.exp (-1)), lt_min positive0 (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    facts
  have smallGeneric : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 :=
    smallLog.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe : Real.log p.epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨B, oneB, perOutput⟩ := generic p dimensionEq layersEq GammaEq smallGeneric two f0 finite
    source family constants input capLayer facts
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog a ledger
    cost t transfer terminal unitNodes lossNodes terminalBound count954 sourceCount terminalCount
    rhoPositive linesBound sourceSchedule X one
  have sectors := fun leaf : Leaf output.word =>
    wordPairing_multiLink_weighted_le_terminal_costW p dimension two f0 finite output leaf
      (normalThreeSelectCore output leaf) noTwo beta betaPositive.le gammaFold gammaFoldUpper q
      ell before highest Bq Cv (a leaf) (cost leaf) (transfer leaf) (t leaf) (terminal leaf)
  have constant := fun leaf : Leaf output.word =>
    sector_constant_le_nineEightyOneB_ledger output leaf (ledger leaf) epsilonPositive epsilonOne
      logOne Bq BqNonnegative c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog C954 (cost leaf)
      (t leaf) (unitNodes leaf) (lossNodes leaf) (terminalBound leaf) (count954 leaf) rhoPositive
      (linesBound leaf)
  exact perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound ((2 * K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ))
    (fun leaf => (a leaf).links)
    (fun leaf => ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range ((refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1), cost leaf j) * t leaf)
    (fun leaf => upsilon d * ((goodCount input output.word leaf : ℝ) -
        ((ledger leaf).unpaid.card : ℝ)) - ((d : ℝ) - 1) * (badCount output.word leaf : ℝ))
    sectors constant count954 sourceCount terminalCount sourceSchedule X one

end PerLeaf

end PerLeafW

/-! ## The per-leaf (9.81) bound with the canonical deficit at incoming-witness choices -/

section CanonicalW

open ProbabilityTheory BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (ChoicesB AnglesB OrientationsB IncomingWitnessB)
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedTerminalB
open Section92ActualLinkWeightedSectorB Section92ActualLinkEmptyLedgerB
open Section92ActualLinkEmptyMatchingB

section PerLeaf

variable {d : ℕ}

/-- (Copy of
`Section92ActualLinkWitnessDeficit2B.exists_actual_word_981_capped_per_leaf_ledger_canonicalW`
on `PerLeafSourceFacts`, with the constants of the wide envelope at `2 Γ`.)
**The per-leaf (9.81) bound with the canonical deficit, from transfers at
incoming-witness choices.** The statement of
`Section92ActualLinkDeficitInputB.exists_actual_word_981_capped_per_leaf_ledger_canonicalB`
with the node and terminal transfers required only at choices and orientations
satisfying `IncomingWitnessB` (the statement of
`exists_actual_word_981_capped_per_leaf_ledgerW` for ledgers whose unpaid set is
`canonicalUnpaidB`): every leaf term is at most
`|log ε|^(K (ρ + #good)) ε^(υ(#good - D) - (d-1)#bad) (C Δ)^m ∏ X_e^d` with
`D = #canonicalUnpaidB`, `K = nineEightyOneLogExponent d layers C954 Cv (2 K₁)`,
and `2 D ≤ #good`, `2 D ≤ ρ` at every leaf. -/
theorem exists_actual_word_981_capped_per_leaf_ledger_canonicalWF
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      PerLeafSourceFacts (p.fParameters capLayer) source →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (gammaFold : ℝ), gammaFold ≤ beta / 10 →
        ∀ (c₁ K₁ : ℝ), 1 ≤ c₁ → 0 ≤ K₁ → c₁ ^ 2 ≤ |Real.log p.epsilon| →
          Bq + 1 ≤ |Real.log p.epsilon| →
        ∀ (a : ∀ leaf : Leaf output.word,
            MultiLinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (ledger : ∀ leaf : Leaf output.word,
            EmptyEndLedgerB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
          (∀ leaf : Leaf output.word, (ledger leaf).unpaid = canonicalUnpaidB output leaf) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d)
              (n : ℕ) (more : n + 1 < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length),
            Section92ActualLinkWeightedFoldB.PrefixNodeWeightedTransferB p dimension two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv ((a leaf).weight n)
              ((a leaf).weight (n + 1)) n more (cost leaf n)) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d),
            PrefixTerminalWeightedTransferB p dimension two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv
              ((a leaf).weight ((refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1))
              (a leaf).terminalFactor (t leaf)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁ *
                  p.epsilon ^ upsilon d) ^ (ledger leaf).count n)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n *
                      (c₁ * |Real.log p.epsilon| ^ K₁ * p.epsilon ^ upsilon d) ^
                        (ledger leaf).count n)) →
          (∀ (leaf : Leaf output.word),
            ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf)
                ((refinePlanB (normalThreeSelectCore output leaf)
                  (outputMolecule output.word leaf)).length - 1) *
                emptyGainWeightCore output leaf) * t leaf ≤
              ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁) ^
                (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
              ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
                  ((refinePlanB (normalThreeSelectCore output leaf)
                    (outputMolecule output.word leaf)).length - 1) *
                ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                  (ledger leaf).relievedFactor e)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          1 ≤ source.definition71Rho →
          (∀ (leaf : Leaf output.word), source.molecule.data.incidence.lineCount ≤
            2 * source.molecule.data.incidence.atomCount +
              GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) →
          (∀ leaf : Leaf output.word,
            2 * (canonicalUnpaidB output leaf).card ≤ goodCount input output.word leaf ∧
              2 * (canonicalUnpaidB output leaf).card ≤ source.definition71Rho) ∧
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (nineEightyOneLogExponent d layers C954 Cv (2 * K₁) *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
                    ((canonicalUnpaidB output leaf).card : ℝ)) -
                  ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
                (nineEightyOneConstant d (2 * Gamma) gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, ledgerBound⟩ := exists_actual_word_981_capped_per_leaf_ledgerWF
    layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
    C954
  refine ⟨epsilon0, positive0, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    facts
  obtain ⟨B, oneB, perOutput⟩ := ledgerBound p dimensionEq layersEq GammaEq small two f0 finite
    source family constants input capLayer facts
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog a ledger
    cost t canonical transfer terminal unitNodes lossNodes terminalBound count954 sourceCount
    terminalCount rhoPositive linesBound
  refine ⟨fun leaf => canonicalUnpaid_bounds_of_facts output leaf facts, ?_⟩
  intro sourceSchedule X one
  refine (perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge
    BqLog a ledger cost t transfer terminal unitNodes lossNodes terminalBound count954 sourceCount
    terminalCount rhoPositive linesBound sourceSchedule X one).trans_eq ?_
  refine Finset.sum_congr rfl fun leaf _ => ?_
  rw [canonical leaf]

end PerLeaf

end CanonicalW

end

end Boltzmann.Estimates.Section92TruncationMemberPerLeaf
