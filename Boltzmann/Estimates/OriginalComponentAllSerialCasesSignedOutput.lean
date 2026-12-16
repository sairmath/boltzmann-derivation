module

public import Boltzmann.Molecule.Definition93OriginalComponentSerialCaseExhaustion
public import Boltzmann.Estimates.OriginalComponentCrossTopSignedOutput
public import Boltzmann.Estimates.OriginalComponentNonserialSignedOutput
public import Boltzmann.Estimates.OriginalComponentSerialSignedOutput
public import Boltzmann.Estimates.OriginalComponentCrossBottomSignedOutput
public import Boltzmann.Molecule.OriginalNonserialCCNativeWeight

/-!
# Original complete-component signed output without a serial-case premise


Locked Definition7.3/(7.6), printed64--65, and Proposition9.3(2),
printed79--82. The four intrinsic serial cases are derived on the SAME
canonical whole {33B}, all-C, seven-edge component. Each branch supplies
genuine presentations and its actual original scheduled source, fixed
reader, associated normalization and signed native RN function.

The common positive scale precedes epsilon, component geometry and every
test. The exponent is the maximum of the THREE actual logarithmic
exponents, not the maximum of their coefficients: Cstar may be negative.
The additional exp(-1) scale gives abs(log epsilon)>=1. Only the existing
canonical RawIncidence.upsilon d is used; no free exponent-range premise
is introduced. The source and boundary product L1 conclusions and exact
pairing with every measurable native-L1 test remain unchanged.

The canonical exponent range reuses the existing proof of
OriginalNonserialCCNativeWeight.paper_upsilon_range through its reviewed
visibility-only export. No exponent-range premise or replacement proof
is supplied. No physical prescribed-fiber law,
common-profile limit, unrestricted Delta or full P9.3 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentAllSerialCasesSignedOutput

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- Every original complete component in the stated whole {33B} class
has the actual signed native output, with no supplied serial-case flag.
The three slot witnesses retain the exact branch-specific presentation. -/
theorem exists_positive_scale_component_signed_output
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
        (component : sourceData.incidence.MoleculeComponent)
        (_shape : (componentRestrictionData
          sourceData wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
        (_allC : (componentRestrictionData sourceData wellFormed {component}).IsCMolecule)
        (_seven : (componentRestrictionData
          sourceData wellFormed {component}).incidence.edgeCount = 7),
      let target := componentRestrictionData sourceData wellFormed {component}
      ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∃ firstSlot secondSlot fixedBottomSlot : Fin 2,
          F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
          target.incidence.ParentVia bond F G ∧
          (∀ edge : target.incidence.Edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
          (presentations F).bottomEdgeAtSlot firstSlot = bond ∧
          (presentations G).topEdgeAtSlot secondSlot = bond ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot fixedBottomSlot) ∧
          ∀ (schedule : target.incidence.Definition73AtomLinearization)
            (Cstar : ℝ)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_hQ : Measurable Q) (_bound : ∀ originalState, |Q originalState| ≤ 1)
            (_support : ∀ originalState, Q originalState ≠ 0 →
              originalState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              (∀ edge : target.incidence.Edge,
                ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
              (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ RawIncidence.upsilon d ≤
                  ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)),
          let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
          let nativeVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            definition73RestrictFixedPhase d target.incidence state.1
          let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
          let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
          let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
          let RQ := fun fixed => factor *
            ((plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal)
          Measurable RQ ∧
            eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
              |Real.log epsilon| ^
                (max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
                  (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1)))) ∧
            ∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => Q state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
                (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
                  factor * ∫ state, Q state * phi (reader state) ∂source := by
  obtain ⟨scaleSerial, positiveSerial, oneSerial, serialOutput⟩ :=
    OriginalComponentSerialSignedOutput.exists_positive_scale_component_signed_output d hd n0 tau
  obtain ⟨scaleBottom, positiveBottom, _oneBottom, bottomOutput⟩ :=
    OriginalComponentCrossBottomSignedOutput.exists_positive_scale_component_signed_output d hd n0 tau
  obtain ⟨scaleTop, positiveTop, _oneTop, topOutput⟩ :=
    OriginalComponentCrossTopSignedOutput.exists_positive_scale_component_signed_output d hd n0 tau
  obtain ⟨scaleNeither, positiveNeither, _oneNeither, neitherOutput⟩ :=
    OriginalComponentNonserialSignedOutput.exists_positive_scale_component_signed_output d hd n0 tau
  let epsilon0 := min (min scaleSerial scaleBottom)
    (min (min scaleTop scaleNeither) (Real.exp (-1)))
  have positive : 0 < epsilon0 :=
    lt_min (lt_min positiveSerial positiveBottom)
      (lt_min (lt_min positiveTop positiveNeither) (Real.exp_pos _))
  have serialScale : epsilon0 ≤ scaleSerial :=
    (min_le_left _ _).trans (min_le_left _ _)
  have bottomScale : epsilon0 ≤ scaleBottom :=
    (min_le_left _ _).trans (min_le_right _ _)
  have topScale : epsilon0 ≤ scaleTop :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have neitherScale : epsilon0 ≤ scaleNeither :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have logarithmicScale : epsilon0 ≤ Real.exp (-1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨epsilon0, positive, serialScale.trans oneSerial, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven
  have logUpper : Real.log epsilon ≤ -1 :=
    (Real.log_le_iff_le_exp he).mpr (small.trans logarithmicScale)
  have logAtLeastOne : 1 ≤ |Real.log epsilon| := by
    have negativeAbsolute := neg_le_abs (Real.log epsilon)
    linarith
  have canonicalRange : 0 < RawIncidence.upsilon d ∧
      RawIncidence.upsilon d < 1 / (6 * (d : ℝ)) :=
    OriginalNonserialCCNativeWeight.paper_upsilon_range (by omega)
  let exponent1 (Cstar : ℝ) := 2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1
  let exponent2 (Cstar : ℝ) := (((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1
  let exponent3 (Cstar : ℝ) := 4 * Cstar + 1
  have promote (Cstar e : ℝ)
      (leExponent : e ≤ max (exponent1 Cstar) (max (exponent2 Cstar) (exponent3 Cstar))) :
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ e) ≤
        ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^
          (max (exponent1 Cstar) (max (exponent2 Cstar) (exponent3 Cstar)))) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le logAtLeastOne leExponent)
      (Real.rpow_nonneg he.le _))
  rcases OriginalComponentSerialCaseExhaustion.original_serial_cases_exhaustive
      sourceData wellFormed component shape allC seven with
    bothSerial | topOnly | bottomOnly | neitherSerial
  · obtain ⟨F, G, bond, presentations, different, exhaustive, parent, uniqueBond,
        firstBond, secondBond, fixedCarrier, output⟩ :=
      serialOutput epsilon he (small.trans serialScale) sourceData wellFormed component
        shape allC seven bothSerial
    refine ⟨F, G, bond, presentations, 0, 0, 0, different, exhaustive, parent, uniqueBond,
      firstBond, secondBond, fixedCarrier, ?_⟩
    intro schedule Cstar Q hQ bound support
    have actual := output schedule (RawIncidence.upsilon d) canonicalRange Cstar Q hQ bound
      (fun state nonzero => ⟨(support state nonzero).2.1, (support state nonzero).1,
        (support state nonzero).2.2.1, (support state nonzero).2.2.2⟩)
    exact ⟨actual.1, actual.2.1.trans (promote Cstar (exponent1 Cstar) (le_max_left _ _)),
      actual.2.2⟩
  · obtain ⟨F, G, bond, presentations, different, exhaustive, parent, uniqueBond,
        firstBond, secondBond, fixedCarrier, output⟩ :=
      bottomOutput epsilon he (small.trans bottomScale) sourceData wellFormed component
        shape allC seven topOnly
    refine ⟨F, G, bond, presentations, 0, 0, 1, different, exhaustive, parent, uniqueBond,
      firstBond, secondBond, fixedCarrier, ?_⟩
    intro schedule Cstar Q hQ bound support
    have actual := output schedule (RawIncidence.upsilon d) canonicalRange Cstar Q hQ bound
      (fun state nonzero => ⟨(support state nonzero).2.1, (support state nonzero).1,
        (support state nonzero).2.2.1, (support state nonzero).2.2.2⟩)
    have exponentBound : exponent2 Cstar ≤
        max (exponent1 Cstar) (max (exponent2 Cstar) (exponent3 Cstar)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact ⟨actual.1, actual.2.1.trans (promote Cstar (exponent2 Cstar) exponentBound),
      actual.2.2⟩
  · obtain ⟨F, G, bond, presentations, different, exhaustive, parent, uniqueBond,
        firstBond, secondBond, fixedCarrier, output⟩ :=
      topOutput epsilon he (small.trans topScale) sourceData wellFormed component
        shape allC seven bottomOnly
    refine ⟨F, G, bond, presentations, 1, 1, 1, different, exhaustive, parent, uniqueBond,
      firstBond, secondBond, fixedCarrier, ?_⟩
    intro schedule Cstar Q hQ bound support
    have actual := output schedule (RawIncidence.upsilon d) canonicalRange Cstar Q hQ bound
      (fun state nonzero => ⟨(support state nonzero).2.1, (support state nonzero).1,
        (support state nonzero).2.2.1, (support state nonzero).2.2.2⟩)
    have exponentBound : exponent2 Cstar ≤
        max (exponent1 Cstar) (max (exponent2 Cstar) (exponent3 Cstar)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact ⟨actual.1, actual.2.1.trans (promote Cstar (exponent2 Cstar) exponentBound),
      actual.2.2⟩
  · obtain ⟨F, G, bond, presentations, different, exhaustive, parent, uniqueBond,
        firstBond, secondBond, fixedCarrier, output⟩ :=
      neitherOutput epsilon he (small.trans neitherScale) sourceData wellFormed component
        shape allC seven neitherSerial
    refine ⟨F, G, bond, presentations, 1, 0, 1, different, exhaustive, parent, uniqueBond,
      firstBond, secondBond, fixedCarrier, ?_⟩
    intro schedule Cstar Q hQ bound support
    have actual := output schedule Cstar Q hQ bound support
    have exponentBound : exponent3 Cstar ≤
        max (exponent1 Cstar) (max (exponent2 Cstar) (exponent3 Cstar)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨actual.1, actual.2.1.trans (promote Cstar (exponent3 Cstar) exponentBound),
      actual.2.2⟩

end

end Boltzmann.Molecule.OriginalComponentAllSerialCasesSignedOutput
