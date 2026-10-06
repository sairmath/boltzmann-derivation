module

public import Boltzmann.Estimates.Section14SelectedGainFamily
public import Boltzmann.Estimates.Section14PhysicalTerminalGainCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The actual reserved native gain product absorbs its logarithmic loss

The threshold depends only on the actual dimension and velocity cutoff
power, before the original molecule, tally, choices and observable. Each
selected genuine native fiber spends nine tenths of its upsilon gain on
its local logarithm. The ORIGINAL exact-T inequality rho ≤ Gamma times
the cyclic-cluster count then retains precisely the printed exponent
upsilon*rho/(10*Gamma), including zero cap and an empty selected family.
Consumer: the reserved gain factor in physical (14.28), P6.1 and Theorem 1.
The joint source and every-boundary readback laws remain attached to the
kernels chosen before q. This is not a whole-source integral factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14PhysicalNativeGainLogAbsorption
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence Filter Topology
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition ActualTerminalLocalLaws
open Section14TerminalTest Section14ClusterPieces
open scoped ENNReal BigOperators
noncomputable section

private theorem native_log_threshold (d : ℕ) (dimension : 2 ≤ d) (Cv : ℝ) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
        epsilon ≤ Real.exp (-1) ∧
        epsilon ^ initialLinkUpsilon d *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4) ≤
          epsilon ^ (initialLinkUpsilon d / 10) := by
  let u := initialLinkUpsilon d
  let E : ℝ := ((d : ℝ) + 1) * max 0 Cv + 4
  have positive : 0 < u :=
    (OriginalNonserialCCNativeWeight.paper_upsilon_range (d := d) (by omega)).1
  have quotient : Tendsto (fun e : ℝ => |Real.log e| ^ E / e ^ (-(9 * u / 10)))
      (𝓝[>] 0) (𝓝 0) :=
    (isLittleO_abs_log_rpow_rpow_nhdsGT_zero E
      (by linarith : -(9 * u / 10) < 0)).tendsto_div_nhds_zero
  have decay : Tendsto (fun e : ℝ => |Real.log e| ^ E * e ^ (9 * u / 10))
      (𝓝[>] 0) (𝓝 0) := by
    apply quotient.congr'
    filter_upwards [eventually_mem_nhdsWithin] with e he
    rw [Real.rpow_neg he.out.le, div_inv_eq_mul]
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, |Real.log e| ^ E * e ^ (9 * u / 10) < 1 :=
    decay.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨radius, radiusPositive, ball⟩ := Metric.mem_nhdsWithin_iff.mp small
  refine ⟨min (radius / 2) (Real.exp (-1)),
    lt_min (half_pos radiusPositive) (Real.exp_pos _), ?_⟩
  intro epsilon epsilonPositive epsilonSmall
  have nearby : epsilon ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos epsilonPositive]
    have bound := epsilonSmall.trans (min_le_left _ _)
    linarith
  have oneEnd : |Real.log epsilon| ^ E * epsilon ^ (9 * u / 10) ≤ 1 :=
    le_of_lt (ball ⟨nearby, epsilonPositive⟩)
  refine ⟨epsilonSmall.trans (min_le_right _ _), ?_⟩
  calc
    _ = epsilon ^ (u / 10) * (|Real.log epsilon| ^ E * epsilon ^ (9 * u / 10)) := by
      change epsilon ^ u * |Real.log epsilon| ^ E = _
      have split : epsilon ^ u = epsilon ^ (u / 10) * epsilon ^ (9 * u / 10) := by
        calc
          _ = epsilon ^ (u / 10 + 9 * u / 10) := congrArg (fun power : ℝ => epsilon ^ power) (by ring)
          _ = _ := Real.rpow_add epsilonPositive _ _
      rw [split]
      ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left oneEnd
        (Real.rpow_nonneg epsilonPositive.le (u / 10))

/-- Uniform log absorption for the SAME actual selected native fibers,
with the unchanged paper recollision exponent and genuine source laws. -/
theorem physical_choice_two_native_gain_log_absorption
    (d : ℕ) (dimension : 2 ≤ d) (Cv : ℝ) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
    ∀ {parameters : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative parameters M)
    (hasAtom : Nonempty M.data.incidence.Atom),
    let data := M.section14RegularizedData member.2.2.2.1
      (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1
      (section14_exact_T_connected member) hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let I := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    ∀ {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
      (T : data.incidence.proposition1217Tally), T.start = Finset.univ →
      T.steps = (List.ofFn fun i => (blocks i).steps).flatten →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ (index : I ↪ Fin n)
        (first second : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps),
        (∀ i, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first i).port)
          (data.incidence.portEdge (second i).port)) →
      ∀ (pairs : (i : I) → Section14FirstPairWitness data.incidence (blocks (index i)).steps
          (first i).port (second i).port)
        (original : data.incidence.Definition73AtomBranchPresentationFamily),
      let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
      let rho := (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ)
      ∃ refs : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps,
      ∀ branch : I → Fin 2,
        let chosen := fun i => terminalOfOriginalAtom tree
          (if branch i = 0 then (refs i).creator else (pairs i).firstAtom)
        Function.Injective chosen ∧ (Finset.univ.image chosen).card = Fintype.card I ∧
          rho / (10 * (parameters.recollisionCap : ℝ)) ≤ ((Finset.univ.image chosen).card : ℝ) ∧
        ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ epsilon₀ →
        ∃ (presentations : (i : I) →
            (terminalData tree (chosen i)).incidence.Definition73AtomBranchPresentationFamily)
          (source : (i : I) → Kernel
            (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
            (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence)),
          (∀ i : I,
            let target := terminalData tree (chosen i)
            let schedule := (terminalWellFormed tree (chosen i)).parentAcyclic.definition73AtomLinearization
            IsSFiniteKernel (source i) ∧
              (∀ test : Definition73FixedPhaseConfiguration d target.incidence ×
                  Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
                Measurable test →
                (∫⁻ state, test (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure (presentations i) epsilon) =
                  ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂source i fixed ∂volume) ∧
              (∀ fixed, ∀ᵐ state ∂source i fixed,
                definition73RestrictFixedPhase d target.incidence state.1 = fixed)) ∧
          ∀ (tau : PositiveLayerWidth), epsilon ≤ Real.exp (-1) →
            epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
              (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
            (∀ i, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold d
              (terminalData tree (chosen i)).layers.bounds.ellHi (tau.1 : ℝ)) →
          ∀ (Cx : ℝ)
            (centers : (i : I) → (terminalData tree (chosen i)).incidence.Edge → Position d)
            (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
            Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
            (∀ i state, q state ≠ 0 →
              let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                (definition73RestrictStarPhase d data.incidence state.1, state.2) (chosen i)
              value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree (chosen i)).layers tau ∧
              ∀ edge, ‖(value.1 edge).1 - centers i edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
            (∀ state, q state ≠ 0 → ∀ atom,
              state ∈ (original atom).definition73RegularContactStateSet epsilon) →
            (∀ i state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
              (data.incidence.portEdge (first i).port) (data.incidence.portEdge (second i).port) (branch i)) →
            ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
              (inputs : ∀ part : TerminalComponent tree,
                Definition73RealAssociatedVariables d (terminalData tree part).incidence),
              (∀ i, Integrable (fun state => q (reassemble tree d fixed inputs (chosen i) state))
                (source i (terminalFixedParameters tree d fixed inputs (chosen i)))) ∧
              (∏ i : I, ENNReal.ofReal
                  (definition73AssociatedEpsilonFactor d (terminalData tree (chosen i)).incidence epsilon) *
                (∫⁻ state, ENNReal.ofReal |q (reassemble tree d fixed inputs (chosen i) state)|
                  ∂source i (terminalFixedParameters tree d fixed inputs (chosen i)))) ≤
                ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho /
                  (10 * (parameters.recollisionCap : ℝ)))) := by
  obtain ⟨epsilon₀, thresholdPositive, threshold⟩ := native_log_threshold d dimension Cv
  refine ⟨epsilon₀, thresholdPositive, ?_⟩
  intro parameters M member hasAtom data wf I n blocks T start record shapes index first second notSame pairs original tree rho
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  obtain ⟨refs, family⟩ := exists_distinct_reference_gain_family data wf regular blocks T start record
    shapes index first second notSame pairs original
  refine ⟨refs, ?_⟩
  intro branch chosen
  obtain ⟨distinct, cardinal, factory⟩ := family branch
  have counted := physical_choice_two_terminal_gain_count M member hasAtom blocks T start record shapes
    index refs (fun i => (first i).port) (fun i => (second i).port) pairs branch
  refine ⟨distinct, cardinal, counted.2.2.1, ?_⟩
  intro epsilon positive epsilonSmall
  obtain ⟨presentations, source, law⟩ := factory d dimension epsilon positive
  refine ⟨presentations, source, fun i => ⟨(law i).1, (law i).2.1, (law i).2.2.1⟩, ?_⟩
  intro tau smallLog smallNear smallFar Cx centers q measurableQ bounded support contacts cases fixed inputs
  have gains (i : I) := (law i).2.2.2 tau smallLog smallNear (smallFar i)
    Cx Cv (centers i) q measurableQ bounded (support i) contacts (cases i) fixed inputs
  refine ⟨fun i => (gains i).1, ?_⟩
  have localBound := (threshold epsilon positive epsilonSmall).2
  have upsilon : 0 < initialLinkUpsilon d :=
    (OriginalNonserialCCNativeWeight.paper_upsilon_range (d := d) (by omega)).1
  have rhoBound := section14_exactT_rho_le_cap_mul_cyclic_clusters M member
  have clusterCard : Fintype.card I = (Finset.univ.filter fun cluster :
      M.data.ExactLayerCluster M.data.layers.bounds.top =>
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster).card :=
    Fintype.card_subtype _
  rw [← clusterCard] at rhoBound
  have exponent : initialLinkUpsilon d * rho / (10 * (parameters.recollisionCap : ℝ)) ≤
      (initialLinkUpsilon d / 10) * Fintype.card I := by
    by_cases zero : parameters.recollisionCap = 0
    · simp only [zero, Nat.cast_zero, mul_zero, div_zero]
      positivity
    have capPositive : 0 < (parameters.recollisionCap : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero zero
    have realBound : rho ≤ (parameters.recollisionCap : ℝ) * Fintype.card I := by
      change (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ) ≤ _
      exact_mod_cast rhoBound
    have count : rho / (parameters.recollisionCap : ℝ) ≤ Fintype.card I :=
      (div_le_iff₀ capPositive).mpr (by simpa only [mul_comm] using realBound)
    calc
      _ = (initialLinkUpsilon d / 10) * (rho / (parameters.recollisionCap : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left count (by positivity)
  have small : epsilon ≤ 1 := smallLog.trans
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  have epsilonProduct : (epsilon ^ (initialLinkUpsilon d / 10)) ^ Fintype.card I ≤
      epsilon ^ (initialLinkUpsilon d * rho / (10 * (parameters.recollisionCap : ℝ))) := by
    rw [← Real.rpow_mul_natCast positive.le]
    exact Real.rpow_le_rpow_of_exponent_ge positive small exponent
  calc
    _ ≤ ∏ _i : I, ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d / 10)) :=
      Finset.prod_le_prod' (fun i _ => (gains i).2.2.trans (ENNReal.ofReal_le_ofReal localBound))
    _ = ENNReal.ofReal ((epsilon ^ (initialLinkUpsilon d / 10)) ^ Fintype.card I) := by
      rw [← ENNReal.ofReal_prod_of_nonneg
        (fun _ _ => Real.rpow_nonneg positive.le _), Finset.prod_const, Finset.card_univ]
    _ ≤ _ := ENNReal.ofReal_le_ofReal epsilonProduct

end
end Boltzmann.Molecule.Section14PhysicalNativeGainLogAbsorption
