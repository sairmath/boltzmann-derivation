module

public import Boltzmann.Estimates.Section14SelectedGainFamily
public import Boltzmann.Estimates.Section14PhysicalTerminalGainCount

/-!
# Actual native gain integrals pay the original recollision exponent

For the same physical Choice 2 tally, choose one distinct native terminal
and its independently constructed kernel for every original cyclic cluster.
Their actual normalized absolute fiber integrals for the SAME q have the
paper epsilon exponent with the ORIGINAL rho/(10 Gamma). The selected
kernels are chosen before q and retain their joint source and every-boundary
readback laws. No product of fiber integrals is identified with an ancestor
integral here. That source composition is a separate remaining obligation.
Consumer: the reserved gain product in (14.28), P6.1 and Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition ActualTerminalLocalLaws
open Section14TerminalTest
open scoped ENNReal BigOperators
noncomputable section

/-- The actual reserved native fiber integrals have the original physical
recollision exponent, with no assumed local or whole integral estimate. -/
theorem physical_choice_two_native_gain_product
    {parameters : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative parameters M)
    (hasAtom : Nonempty M.data.incidence.Atom) :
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
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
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
          ∀ (Cx Cv : ℝ)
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
                  (10 * (parameters.recollisionCap : ℝ))) *
                  |Real.log epsilon| ^ ((((d : ℝ) + 1) * max 0 Cv + 4) * Fintype.card I)) := by
  intro data wf I n blocks T start record shapes index first second notSame pairs original tree rho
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
  intro d dimension epsilon positive
  obtain ⟨presentations, source, law⟩ := factory d dimension epsilon positive
  refine ⟨presentations, source, fun i => ⟨(law i).1, (law i).2.1, (law i).2.2.1⟩, ?_⟩
  intro tau smallLog smallNear smallFar Cx Cv centers q measurableQ bounded support contacts cases fixed inputs
  have gains (i : I) := (law i).2.2.2 tau smallLog smallNear (smallFar i)
    Cx Cv (centers i) q measurableQ bounded (support i) contacts (cases i) fixed inputs
  refine ⟨fun i => (gains i).1, ?_⟩
  have small : epsilon ≤ 1 := smallLog.trans (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  have epsilonProduct := counted.2.2.2 d dimension epsilon positive small
  rw [Finset.prod_const, cardinal] at epsilonProduct
  let E : ℝ := ((d : ℝ) + 1) * max 0 Cv + 4
  have nonnegative : 0 ≤ epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ E :=
    mul_nonneg (Real.rpow_nonneg positive.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ ∏ _i : I, ENNReal.ofReal (epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ E) :=
      Finset.prod_le_prod' (fun i _ => (gains i).2.2)
    _ = ENNReal.ofReal ((epsilon ^ initialLinkUpsilon d) ^ Fintype.card I *
        |Real.log epsilon| ^ (E * Fintype.card I)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => nonnegative), Finset.prod_const, Finset.card_univ, mul_pow,
        ← Real.rpow_mul_natCast (abs_nonneg _) E]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right epsilonProduct (Real.rpow_nonneg (abs_nonneg _) _))

end
end Boltzmann.Molecule.Section14ClusterPieces
