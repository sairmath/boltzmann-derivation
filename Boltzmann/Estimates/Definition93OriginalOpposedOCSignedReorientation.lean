module

public import Boltzmann.Estimates.Definition93OutgoingOMixedCSignedRadonNikodymGain
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Boltzmann.Molecule.Definition93OriginalRegularOBondSlots

/-!
# Original opposed O/C signed RN gain by presentation choice



Locked arXiv:2408.07818v3, Definition 7.3 and Remarks 7.4/7.7,
printed pages64--67; Definition8.2/8.11, printed68/71--72; and the
complete Proposition9.3(1) proof, printed78--79.

Keep the original fixed labels F.top0/G.bottom1, with F=O and G=C.
The original bond joins F.bottom(firstSlot) to G.top(secondSlot).
Regularity forces firstSlot=1; the original C slot remains arbitrary.
Exchanging the two theorem arguments and simultaneously swapping the
two serial branches at each atom gives the proved outgoing mixed-C
geometry. No side, fixed flag, raw coordinate, clock or time domain changes.

Actual scheduled-joint choice independence identifies the two original
weighted marginals exactly. Their signed RN function on native ALL-fixed
volume therefore inherits the unchanged outgoing C threshold, original
epsilon factor and exponent p+3. No equality of conditional kernels at
every fixed tuple is inferred. There is no new source law, physical
Delta claim, ambient-essential-input restriction or analytic estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalOpposedOCSignedReorientation

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomSecond
  bottomSecond := presentation.bottomFirst
  topFirst := presentation.topSecond
  topSecond := presentation.topFirst
  bottomFirst_mem := presentation.bottomSecond_mem
  bottomSecond_mem := presentation.bottomFirst_mem
  topFirst_mem := presentation.topSecond_mem
  topSecond_mem := presentation.topFirst_mem
  bottomFirst_ne_second := Ne.symm presentation.bottomFirst_ne_second
  topFirst_ne_second := Ne.symm presentation.topFirst_ne_second
  first_serial := presentation.second_serial
  second_serial := presentation.first_serial
  bottom_exhaustive port member := (presentation.bottom_exhaustive port member).symm
  top_exhaustive port member := (presentation.top_exhaustive port member).symm

/-- The original opposed O/C signed RN function is measurable and has
the native ALL-fixed output bound of the outgoing presentation of the
SAME original joint law, for either original C bond slot. -/
theorem measurable_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSlot secondSlot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hC : data.incidence.atomKind G = .C)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
      let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
      let K_C : ℝ :=
        (2 : ℝ) ^ (d + 1) *
          (D₀ * (tau.1 : ℝ) + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * (tau.1 : ℝ) * q) +
        D₀ * (tau.1 : ℝ) * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
        (3 + T) * (tau.1 : ℝ) * sigma.toReal * (2 : ℝ) ^ d +
        4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      let Ktotal : ℝ := K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 Ktotal)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ originalState, Q originalState ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).topEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).topEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    let originalSource := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun originalFixed => factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
    Measurable RQ ∧
      eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let originalSource := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let boundaryVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
  let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let RQ := fun originalFixed : Boundary => factor *
    ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
      (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
  change Measurable RQ ∧ eLpNorm RQ ∞ boundaryVolume ≤
    ENNReal.ofReal (B * epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3))
  have measurableRQ : Measurable RQ :=
    measurable_const.mul
      ((ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv positiveMarginal boundaryVolume)).sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv negativeMarginal boundaryVolume)))
  let swapped : data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => swapPresentation (presentations atom)
  have reversedExhaustive : ∀ atom : data.incidence.Atom, atom = G ∨ atom = F :=
    fun atom => (exhaustive atom).symm
  have firstFixed : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
      .nonemptyEnd .fixed :=
    (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inl rfl))
  have firstSlotOne :=
    OriginalRegularOBondSlots.bottom_bond_slot_eq_one_of_top_zero_fixed
      data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
      F hO (presentations F) firstFixed firstSlot
      (by rw [firstBond]; exact bondForm)
  let outgoingSlot : Fin 2 := if secondSlot = 0 then 1 else 0
  have outgoingFirst : (swapped G).topEdgeAtSlot outgoingSlot = bond := by
    fin_cases secondSlot
    · change (presentations G).topEdgeAtSlot 0 = bond
      exact secondBond
    · change (presentations G).topEdgeAtSlot 1 = bond
      exact secondBond
  have outgoingSecond : (swapped F).bottomEdgeAtSlot 0 = bond := by
    change (presentations F).bottomEdgeAtSlot 1 = bond
    simpa only [firstSlotOne] using firstBond
  have outgoingFixed : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (swapped G).bottomEdgeAtSlot 0 ∨
        edge = (swapped F).topEdgeAtSlot 1 := by
    intro edge
    change edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations G).bottomEdgeAtSlot 1 ∨
      edge = (presentations F).topEdgeAtSlot 0
    exact (fixed_shape edge).trans or_comm
  have outgoingCases : data.layers.atomLayer G ≠ data.layers.atomLayer F ∨
      ∀ state : Original, Q state ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(state.1 ((swapped G).bottomEdgeAtSlot 0)).1 -
              (state.1 ((swapped F).topEdgeAtSlot 1)).1‖
            ‖(state.1 ((swapped G).bottomEdgeAtSlot 0)).2 -
              (state.1 ((swapped F).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 G - state.2 F|) := by
    rcases paperCases with differentLayers | separated
    · exact Or.inl differentLayers.symm
    · right
      intro state nonzero
      change (epsilon ^ (1 - upsilon) ≤
        max ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).1 -
            (state.1 ((presentations F).topEdgeAtSlot 0)).1‖
          ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).2 -
            (state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ∨
        epsilon ^ upsilon ≤ |state.2 G - state.2 F|)
      rw [norm_sub_rev (state.1 ((presentations G).bottomEdgeAtSlot 1)).1
          (state.1 ((presentations F).topEdgeAtSlot 0)).1,
        norm_sub_rev (state.1 ((presentations G).bottomEdgeAtSlot 1)).2
          (state.1 ((presentations F).topEdgeAtSlot 0)).2,
        abs_sub_comm (state.2 G) (state.2 F)]
      exact separated state nonzero
  have outgoing :=
    OutgoingOMixedCSignedRadonNikodymGain.measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_C_log
      data wellFormed G F different.symm reversedExhaustive swapped outgoingSlot bond bondForm uniqueBond
      outgoingFirst outgoingSecond outgoingFixed noEmpty schedule hC hO hd2 he tau hsmall
      upsilon hupsilon Cstar Q hQ B hB bound support outgoingCases
  have outgoingBound := outgoing.2.2
  let swappedSource := schedule.definition73ScheduledRegularJointMeasure (d := d) swapped epsilon
  have sameSource : swappedSource = originalSource :=
    schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      wellFormed.linePathWellFormed swapped presentations epsilon
  have positiveSame :
      (swappedSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader =
        positiveMarginal :=
    congrArg (fun source : Measure Original =>
      (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader) sameSource
  have negativeSame :
      (swappedSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader =
        negativeMarginal :=
    congrArg (fun source : Measure Original =>
      (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader) sameSource
  change eLpNorm (fun originalFixed : Boundary => factor *
    ((((swappedSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader).rnDeriv
        boundaryVolume originalFixed).toReal -
      (((swappedSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader).rnDeriv
        boundaryVolume originalFixed).toReal)) ∞ boundaryVolume ≤
    ENNReal.ofReal (B * epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) at outgoingBound
  rw [positiveSame, negativeSame] at outgoingBound
  exact ⟨measurableRQ, outgoingBound⟩

end

end Boltzmann.Molecule.OriginalOpposedOCSignedReorientation
