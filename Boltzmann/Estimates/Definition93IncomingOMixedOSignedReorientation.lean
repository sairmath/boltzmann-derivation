module

public import Boltzmann.Estimates.Definition93OutgoingOMixedOSignedRadonNikodymGain
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Original incoming mixed O/O signed RN gain by presentation choice



Locked arXiv:2408.07818v3, Definition 7.3 and Remarks 7.4/7.7,
printed pages 64--67; Definition 8.11, printed 71--72; and the complete
Proposition 9.3(1) proof, printed 78--79.

The original fixed labels are F.top0/G.bottom1 and the bond is
F.bottom1=G.top0. Both atoms are O. Exchanging the names of the two
theorem arguments and simultaneously swapping each atom's two serial
branches gives the already proved outgoing mixed-O geometry. This does
not change the incidence, fixed flags, original Q, signed clocks or D.

Actual scheduled-joint choice independence identifies the two ORIGINAL
weighted marginals exactly. Their native ALL-fixed RN function therefore
inherits the existing outgoing O bound, with its unchanged threshold,
original epsilon factor and exponent p+2. The argument never equates the
two differently constructed conditional sources at every fixed tuple.
No new angular formula, source law, physical Delta identity, ambient-AE
input restriction or exhaustive 33A orientation theorem is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedOSignedReorientation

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

/-- The literal incoming mixed O/O original signed RN function has the
native output bound of the outgoing presentation of the SAME joint law. -/
theorem measurable_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hOG : data.incidence.atomKind G = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktotal : ℝ := Kbox +
        (HardSphere.collisionSphereMeasure d Set.univ).toReal * (2 : ℝ) ^ (d + 1)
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
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) := by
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
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2))
  have measurableRQ : Measurable RQ :=
    measurable_const.mul
      ((ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv positiveMarginal boundaryVolume)).sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv negativeMarginal boundaryVolume)))
  let swapped : data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => swapPresentation (presentations atom)
  have reversedExhaustive : ∀ atom : data.incidence.Atom, atom = G ∨ atom = F :=
    fun atom => (exhaustive atom).symm
  have outgoingFirst : (swapped G).topEdgeAtSlot 1 = bond := by
    change (presentations G).topEdgeAtSlot 0 = bond
    exact secondBond
  have outgoingSecond : (swapped F).bottomEdgeAtSlot 0 = bond := by
    change (presentations F).bottomEdgeAtSlot 1 = bond
    exact firstBond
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
    OutgoingOMixedOSignedRadonNikodymGain.measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
      data wellFormed G F different.symm reversedExhaustive swapped bond bondForm uniqueBond
      outgoingFirst outgoingSecond outgoingFixed noEmpty schedule hOG hO hd2 he tau hsmall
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
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) at outgoingBound
  rw [positiveSame, negativeSame] at outgoingBound
  exact ⟨measurableRQ, outgoingBound⟩

end

end Boltzmann.Molecule.IncomingOMixedOSignedReorientation
