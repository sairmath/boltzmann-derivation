module

public import Boltzmann.Estimates.Definition93OriginalAllBottomSignedReorientation
public import Boltzmann.Estimates.Definition93OriginalOpposedOCSignedReorientation
public import Boltzmann.Estimates.Definition93OriginalThirtyThreeCommonThreshold
public import Boltzmann.Estimates.OrientedOriginalSignedRadonNikodymEitherGain
public import Boltzmann.Estimates.OriginalTwoTopSignedRadonNikodymGain
public import Boltzmann.Estimates.OriginalTwoTopSerialSignedRadonNikodymGain
public import Boltzmann.Estimates.OriginalTwoTopOSignedRadonNikodymGain
public import Boltzmann.Estimates.IncomingOMixedSignedRadonNikodymGain
public import Boltzmann.Estimates.Definition93IncomingOMixedOSignedReorientation
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAOrientation

/-!
# Finite dispatch for an anchored original {33A} boundary



Locked arXiv:2408.07818v3, Definition7.3(4), printed64--65;
Definition8.11 and Figure15, printed71; and the complete Proposition9.3(1)
proof, printed78--79. The supplied genuine branch presentation anchors
the first original fixed port at slot0 and the second at slot1, retaining
their original sides. The bond is bottom at F and top at G.

The four fixed-side cases dispatch to the existing original signed RN
estimates. Bond/fixed disjointness derives the same-side slot restrictions;
actual regularity derives the O restrictions. The actual whole {33A}
predicate excludes the opposed C/C case through its original auxiliary
cut, without identifying an O cut port with its original bond port.

Every branch uses the SAME original scheduled joint measure, Q, signed
clocks, fixed carrier, native boundary volume and epsilon factor. The
common positive threshold is independent of upsilon, Cstar, Q and B.
Only a scalar logarithmic comparison enlarges p+2 to the common p+3.
There is no new analytic estimate, source-identity or L1 premise, fixed
flag retagging, global reversal, every-physical-fiber claim or ambient
essential-input restriction. The explicit anchored geometry is not yet
eliminated from this endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalAnchoredFiniteDispatch

open Classical MeasureTheory
open OriginalThirtyThreeCommonThreshold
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

private theorem top_bond_slot_eq_zero_of_bottom_one_fixed
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (atom : M.Atom) (kind : M.atomKind atom = .O)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixedForm : M.edgeForm (presentation.bottomEdgeAtSlot 1) = .nonemptyEnd .fixed)
    (slot : Fin 2) (bondForm : M.edgeForm (presentation.topEdgeAtSlot slot) = .bond) :
    slot = 0 := by
  let swapped := swapPresentation presentation
  let other : Fin 2 := if slot = 0 then 1 else 0
  have fixedSwapped : M.edgeForm (swapped.bottomEdgeAtSlot 0) = .nonemptyEnd .fixed :=
    fixedForm
  have bondSwapped : M.edgeForm (swapped.topEdgeAtSlot other) = .bond := by
    fin_cases slot <;> exact bondForm
  have otherOne := OriginalRegularOBondSlots.top_bond_slot_eq_one_of_bottom_zero_fixed
    M hpath hacyclic regular atom kind swapped fixedSwapped other bondSwapped
  fin_cases slot
  · rfl
  · change (0 : Fin 2) = 1 at otherOne
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) otherOne)

/-- All anchored original fixed-side/kind/bond-slot cases have the same
native ALL-fixed signed RN bound, under one threshold chosen before the
test and its exponents. All geometric restrictions are derived from the
displayed original geometry, actual regularity and actual whole {33A}. -/
theorem measurable_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSide secondSide : Side) (firstSlot secondSlot : Fin 2)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
          else (presentations F).topEdgeAtSlot 0) ∨
        edge = (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
          else (presentations G).topEdgeAtSlot 1))
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall : epsilon ≤ commonThreshold d data.layers.bounds.ellHi (tau.1 : ℝ))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ state, Q state ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(state.1 (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
                  else (presentations F).topEdgeAtSlot 0)).1 -
              (state.1 (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
                  else (presentations G).topEdgeAtSlot 1)).1‖
            ‖(state.1 (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
                  else (presentations F).topEdgeAtSlot 0)).2 -
              (state.1 (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
                  else (presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) :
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
    Measurable RQ ∧ eLpNorm RQ ∞ boundaryVolume ≤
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
  refine ⟨measurableRQ, ?_⟩
  obtain ⟨smallO, smallC, smallTopO, _⟩ :=
    bounds_of_le_commonThreshold d data.layers.bounds.ellHi (tau.1 : ℝ) he hsmall
  have upgrade : ENNReal.ofReal (B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) ≤
      ENNReal.ofReal (B * epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) :=
    ENNReal.ofReal_le_ofReal
      (bounded_log_power_two_le_three d data.layers.bounds.ellHi (tau.1 : ℝ)
        he hsmall upsilon Cstar B hB)
  cases firstSide with
  | bottom =>
      have firstFixed : data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) =
          .nonemptyEnd .fixed :=
        (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inl rfl))
      have firstSlotOne : firstSlot = 1 := by
        fin_cases firstSlot
        · have firstForm : data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) =
              .bond := (congrArg data.incidence.edgeForm firstBond).trans bondForm
          exact False.elim (EdgeForm.noConfusion (firstFixed.symm.trans firstForm))
        · rfl
      have firstBondOne : (presentations F).bottomEdgeAtSlot 1 = bond := by
        simpa only [firstSlotOne] using firstBond
      cases secondSide with
      | bottom =>
          cases secondKind : data.incidence.atomKind G with
          | C =>
              have gain :=
                OriginalAllBottomSignedReorientation.measurable_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_C_log
                  data wellFormed F G different exhaustive presentations secondSlot bond bondForm
                  uniqueBond firstBondOne secondBond fixed_shape noEmpty schedule secondKind hd2
                  he tau smallC upsilon hupsilon Cstar Q hQ B hB bound support paperCases
              exact gain.2
          | O =>
              have gain :=
                OriginalAllBottomSignedReorientation.measurable_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_O_log
                  data wellFormed regular F G different exhaustive presentations secondSlot bond
                  bondForm uniqueBond firstBondOne secondBond fixed_shape noEmpty schedule
                  secondKind hd2 he tau smallO upsilon hupsilon Cstar Q hQ B hB bound support paperCases
              exact gain.2.trans upgrade
      | top =>
          have secondFixed : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inr rfl))
          have secondSlotZero : secondSlot = 0 := by
            fin_cases secondSlot
            · rfl
            · have secondForm : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
                  .bond := (congrArg data.incidence.edgeForm secondBond).trans bondForm
              exact False.elim (EdgeForm.noConfusion (secondFixed.symm.trans secondForm))
          have secondBondZero : (presentations G).topEdgeAtSlot 0 = bond := by
            simpa only [secondSlotZero] using secondBond
          have gain :=
            OrientedOriginalSignedRadonNikodymEitherGain.measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
              data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
              firstBondOne secondBondZero fixed_shape noEmpty schedule hd2 he tau smallO
              upsilon hupsilon Cstar Q hQ B hB bound support paperCases
          exact gain.2.2.trans upgrade
  | top =>
      have firstFixed : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
          .nonemptyEnd .fixed :=
        (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inl rfl))
      have firstBondOneOfO (kind : data.incidence.atomKind F = .O) :
          (presentations F).bottomEdgeAtSlot 1 = bond := by
        have slotOne := OriginalRegularOBondSlots.bottom_bond_slot_eq_one_of_top_zero_fixed
          data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
          F kind (presentations F) firstFixed firstSlot (by rw [firstBond]; exact bondForm)
        simpa only [slotOne] using firstBond
      cases secondSide with
      | bottom =>
          have secondFixed : data.incidence.edgeForm ((presentations G).bottomEdgeAtSlot 1) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inr rfl))
          have firstPort := (data.incidence.mem_topPortsAt F (presentations F).topFirst).mp
            (presentations F).topFirst_mem
          have secondPort := (data.incidence.mem_bottomPortsAt G (presentations G).bottomSecond).mp
            (presentations G).bottomSecond_mem
          have opposed := OriginalThirtyThreeAOrientation.one_atom_is_O_of_opposed_fixed_ports
            data.incidence wellFormed.linePathWellFormed regular shape F G different
            (presentations F).topFirst (presentations G).bottomSecond firstPort.1 secondPort.1
            firstFixed secondFixed firstPort.2 secondPort.2 bond
            (by rw [← firstBond]; exact (presentations F).bottomEdgeAtSlot_incidence firstSlot)
            (by rw [← secondBond]; exact (presentations G).topEdgeAtSlot_incidence secondSlot)
          have secondBondZeroOfO (kind : data.incidence.atomKind G = .O) :
              (presentations G).topEdgeAtSlot 0 = bond := by
            have slotZero := top_bond_slot_eq_zero_of_bottom_one_fixed data.incidence
              wellFormed.linePathWellFormed wellFormed.parentAcyclic regular G kind
              (presentations G) secondFixed secondSlot (by rw [secondBond]; exact bondForm)
            simpa only [slotZero] using secondBond
          cases firstKind : data.incidence.atomKind F with
          | C =>
              have secondKind : data.incidence.atomKind G = .O :=
                opposed.resolve_left (by rw [firstKind]; decide)
              have gain :=
                IncomingOMixedSignedRadonNikodymGain.measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
                  data wellFormed F G different exhaustive presentations firstSlot bond bondForm
                  uniqueBond firstBond (secondBondZeroOfO secondKind) fixed_shape noEmpty schedule
                  firstKind secondKind hd2 he tau smallC upsilon hupsilon Cstar Q hQ B hB
                  bound support paperCases
              exact gain.2.2
          | O =>
              cases secondKind : data.incidence.atomKind G with
              | C =>
                  have gain :=
                    OriginalOpposedOCSignedReorientation.measurable_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
                      data wellFormed regular F G different exhaustive presentations firstSlot
                      secondSlot bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
                      schedule firstKind secondKind hd2 he tau smallC upsilon hupsilon Cstar Q hQ
                      B hB bound support paperCases
                  exact gain.2
              | O =>
                  have gain :=
                    IncomingOMixedOSignedReorientation.measurable_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
                      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
                      (firstBondOneOfO firstKind) (secondBondZeroOfO secondKind) fixed_shape noEmpty
                      schedule firstKind secondKind hd2 he tau smallO upsilon hupsilon Cstar Q hQ
                      B hB bound support paperCases
                  exact gain.2.trans upgrade
      | top =>
          have secondFixed : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inr rfl))
          have secondSlotZero : secondSlot = 0 := by
            fin_cases secondSlot
            · rfl
            · have secondForm : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
                  .bond := (congrArg data.incidence.edgeForm secondBond).trans bondForm
              exact False.elim (EdgeForm.noConfusion (secondFixed.symm.trans secondForm))
          have secondBondZero : (presentations G).topEdgeAtSlot 0 = bond := by
            simpa only [secondSlotZero] using secondBond
          cases firstKind : data.incidence.atomKind F with
          | C =>
              fin_cases firstSlot
              · have gain :=
                  OriginalTwoTopSerialSignedRadonNikodymGain.measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
                    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
                    firstBond secondBondZero fixed_shape noEmpty schedule firstKind hd2 he tau
                    smallC upsilon hupsilon Cstar Q hQ B hB bound support paperCases
                exact gain.2.2
              · have gain :=
                  OriginalTwoTopSignedRadonNikodymGain.measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
                    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
                    firstBond secondBondZero fixed_shape noEmpty schedule firstKind hd2 he tau
                    smallC upsilon hupsilon Cstar Q hQ B hB bound support paperCases
                exact gain.2.2
          | O =>
              have gain :=
                OriginalTwoTopOSignedRadonNikodymGain.measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
                  data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
                  (firstBondOneOfO firstKind) secondBondZero fixed_shape noEmpty schedule firstKind
                  hd2 he tau smallTopO upsilon hupsilon Cstar Q hQ B hB bound support paperCases
              exact gain.2.2.trans upgrade

end

end Boltzmann.Molecule.OriginalAnchoredFiniteDispatch
