module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalORestBudget
public import Boltzmann.Molecule.ActualSameSideTwoUnitKernel
public import Boltzmann.Molecule.ActualMixedTwoUnitKernel
public import Boltzmann.Molecule.ActualElementaryFixedSideExhaustion

/-!
# CURRENT O-Two joint source and arbitrary retained head budget

The current full well-formed source and its actual co-singleton fixed Two
shape produce the actual O deletion and the SAME native kept kernel. The
fixed-side alternatives are constructed from the Two ports, rather than
supplied as a factory or source law. All original empty edges belong to
the free output by the existing allocation law; the fixed output has no
empty edge internally, without a no-empty premise on the current source.

The full joint test observes both the literal retained free state and the
complete original state. Every input's kernel retains that SAME free
reader, including all phase and signed-clock coordinates. The actual
same-side or mixed factory gives normalized unit mass at most one.

Any measurable retained weight W therefore remains outside the native
fiber. The complete clock/cap test descends through actual recovery and
the exact original/free/fixed epsilon partition gives a CURRENT source
budget with coefficient ONE. No spatial finite-volume assertion, original
source identity input, independent pair source or successful budget input
is introduced. This does not identify an arbitrary tail run with a
co-singleton elimination order or add a 33A nested-reader transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutOutputKernelComposition GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualRecoveredClockCapDescent
open ReviewerP814MixedTwoNativeInsertion
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem two_fixed_iff_endOnSide_of_fixed_ports
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (degree : M.pieceDegree Finset.univ Finset.univ atom = 2)
    (side : Side)
    (sameSide : ∀ port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom,
      M.portSide port = side)
    (edge : M.Edge) :
    edge ∈ M.fixedEndEdges ↔ M.IsEndOnSide side edge := by
  classical
  have whole (port : M.Port) :
      port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        M.portAtom port = atom ∧ M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
    rw [M.mem_fixedPiecePortsAt,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom
    Finset.univ Finset.univ atom
  have fixedCard : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 2 := by
    omega
  have sideCard : (M.portsAtAtomOnSide atom side).card = 2 := by
    cases side with
    | top => exact M.card_topPortsAt top atom
    | bottom => exact M.card_bottomPortsAt bottom atom
  have exactPorts : M.fixedPiecePortsAt Finset.univ Finset.univ atom =
      M.portsAtAtomOnSide atom side := by
    apply Finset.eq_of_subset_of_card_le
    · intro port member
      exact (M.mem_portsAtAtomOnSide atom side port).mpr
        ⟨((whole port).mp member).1, sameSide port member⟩
    · omega
  constructor
  · intro fixed
    have form := (M.mem_fixedEndEdges edge).mp fixed
    have arity := hpath.nonemptyEndArity edge .fixed form
    obtain ⟨port, member⟩ := Finset.card_pos.mp
      (by omega : 0 < (M.portsOfEdge edge).card)
    have edgeRead := (M.mem_portsOfEdge edge port).mp member
    have portFixed : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom :=
      (whole port).mpr ⟨onlyAtom _, by rw [edgeRead]; exact form⟩
    exact (M.isEndOnSide_iff side edge).mpr
      ⟨(M.mem_endEdges edge).mpr (Or.inr (Or.inl form)),
        Or.inr ⟨port, member, sameSide port portFixed⟩⟩
  · intro onSide
    rcases (M.isEndOnSide_iff side edge).mp onSide with
      ⟨_, empty | ⟨port, member, portSide⟩⟩
    · exact False.elim (noEmpty edge empty)
    · have portFixed : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
        rw [exactPorts]
        exact (M.mem_portsAtAtomOnSide atom side port).mpr ⟨onlyAtom _, portSide⟩
      have form := ((whole port).mp portFixed).2
      have edgeRead := (M.mem_portsOfEdge edge port).mp member
      rw [edgeRead] at form
      exact (M.mem_fixedEndEdges edge).mpr form


private theorem two_measurable_clock_cap_unit (data : MoleculeData) (d : ℕ)
    (tau : PositiveLayerWidth) (L : ℝ) :
    Measurable (q1217ActualClockCapUnit data d tau L) := by
  apply measurable_const.indicator
  apply MeasurableSet.inter
  · exact (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  · change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d
      data.incidence | ∀ edge, ‖(state.1 edge).2‖ ≤ L}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun edge => measurableSet_le
      (((measurable_pi_apply edge).comp measurable_fst).snd.norm) measurable_const

private theorem two_clock_cap_reader_absorption
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) {d : ℕ} (tau : PositiveLayerWidth) (L : ℝ)
    (original : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    q1217ActualClockCapUnit source d tau L original =
      q1217ActualClockCapUnit
          (generalCutOutputData source wf (Finset.univ.erase site) true) d tau L
          (freeReader source wf (Finset.univ.erase site) d original) *
        q1217ActualClockCapUnit source d tau L original := by
  let S : Finset source.incidence.Atom := Finset.univ.erase site
  let pair := generalCutJointOutputState source wf S
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S original)
  have recovered : recoverOriginalCutPair source wf S d pair = original :=
    recoverOriginalCutPair_read source wf S d original
  have inherited := recovered_clock_cap_indicator_eq_free_mul source wf S full tau L
    pair.1 pair.2
  rw [recovered] at inherited
  exact inherited


private theorem actual_two_fixed_sides
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsTwo
      Finset.univ Finset.univ) :
    let fixed := generalCutOutputData source wf (Finset.univ.erase site) false
    ((∀ edge : fixed.incidence.Edge,
        edge ∈ fixed.incidence.fixedEndEdges ↔ fixed.incidence.IsBottomEnd edge) ∨
      (∀ edge : fixed.incidence.Edge,
        edge ∈ fixed.incidence.fixedEndEdges ↔ fixed.incidence.IsTopEnd edge)) ∨
    ∃ upper lower : fixed.incidence.Port,
      fixed.incidence.portSide upper = .top ∧ fixed.incidence.portSide lower = .bottom ∧
      fixed.incidence.edgeForm (fixed.incidence.portEdge upper) = .nonemptyEnd .fixed ∧
      fixed.incidence.edgeForm (fixed.incidence.portEdge lower) = .nonemptyEnd .fixed := by
  intro fixed
  let fixedWf := generalCutOutputData_wellFormed source wf (Finset.univ.erase site) false
  obtain ⟨atom, wholeAtoms, two⟩ := shape
  have onlyAtom (other : fixed.incidence.Atom) : other = atom :=
    Finset.mem_singleton.mp (wholeAtoms ▸ Finset.mem_univ other)
  have noEmpty : ∀ edge : fixed.incidence.Edge, fixed.incidence.edgeForm edge ≠ .emptyEnd :=
    fixed_output_no_empty source wf (Finset.univ.erase site)
  by_cases allBottom : ∀ port ∈ fixed.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom,
      fixed.incidence.portSide port = .bottom
  · exact Or.inl (Or.inl fun edge => two_fixed_iff_endOnSide_of_fixed_ports fixed.incidence
      fixedWf.linePathWellFormed fixedWf.atomsHaveTwoTopPorts fixedWf.atomsHaveTwoBottomPorts
      atom onlyAtom noEmpty two.1 .bottom allBottom edge)
  by_cases allTop : ∀ port ∈ fixed.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom,
      fixed.incidence.portSide port = .top
  · exact Or.inl (Or.inr fun edge => two_fixed_iff_endOnSide_of_fixed_ports fixed.incidence
      fixedWf.linePathWellFormed fixedWf.atomsHaveTwoTopPorts fixedWf.atomsHaveTwoBottomPorts
      atom onlyAtom noEmpty two.1 .top allTop edge)
  push Not at allBottom allTop
  obtain ⟨upper, upperMem, upperNotBottom⟩ := allBottom
  obtain ⟨lower, lowerMem, lowerNotTop⟩ := allTop
  have upperSide : fixed.incidence.portSide upper = .top := by
    cases side : fixed.incidence.portSide upper with
    | top => rfl
    | bottom => exact False.elim (upperNotBottom side)
  have lowerSide : fixed.incidence.portSide lower = .bottom := by
    cases side : fixed.incidence.portSide lower with
    | bottom => rfl
    | top => exact False.elim (lowerNotTop side)
  have whole (port : fixed.incidence.Port) :
      port ∈ fixed.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        fixed.incidence.portAtom port = atom ∧
          fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed := by
    rw [fixed.incidence.mem_fixedPiecePortsAt,
      fixed.incidence.piecePortForm_of_inside (fixed.incidence.segmentIntact_univ _)
        (fixed.incidence.segmentIntact_univ _)]
  exact Or.inr ⟨upper, lower, upperSide, lowerSide,
    ((whole upper).mp upperMem).2, ((whole lower).mp lowerMem).2⟩

private theorem actual_o_two_joint_of_deletion
    {source target : MoleculeData} (deletion : ODeletion source target)
    (full : source.IsFull)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ) :
    let free := generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true
    let freeWf := generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true
    ∃ K : Kernel (Definition73AllEdgeRealAssociatedVariables d free.incidence)
        (Definition73AllEdgeRealAssociatedVariables d source.incidence),
      IsSFiniteKernel K ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d free.incidence,
        ∀ᵐ original ∂K state,
          freeReader source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d
            original = state) ∧
      (∀ F : Definition73AllEdgeRealAssociatedVariables d free.incidence ×
          Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
        Measurable F →
        (∫⁻ original, F (freeReader source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d original, original)
          ∂actualSource source deletion.sourceWellFormed d epsilon) =
        ∫⁻ state, ∫⁻ original, F (state, original) ∂K state
          ∂actualSource free freeWf d epsilon) ∧
      ∀ state : Definition73AllEdgeRealAssociatedVariables d free.incidence,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData source deletion.sourceWellFormed
              (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          (∫⁻ _original, (1 : ℝ≥0∞) ∂K state) ≤ 1 := by
  intro free freeWf
  rcases actual_two_fixed_sides source deletion.sourceWellFormed deletion.site.atom shape with
    sameSide | ⟨upper, lower, upperSide, lowerSide, upperFixed, lowerFixed⟩
  · let K := sameSideStepKernel deletion full shape sameSide d epsilon
    refine ⟨K, inferInstance, ?_, ?_, ?_⟩
    · exact ae_sameSideStepKernel_freeReader deletion full d epsilon shape sameSide
    · intro F measurableF
      exact lintegral_sameSideStep_joint_readback deletion full d epsilon shape sameSide F measurableF
    · exact ActualSameSideTwoUnitKernel.sameSideStepKernel_unit_bound
        deletion full shape sameSide d epsilon
  · let K := mixedStepKernel deletion full shape upper lower
      upperSide lowerSide upperFixed lowerFixed d epsilon
    refine ⟨K, inferInstance, ?_, ?_, ?_⟩
    · exact ae_mixedStepKernel_freeReader deletion full d epsilon shape
        upper lower upperSide lowerSide upperFixed lowerFixed
    · intro F measurableF
      exact lintegral_mixedStep_joint_readback deletion full d epsilon shape
        upper lower upperSide lowerSide upperFixed lowerFixed F measurableF
    · exact ActualMixedTwoUnitKernel.mixedStepKernel_unit_bound deletion full shape
        upper lower upperSide lowerSide upperFixed lowerFixed d epsilon

/-- Construct the actual O surgery and its SAME current/free native
kernel. Arbitrary joint tests keep complete free and original variables,
and normalized unit mass is produced at every free input. -/
theorem q1217_actual_normal_o_two_current_joint_source
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .O)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    (d : ℕ) (epsilon : ℝ) :
    let free := generalCutOutputData source wf (Finset.univ.erase site) true
    let freeWf := generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true
    ∃ K : Kernel (Definition73AllEdgeRealAssociatedVariables d free.incidence)
        (Definition73AllEdgeRealAssociatedVariables d source.incidence),
      IsSFiniteKernel K ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d free.incidence,
        ∀ᵐ original ∂K state, freeReader source wf (Finset.univ.erase site) d original = state) ∧
      (∀ F : Definition73AllEdgeRealAssociatedVariables d free.incidence ×
          Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
        Measurable F →
        (∫⁻ original, F (freeReader source wf (Finset.univ.erase site) d original, original)
          ∂actualSource source wf d epsilon) =
        ∫⁻ state, ∫⁻ original, F (state, original) ∂K state
          ∂actualSource free freeWf d epsilon) ∧
      ∀ state : Definition73AllEdgeRealAssociatedVariables d free.incidence,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData source wf (Finset.univ.erase site) false).incidence epsilon) *
          (∫⁻ _original, (1 : ℝ≥0∞) ∂K state) ≤ 1 := by
  let selected : source.incidence.OAtom := ⟨site, kind⟩
  let surgerySite := oDeletionSiteOfOAtom source wf selected
  let result := canonicalODeletionAtSiteResult source surgerySite wf
    (oDeletionSiteOfOAtom_spliceAdmissible_of_full source wf full selected)
  have siteRead : result.deletion.site.atom = site := by
    rw [result.deletion_site]
    rfl
  have producer := actual_o_two_joint_of_deletion result.deletion full
  rw [siteRead] at producer
  exact producer shape d epsilon

private theorem two_clock_cap_unit_le_one (data : MoleculeData) (d : ℕ)
    (tau : PositiveLayerWidth) (L : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    q1217ActualClockCapUnit data d tau L state ≤ 1 := by
  unfold q1217ActualClockCapUnit
  by_cases member : state ∈ {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
  · simpa only [Set.indicator_of_mem member] using (le_refl (1 : ℝ≥0∞))
  · simpa only [Set.indicator_of_notMem member] using (show (0 : ℝ≥0∞) ≤ 1 from zero_le)

/-- A CURRENT O-Two removes its own fixed epsilon factor with coefficient
ONE while retaining an arbitrary measurable weight of the SAME actual
free state and its complete inherited signed-clock/velocity-cap support. -/
theorem q1217_actual_normal_o_two_current_retained_head_budget
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .O)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ)
    (W : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ original, W (freeReader source wf (Finset.univ.erase site) d original) *
        q1217ActualClockCapUnit source d tau L original
        ∂actualSource source wf d epsilon) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData source wf (Finset.univ.erase site) true).incidence epsilon) *
        (∫⁻ state, W state * q1217ActualClockCapUnit
          (generalCutOutputData source wf (Finset.univ.erase site) true) d tau L state
          ∂actualSource (generalCutOutputData source wf (Finset.univ.erase site) true)
            (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true) d epsilon) := by
  let free := generalCutOutputData source wf (Finset.univ.erase site) true
  let freeWf := generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true
  obtain ⟨K, finite, _readback, joint, unit⟩ :=
    q1217_actual_normal_o_two_current_joint_source source wf site full kind shape d epsilon
  letI : IsSFiniteKernel K := finite
  let U := q1217ActualClockCapUnit source d tau L
  let V := fun state : Definition73AllEdgeRealAssociatedVariables d free.incidence =>
    W state * q1217ActualClockCapUnit free d tau L state
  let mass := fun state : Definition73AllEdgeRealAssociatedVariables d free.incidence =>
    ∫⁻ original, U original ∂K state
  let freeFactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d free.incidence epsilon)
  let fixedFactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d
    (generalCutOutputData source wf (Finset.univ.erase site) false).incidence epsilon)
  have measurableU : Measurable U := two_measurable_clock_cap_unit source d tau L
  have measurableV : Measurable V := measurableW.mul (two_measurable_clock_cap_unit free d tau L)
  have measurableMass : Measurable mass := measurableU.lintegral_kernel
  have observed := joint (fun pair => V pair.1 * U pair.2)
    ((measurableV.comp measurable_fst).mul (measurableU.comp measurable_snd))
  have law :
      (∫⁻ original, W (freeReader source wf (Finset.univ.erase site) d original) * U original
        ∂actualSource source wf d epsilon) =
      ∫⁻ state, V state * mass state ∂actualSource free freeWf d epsilon := by
    calc
      _ = ∫⁻ original, V (freeReader source wf (Finset.univ.erase site) d original) * U original
          ∂actualSource source wf d epsilon := by
        apply lintegral_congr
        intro original
        dsimp only [V, U]
        rw [mul_assoc, ← two_clock_cap_reader_absorption source wf site full tau L original]
      _ = ∫⁻ state, ∫⁻ original, V state * U original ∂K state
          ∂actualSource free freeWf d epsilon := observed
      _ = _ := by
        apply lintegral_congr
        intro state
        exact lintegral_const_mul (V state) measurableU
  have kernelBound (state : Definition73AllEdgeRealAssociatedVariables d free.incidence) :
      fixedFactor * mass state ≤ 1 := by
    have bound : mass state ≤ ∫⁻ _original, (1 : ℝ≥0∞) ∂K state :=
      lintegral_mono fun original => two_clock_cap_unit_le_one source d tau L original
    exact (mul_le_mul_right bound fixedFactor).trans (unit state)
  have fixedBudget : fixedFactor *
      (∫⁻ original, W (freeReader source wf (Finset.univ.erase site) d original) * U original
        ∂actualSource source wf d epsilon) ≤
      ∫⁻ state, V state ∂actualSource free freeWf d epsilon := by
    rw [law]
    calc
      _ = ∫⁻ state, fixedFactor * (V state * mass state)
          ∂actualSource free freeWf d epsilon :=
        (lintegral_const_mul fixedFactor (measurableV.mul measurableMass)).symm
      _ ≤ ∫⁻ state, V state ∂actualSource free freeWf d epsilon := by
        apply lintegral_mono
        intro state
        calc
          fixedFactor * (V state * mass state) = V state * (fixedFactor * mass state) := by ac_rfl
          _ ≤ V state * 1 := mul_le_mul_right (kernelBound state) (V state)
          _ = V state := mul_one _
  have partition : ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) =
      freeFactor * fixedFactor := by
    rw [← generalCutOutput_associatedEpsilonFactor_mul source wf
      (Finset.univ.erase site) d positive.ne']
    exact ENNReal.ofReal_mul (zpow_nonneg positive.le _)
  rw [partition, mul_assoc]
  exact mul_le_mul_right fixedBudget freeFactor

end
end Boltzmann.HardSphere
