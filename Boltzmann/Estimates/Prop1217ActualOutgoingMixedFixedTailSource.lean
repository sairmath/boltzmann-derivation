module

public import Boltzmann.Estimates.Prop1217ActualOutgoingMixedFixedTailBoundary
public import Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Native source for the actual outgoing mixed O fixed tail

The literal actual fixed output, with bottom0/top1 fixed, supplies an
explicit native ALL-fixed kernel before tests. Its input is the same pair
of fixed phases, in original bottom order. The original raw O kernel at
the actual bottom seed gives its EVERY-input formula. The native entire
fixed/state joint law is proved using presentation invariance, without
changing fixed flags. This prepares the actual same-free anchored source
composition; it does not itself assert that composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualFullOneAtomSource ActualOneAtomMixedOFixedEvaluation
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open OrientedTwoAtomCutCarriers
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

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

private theorem reversed_mixed_source
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hp : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (bottomShape : ∀ edge, M.IsBottomEnd edge ↔
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixedShape : ∀ edge, edge ∈ M.fixedEndEdges ↔
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (p (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (kind : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (epsilon : ℝ) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let pair := fun fixed : Definition73FixedPhaseConfiguration d M =>
      (fixed ⟨(p atom).bottomEdgeAtSlot 0, (fixedShape _).mpr (Or.inl rfl)⟩,
        fixed ⟨(p atom).topEdgeAtSlot 1, (fixedShape _).mpr (Or.inr rfl)⟩)
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d M)
        (Definition73AllEdgeRealAssociatedVariables d M),
      IsSFiniteKernel K ∧
      (∀ fixed, K fixed = (p atom).definition73RawAtomStateKernel epsilon
        (definition73BottomSeed ((bottomPairChart d hp (p atom) bottomShape).symm (pair fixed)))) ∧
      ∀ T : Definition73FixedPhaseConfiguration d M ×
          Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d M state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume := by
  intro atom pair
  let q : M.Definition73AtomBranchPresentationFamily := fun atom => swapPresentation (p atom)
  have qb : ∀ edge, M.IsBottomEnd edge ↔
      edge = (q atom).bottomEdgeAtSlot 0 ∨ edge = (q atom).bottomEdgeAtSlot 1 := by
    intro edge
    exact (bottomShape edge).trans or_comm
  have qf : ∀ edge, edge ∈ M.fixedEndEdges ↔
      edge = (q atom).topEdgeAtSlot 0 ∨ edge = (q atom).bottomEdgeAtSlot 1 := by
    intro edge
    exact (fixedShape edge).trans or_comm
  let K := mixedFixedKernel (d := d) schedule hp q one qb qf epsilon
  letI := (q atom).isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
  have finite : IsSFiniteKernel K := by dsimp only [K, mixedFixedKernel]; infer_instance
  refine ⟨K, finite, ?_, ?_⟩
  · intro fixed
    let originalChart := bottomPairChart d hp (p atom) bottomShape
    let swappedChart := bottomPairChart d hp (q atom) qb
    let boundaryChart := ActualOneAtomMixedOFixedSource.fixedPairChart d hp (q atom) qf
    have boundary : boundaryChart fixed = ((pair fixed).2, (pair fixed).1) := rfl
    have charts (bottom : Definition73BottomEndPhaseConfiguration d M) :
        originalChart bottom = ((swappedChart bottom).2, (swappedChart bottom).1) := rfl
    have seed : swappedChart.symm (boundaryChart fixed) = originalChart.symm (pair fixed) := by
      apply originalChart.injective
      rw [charts, swappedChart.apply_symm_apply, boundary, originalChart.apply_symm_apply]
    change (q atom).definition73RawAtomStateKernel epsilon
      (definition73BottomSeed (swappedChart.symm (boundaryChart fixed))) = _
    rw [(q atom).definition73RawAtomStateKernel_eq_of_presentation hp (p atom) epsilon, seed]
  · intro T hT
    rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule hp p q epsilon]
    exact lintegral_joint_allFixed_test_eq_mixedFixedKernel schedule hp q one qb qf kind epsilon hT

/-- The actual outgoing fixed component supplies its genuine native joint
source and its raw O fiber formula in the literal bottom0/top1 parameters. -/
theorem q1217_actual_outgoing_mixed_fixed_tail_source
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).topEdgeAtSlot slot = bond)
    (secondBond : (p G).bottomEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).bottomEdgeAtSlot 0 ∨ edge = (p G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (kind : data.incidence.atomKind G = .O)
    (schedule : (generalCutOutputData data wf {F} false).incidence.Definition73AtomLinearization)
    (epsilon : ℝ) :
    let target := generalCutOutputData data wf {F} false
    let hp := (generalCutOutputData_wellFormed data wf {F} false).linePathWellFormed
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {F} p
    let nativeP := generalCutOutputBranchPresentationFamily data wf {F} false wholeP
    let one := actual_output_atomCount data wf F G different exhaustive false
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let bottomShape := actual_output_bottom_shape data wf F G exhaustive noEmpty false atom (nativeP atom)
    ∃ (firstFixed : (nativeP atom).bottomEdgeAtSlot 0 ∈ target.incidence.fixedEndEdges)
      (secondFixed : (nativeP atom).topEdgeAtSlot 1 ∈ target.incidence.fixedEndEdges),
      let pair := fun fixed : Definition73FixedPhaseConfiguration d target.incidence =>
        (fixed ⟨(nativeP atom).bottomEdgeAtSlot 0, firstFixed⟩,
          fixed ⟨(nativeP atom).topEdgeAtSlot 1, secondFixed⟩)
      ∃ K : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
        IsSFiniteKernel K ∧
        (∀ fixed, K fixed = (nativeP atom).definition73RawAtomStateKernel epsilon
          (definition73BottomSeed ((bottomPairChart d hp (nativeP atom) bottomShape).symm (pair fixed)))) ∧
        ∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable T →
          (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure nativeP epsilon) =
            ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume := by
  intro target hp wholeP nativeP one atom bottomShape
  have fixed := q1217_actual_outgoing_mixed_fixed_tail_boundary data wf F G different
    exhaustive p slot bond bondForm uniqueBond firstBond secondBond fixedShape atom
  refine ⟨(fixed _).mpr (Or.inl rfl), (fixed _).mpr (Or.inr rfl), ?_⟩
  have atG : (generalCutOutputAtomEquiv data wf {F} false atom).val = G := by
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wf {F} false atom).property
    rcases exhaustive (generalCutOutputAtomEquiv data wf {F} false atom).val with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  have nativeKind : target.incidence.atomKind atom = .O := by
    rw [generalCutOutput_atomKind]
    change data.incidence.atomKind (generalCutOutputAtomEquiv data wf {F} false atom).val = .O
    rw [atG, kind]
  exact reversed_mixed_source schedule hp nativeP one bottomShape fixed nativeKind epsilon

end

end Boltzmann.HardSphere
