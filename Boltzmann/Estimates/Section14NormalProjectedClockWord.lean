module

public import Boltzmann.Estimates.Section14NormalClockWord
public import Boltzmann.Molecule.ActualProjectedClockDomain

/-!
# The normal word consumes the literal original projected clock domain

Singleton terminal atoms give the actual original atom permutation. The
Three-clock integral is the volume of the original projected strict D,
with precisely the Two atom labels omitted. Parent constraints involving
omitted clocks remain existential constraints of that SAME domain.
Consumer: the uniform original clock budget for14.28/P6.1. No whole
physical-source identity or mixed33A Gaussian payment is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14NormalProjectedClockWord
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality ActualTerminalCoordinateChart
open ActualTerminalAtomPartition Section14TerminalTest Section14SelectedNativeIntegration Section14CausalNearEnvelope
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private def soleAtom {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)
    (terminal : TerminalComponent tree) : (terminalData tree terminal).incidence.Atom :=
  (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast (one terminal).symm (0 : Fin 1))

private theorem only_atom {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom) :
    atom = soleAtom tree one terminal := by
  let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
  apply schedule.indexOf_injective
  apply Fin.ext
  have first := (schedule.indexOf atom).isLt
  have second := (schedule.indexOf (soleAtom tree one terminal)).isLt
  have single := one terminal
  omega

private def originalAtomEquiv {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1) :
    TerminalComponent tree ≃ data.incidence.Atom := by
  letI : ∀ terminal : TerminalComponent tree, Unique (terminalData tree terminal).incidence.Atom :=
    fun terminal => { default := soleAtom tree one terminal, uniq := only_atom tree one terminal }
  exact (Equiv.sigmaUnique (TerminalComponent tree)
    (fun terminal => (terminalData tree terminal).incidence.Atom)).symm.trans (terminalAtomSigmaEquiv tree)

private theorem originalAtomEquiv_apply {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)
    (terminal : TerminalComponent tree) :
    originalAtomEquiv tree one terminal = terminalAtomSigmaEquiv tree ⟨terminal, soleAtom tree one terminal⟩ := rfl

private def clockMask {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)
    (two : Finset (TerminalComponent tree)) (tau : PositiveLayerWidth)
    (clocks : TerminalComponent tree → ℝ) : ℝ≥0∞ :=
  (ActualProjectedClockDomain.projectedDomain data.layers tau (two.image (originalAtomEquiv tree one))).indicator
    (fun _ => 1) (fun atom => clocks ((originalAtomEquiv tree one).symm atom.val))

private theorem retained_member {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (two : Finset I) (atom : ↥((Finset.univ : Finset J) \ two.image e)) :
    e.symm atom.val ∈ ((Finset.univ : Finset I) \ two) := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro member
  exact (Finset.mem_sdiff.mp atom.property).2
    (Finset.mem_image.mpr ⟨e.symm atom.val, member, e.apply_symm_apply atom.val⟩)

private theorem measurable_clockMask {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)
    (two : Finset (TerminalComponent tree)) (tau : PositiveLayerWidth) :
    Measurable (clockMask tree one two tau) := by
  apply (measurable_const.indicator
    (ActualProjectedClockDomain.measurableSet_projectedDomain data.layers tau
      (two.image (originalAtomEquiv tree one)))).comp
  exact measurable_pi_iff.mpr fun atom => measurable_pi_apply _

private theorem depends_clockMask {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)
    (two : Finset (TerminalComponent tree)) (tau : PositiveLayerWidth) :
    DependsOn (clockMask tree one two tau) (((Finset.univ : Finset (TerminalComponent tree)) \ two :
      Finset (TerminalComponent tree)) : Set (TerminalComponent tree)) := by
  intro first second same
  unfold clockMask
  congr 1
  funext atom
  exact same _ (retained_member (originalAtomEquiv tree one) two atom)

private def retainedEquiv {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (two : Finset I) :
    ↥((Finset.univ : Finset I) \ two) ≃ ↥((Finset.univ : Finset J) \ two.image e) :=
  e.subtypeEquiv (fun i => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, e.injective.mem_finset_image])

private theorem clockMask_volume {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)
    (two : Finset (TerminalComponent tree)) (tau : PositiveLayerWidth) :
    (∫⁻ times : ↥((Finset.univ : Finset (TerminalComponent tree)) \ two) → ℝ,
      clockMask tree one two tau (Function.updateFinset (fun _ => 0)
        ((Finset.univ : Finset (TerminalComponent tree)) \ two) times) ∂volume) =
        volume (ActualProjectedClockDomain.projectedDomain data.layers tau (two.image (originalAtomEquiv tree one))) := by
  let e := originalAtomEquiv tree one
  let three := (Finset.univ : Finset (TerminalComponent tree)) \ two
  let kept := (Finset.univ : Finset data.incidence.Atom) \ two.image e
  let domain := ActualProjectedClockDomain.projectedDomain data.layers tau (two.image e)
  let chart := MeasurableEquiv.piCongrLeft (fun _ : ↥kept => ℝ) (retainedEquiv e two)
  have measurableDomain : MeasurableSet domain :=
    ActualProjectedClockDomain.measurableSet_projectedDomain data.layers tau (two.image e)
  have preserving := volume_measurePreserving_piCongrLeft (fun _ : ↥kept => ℝ) (retainedEquiv e two)
  calc
    _ = ∫⁻ times : ↥three → ℝ, domain.indicator (fun _ => (1 : ℝ≥0∞)) (chart times) ∂volume := by
      apply lintegral_congr
      intro times
      unfold clockMask
      congr 1
      funext atom
      change (Function.updateFinset (fun _ => (0 : ℝ)) three times)
        (e.symm atom.val) = chart times atom
      rw [Function.updateFinset, dite_eq_left (retained_member e two atom)]
      obtain ⟨i, equality⟩ := (retainedEquiv e two).surjective atom
      subst atom
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      change times ⟨e.symm (e i.val), _⟩ = times i
      congr 1
      exact Subtype.ext (e.symm_apply_apply i.val)
    _ = ∫⁻ times : ↥kept → ℝ, domain.indicator (fun _ => (1 : ℝ≥0∞)) times ∂volume :=
      preserving.lintegral_comp (measurable_const.indicator measurableDomain)
    _ = _ := lintegral_indicator_one measurableDomain

private theorem clockMask_original {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1)
    (two : Finset (TerminalComponent tree)) (tau : PositiveLayerWidth) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    clockMask tree one two tau (fun terminal => (originalRead tree d terminal state).2 (soleAtom tree one terminal)) =
      (ActualProjectedClockDomain.projectedDomain data.layers tau (two.image (originalAtomEquiv tree one))).indicator
        (fun _ => (1 : ℝ≥0∞)) (fun atom => state.2 atom.val) := by
  unfold clockMask
  congr 1
  funext atom
  have readback := Section14TerminalWitnessReadback.terminal_clock tree d
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
    ((originalAtomEquiv tree one).symm atom.val)
    (soleAtom tree one ((originalAtomEquiv tree one).symm atom.val))
  change _ = state.2 (terminalAtomSigmaEquiv tree
    ⟨(originalAtomEquiv tree one).symm atom.val,
      soleAtom tree one ((originalAtomEquiv tree one).symm atom.val)⟩) at readback
  rw [← originalAtomEquiv_apply, (originalAtomEquiv tree one).apply_symm_apply] at readback
  exact readback

/-- Actual normal sources integrate the complete supported factor word
with the literal ORIGINAL projected strict clock domain. The omitted
coordinates are exactly the original atoms owned by actual Two pieces. -/
theorem terminal_supported_normal_original_projected_clock_word
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (two : Finset (TerminalComponent tree))
    (twoShape : ∀ terminal ∈ two,
      (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ)
    (threeShape : ∀ terminal, terminal ∉ two →
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ (order : List (TerminalComponent tree)), order.Nodup ∧ (∀ i, i ∈ order) ∧
      order.Pairwise (fun i j => terminalEquivFin tree i < terminalEquivFin tree j) ∧
      order.length = Fintype.card (TerminalComponent tree) ∧
    ∃ one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1,
      let originalAtom := fun terminal => terminalAtomSigmaEquiv tree ⟨terminal,
        (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
          (Fin.cast (one terminal).symm (0 : Fin 1))⟩
      let omitted := two.image originalAtom
      ∃ p : (terminal : TerminalComponent tree) →
        (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : (terminal : TerminalComponent tree) → Kernel
            (Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence)
            (Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence),
            (∀ terminal, IsSFiniteKernel (source terminal)) ∧
            (∀ terminal, ∀ T : Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence ×
                Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1, state)
                  ∂((terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure
                    (p terminal) epsilon) = ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source terminal fixed ∂volume) ∧
            (∀ terminal fixed, ∀ᵐ state ∂source terminal fixed,
              definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 < beta →
              let Q := fun state =>
                (order.map (fun terminal => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
                  tree d terminal (p terminal) tau epsilon beta state|)).prod *
                  (ActualProjectedClockDomain.projectedDomain data.layers tau omitted).indicator
                    (fun _ => (1 : ℝ≥0∞)) (fun atom => state.2 atom.val)
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                orderedIntegral tree d id epsilon source fixed order Q inputs ≤
                  Estimates.collisionLocalizationMass (beta / 8) d ^
                      ((Finset.univ : Finset (TerminalComponent tree)) \ two).card *
                    volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) := by
  obtain ⟨order, nodup, covers, ordered, length, one, p, factory⟩ :=
    Section14NormalClockWord.terminal_supported_normal_original_clock_word tree two twoShape threeShape
  refine ⟨order, nodup, covers, ordered, length, one, p, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau beta betaPositive Q fixed inputs
  have given := bound tau beta betaPositive (clockMask tree one two tau)
    (measurable_clockMask tree one two tau) (depends_clockMask tree one two tau) fixed inputs
  dsimp only at given
  have same : (fun state =>
      (order.map (fun terminal => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
        tree d terminal (p terminal) tau epsilon beta state|)).prod *
        clockMask tree one two tau (fun terminal =>
          (originalRead tree d terminal state).2 (soleAtom tree one terminal))) = Q := by
    funext state
    dsimp only [Q]
    rw [clockMask_original]
    rfl
  dsimp only [soleAtom] at same
  rw [same, clockMask_volume] at given
  exact given

end
end Boltzmann.Molecule.Section14NormalProjectedClockWord
