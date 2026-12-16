module

public import Boltzmann.Estimates.Section14OriginalTreeGaussianReduction
public import Boltzmann.Molecule.Section14OriginalTreeFreeOwners
public import Boltzmann.Molecule.Section14RegularRelativeSpeed

/-!
# Section 14: actual source Gaussian bound in original angular readers

The existing every-root/free-input Gaussian estimate is transported to
original outgoing pair speeds using actual regular contact support. The
free energy is read from the actual complete top tuple at the original
scheduled free owners. The same prefactor retains the original whole-D
volume bound; no target inequality is supplied as an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped BigOperators ENNReal

noncomputable section

private theorem split_free_read {N : RawIncidence} {d : ℕ}
    (path : N.LinePathWellFormed) (index : N.Atom ≃ ComplementTopLine path)
    (fixed : FixedTopPhase d N) (free : N.Atom → PhasePoint d) (atom : N.Atom) :
    ((topSplit path).symm (fixed,
      MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d) index free)) (index atom).1 = free atom := by
  let top := (topSplit path).symm (fixed,
    MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d) index free)
  have readers := (topSplit_apply path top).symm.trans
    ((topSplit path).apply_symm_apply (fixed,
      MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d) index free))
  have coordinate := congrFun (congrArg Prod.snd readers) (index atom)
  exact coordinate.trans (MeasurableEquiv.piCongrLeft_apply_apply index
    (β := fun _ : ComplementTopLine path => PhasePoint d) free atom)

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)

/-- The complete actual top input has exactly the original free Gaussian
energy, in the actual schedule labels and with no missing coordinate. -/
theorem section14OriginalTreeTopInput_free_energy {d : ℕ}
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (z : PhasePoint d) (free : M.data.incidence.Atom → PhasePoint d) :
    (∑ index : Fin M.data.incidence.atomCount,
      ‖((M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free)
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index)).2‖ ^ 2) =
      ∑ atom : M.data.incidence.Atom, ‖(free atom).2‖ ^ 2 := by
  have read (atom : M.data.incidence.Atom) := split_free_read
    (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed
    (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero)
    (fun _ => z) free atom
  calc
    _ = ∑ index : Fin M.data.incidence.atomCount, ‖(free (schedule.atomAt index)).2‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro index _
      exact congrArg (fun phase : PhasePoint d => ‖phase.2‖ ^ 2) (read (schedule.atomAt index))
    _ = _ := schedule.atomAt.sum_comp (fun atom => ‖(free atom).2‖ ^ 2)

/-- The ACTUAL every-input Gaussian estimate in the very top-speed and
free-energy readers used by the angular source, with the SAME original
whole-clock prefactor bound. -/
theorem section14_originalTree_top_speed_gaussian_clock {d L : ℕ}
    (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (positiveEpsilon : 0 < epsilon) (previous : ℕ) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    ∃ P : ℝ, 1 ≤ P ∧
      (∀ (z : PhasePoint d) (free : M.data.incidence.Atom → PhasePoint d),
        ∀ᵐ state ∂backwardRegularStateKernel schedule B.wellFormed.linePathWellFormed presentations epsilon
          (M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free),
        (∏ atom : B.data.incidence.Atom,
          (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
            (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖)) *
          Real.exp (-(Boltzmann.layerBeta L beta previous) *
              (∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
            section14IntermediateBeta L beta previous * ‖z.2‖ ^ 2) ≤
          P * Real.exp (-(section14IntermediateBeta L beta previous) *
            ∑ index : Fin M.data.incidence.atomCount,
              ‖((M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free)
                (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index)).2‖ ^ 2)) ∧
      ENNReal.ofReal P * definition73RealAtomTimeLebesgueVolume B.data.incidence
        (definition73RealAssociatedTimeDomain B.data.layers tau) ≤
        ENNReal.ofReal ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount) := by
  dsimp only
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  obtain ⟨P, one, source, clock⟩ := M.section14_originalTree_gaussian_clock_reduction
    uniqueRoot connected hasAtom allDescendants rhoZero positiveLayers betaPositive largeLayers
    schedule presentations tau timeBudget layer singleLayer positiveEpsilon previous
  refine ⟨P, one, ?_, clock⟩
  intro z free
  have freeEnergy := M.section14OriginalTreeTopInput_free_energy uniqueRoot connected hasAtom allDescendants rhoZero schedule z free
  filter_upwards [source z free,
    FixedTopContactSupport.backwardRegularStateKernel_ae_contact schedule B.wellFormed.linePathWellFormed presentations positiveEpsilon
      (M.section14OriginalTreeTopInput uniqueRoot connected hasAtom allDescendants rhoZero z free)] with state gaussian contact
  have speeds : (∏ atom : B.data.incidence.Atom,
      (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
        (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖)) =
      ∏ atom : B.data.incidence.Atom,
        (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖) := by
    apply Finset.prod_congr rfl
    intro atom _
    exact congrArg (fun speed : ℝ => 1 + speed)
      (section14_relative_speed_eq_of_regularContact (presentations atom) positiveEpsilon state (contact atom))
  calc
    _ = _ := congrArg (fun speed : ℝ => speed * Real.exp (-(Boltzmann.layerBeta L beta previous) *
      (∑ edge ∈ B.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
        section14IntermediateBeta L beta previous * ‖z.2‖ ^ 2)) speeds
    _ ≤ _ := gaussian
    _ = _ := congrArg (fun energy : ℝ => P * Real.exp (-(section14IntermediateBeta L beta previous) * energy)) freeEnergy.symm

end

end Boltzmann.Molecule.LabeledMolecule
