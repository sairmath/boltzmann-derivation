module

public import Boltzmann.Molecule.Section14TreeBoundaryRetainedInput
public import Boltzmann.Estimates.Section14NormalizedInputLimit

/-! # Proposition 14.4: an actual rooted child integral agrees with its proper tree-family boundary -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic
open scoped ENNReal Topology
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)


local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "bu" => M.section14RootBoundary_uniqueRoot uniqueRoot connected hasAtom
local notation "bc" => M.section14RootBoundary_connected uniqueRoot connected hasAtom

private def boundarySchedule :=
  (B).section14RootBoundaryScheduleEquiv (bu) (bc) hasAtom schedule

private def transportPresentations (original : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    (B).data.incidence.Definition73AtomBranchPresentationFamily :=
  fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom (original atom)

private def boundaryPresentations :=
  transportPresentations (B) (bu) (bc) hasAtom presentations

/-- The actual unmarked rooted-tree input equals the actual input of its
proper one-fixed-root boundary, in the transported inherited coordinates.
The proper-family certificate and all coordinate alignment are produced.
Consumer: the actual child term in the P14.4 physical recurrence, then
P6.1/Theorem1. No canonical-coordinate or arbitrary-schedule independence
is assumed or concluded by this boundary step. -/
theorem section14ZeroTreeInputIntegral_rootBoundary
    (lower : M.data.layers.bounds.ellLo = 1) (upper : M.data.layers.bounds.ellHi = 1)
    (noLinks : M.data.incidence.linkCount = 0)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d) :
    let tree : Section14DescendantTree M.data.incidence.atomCount (B) := M.section14RootBoundary_descendantTree uniqueRoot connected hasAtom lower upper noLinks allDescendants rhoZero rfl
    let targetSchedule := boundarySchedule M uniqueRoot connected hasAtom schedule
    let targetPresentations := boundaryPresentations M uniqueRoot connected hasAtom presentations
    M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      tau time (fun _ => input) rootPhase =
      (B).section14ZeroTreeInputIntegral (bu) (bc) hasAtom tree.allDescendants tree.rhoZero
        targetSchedule targetPresentations tau time (fun _ => input) rootPhase := by
  dsimp only
  let tree : Section14DescendantTree M.data.incidence.atomCount (B) := M.section14RootBoundary_descendantTree uniqueRoot connected hasAtom lower upper noLinks allDescendants rhoZero rfl
  let targetSchedule := boundarySchedule M uniqueRoot connected hasAtom schedule
  let targetPresentations := boundaryPresentations M uniqueRoot connected hasAtom presentations
  have singleLayer (atom : M.data.incidence.Atom) : (M.data.layers.atomLayer atom).val = 1 := by
    have bounds := Finset.mem_Icc.mp (M.data.layers.atomLayer atom).property
    omega
  have targetLayer (atom : (B).data.incidence.Atom) : ((B).data.layers.atomLayer atom).val = 1 := singleLayer atom
  have first := M.section14_normalized_input_tendsto uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange time
    (fun _ => input) (fun _ => measurable) (fun _ => spatial) (fun _ => finite) rootPhase
  have second := (B).section14_normalized_input_tendsto (bu) (bc) hasAtom tree.allDescendants tree.rhoZero
    targetSchedule targetPresentations hd positiveLayers betaPositive largeLayers tau timeBudget targetLayer previous inRange time
    (fun _ => input) (fun _ => measurable) (fun _ => spatial) (fun _ => finite) rootPhase
  exact tendsto_nhds_unique first (second.congr' (Filter.Eventually.of_forall (fun epsilon =>
    (tree.rootBoundary_normalized_input_map schedule presentations epsilon tau time input rootPhase).symm)))

end
end Boltzmann.Molecule.LabeledMolecule
