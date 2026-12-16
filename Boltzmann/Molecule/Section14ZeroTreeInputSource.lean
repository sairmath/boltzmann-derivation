module

public import Boltzmann.Molecule.Section14OriginalTreeSurfaceRealization
public import Boltzmann.Molecule.Section14SignedAngularClocks

/-! # Equation (14.18): the existing original signed source before integration -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory
open scoped ENNReal BigOperators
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

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- The literal signed source of (14.18), before integration: existing
zero-radius reconstruction, complete original D with its time cutoff,
every original bottom input and the original surface flux. -/
def section14ZeroTreeInputSource (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → Parameters) : ℝ :=
  let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
  realized.2.toReal * (if clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
    ∀ atom, clocks atom < time then ∏ edge, h edge (realized.1.2.1 edge) else 0)

/-- Measurability of the literal original whole signed source, retaining
all clock constraints and every original input factor together. -/
theorem measurable_section14ZeroTreeInputSource (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (hMeasurable : ∀ edge, Measurable (h edge)) (rootPhase : PhasePoint d) :
    Measurable (M.section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations tau time h rootPhase) := by
  let realized := fun parameters : Fin M.data.incidence.atomCount → Parameters =>
    M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  let clocks := fun parameters : Fin M.data.incidence.atomCount → Parameters =>
    section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
  let D := definition73RealAssociatedTimeDomain (B).data.layers tau
  have hclocks : Measurable clocks := (measurePreserving_section14SignedAngularAtomTimes schedule).measurable.comp
    (show Measurable (fun parameters : Fin M.data.incidence.atomCount → Parameters => fun index => (parameters index).1) by fun_prop)
  have region : MeasurableSet {parameters | clocks parameters ∈ D ∧ ∀ atom, clocks parameters atom < time} := by
    apply MeasurableSet.inter ((measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau).preimage hclocks)
    convert MeasurableSet.iInter (fun atom : (B).data.incidence.Atom =>
      measurableSet_lt ((measurable_pi_apply atom).comp hclocks)
        (measurable_const : Measurable (fun _ : Fin M.data.incidence.atomCount → Parameters => time))) using 1
    ext parameters
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hrealized : Measurable realized :=
    (M.measurable_section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations 0 M.data.incidence.atomCount le_rfl).comp
      (f := fun parameters : Fin M.data.incidence.atomCount → Parameters => ((fun _ => rootPhase), parameters))
      (measurable_const.prodMk measurable_id)
  change Measurable (fun parameters => (realized parameters).2.toReal *
    (if clocks parameters ∈ D ∧ ∀ atom, clocks parameters atom < time then
      ∏ edge, h edge ((realized parameters).1.2.1 edge) else 0))
  apply hrealized.snd.ennreal_toReal.mul
  apply Measurable.ite region
  · apply Finset.measurable_prod
    intro edge _
    exact (hMeasurable edge).comp ((measurable_pi_apply edge).comp hrealized.fst.snd.fst)
  · exact measurable_const

end
end Boltzmann.Molecule.LabeledMolecule
