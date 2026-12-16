module

public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData
public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory
public import Boltzmann.Molecule.ActualPartialDeletionJointDomination
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedFullComponents
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData
public import Boltzmann.Molecule.Cutting.Lemma126

/-!
# Lemma 12.6 clocks produced from the original physical domain

The actual partial O-prefix preserves (7.5). Every parent in its actual
free cut reflects to a nonempty target parent path. Consequently the
literal retained clocks, including the same tally's physical data, have
the time ordering required by the nonprimitive refinement producer.

The original (7.5) membership is a physical support condition. It is not
deduced for arbitrary SplittingData from regular contact at individual
atoms, and no target time-order premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The original real time-domain produces strict clocks on the actual
free output and TimeMonotone on the same tally's physical point. -/
theorem q1217_actual_free_timeMonotone_of_original_domain
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (selection : Finset target.incidence.Atom) {d : ℕ}
    (D : source.incidence.SplittingData d) (tau : PositiveLayerWidth)
    (domain : D.t ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (T : (generalCutOutputData target trace.target_wellFormed selection true).incidence.proposition1217Tally) :
    let current := q1218_actual_prefix_splittingData trace D
    let free := generalCutOutputData target trace.target_wellFormed selection true
    let native := p1218_actual_output_splittingData target trace.target_wellFormed selection true current
    let actual := q1217_actual_tally_splittingData native T
    (∀ a b : free.incidence.Atom, free.incidence.Parent a b → actual.t b < actual.t a) ∧
      TimeMonotone free.incidence {((fun edge => (actual.x edge, actual.v edge)), actual.t)} := by
  intro current free native actual
  have currentDomain : current.t ∈ definition73RealAssociatedTimeDomain target.layers tau :=
    trace.stateTransport_mem_realTimeDomain tau (fun edge => (D.x edge, D.v edge), D.t) domain
  have pathOrder {a b : target.incidence.Atom}
      (path : Relation.TransGen target.incidence.Parent a b) : current.t b < current.t a := by
    induction path using Relation.TransGen.trans_induction_on with
    | single parent => exact currentDomain.2 _ _ parent
    | trans _ _ first second => exact lt_trans second first
  have order : ∀ a b : free.incidence.Atom, free.incidence.Parent a b → actual.t b < actual.t a := by
    intro a b parent
    exact pathOrder (p1218_actual_output_parent_original_path target trace.target_wellFormed
      selection true a b parent)
  refine ⟨order, ?_⟩
  intro state member a b parent
  rcases Set.mem_singleton_iff.mp member with rfl
  exact (order a b parent).le

end Boltzmann.HardSphere
