module

public import Boltzmann.Molecule.Cutting.Section15FinalNativeSource
public import Boltzmann.Molecule.Section15PhysicalNoTwoPrescribed
public import Boltzmann.Molecule.Cutting.Section15FinalCellPartitionInput
public import Boltzmann.Molecule.Cutting.Section15FinalCellPartitionBudget
public import Boltzmann.Molecule.Cutting.Section15FinalCellPartitionDisjoint

/-!
# A finite family of actual native cutting trees for the original input

Source: Proposition 15.1, Definitions 8.8, 8.9 and 9.4. First split the
unchanged integrated input Q by the original finite combined profile.
For each literal reader-image support, construct one actual native tree
and the identical qualified inventory by the same-E source theorem.
The original Good/Bad inequality and complete component classification
hold on that branch's actual support. No tree, inventory or gain is an
input, and no arbitrary all-edge function replaces the original Q.

The conclusion gives the exact indicator sum, measurable pieces, the
printed logarithmic budget with real Cstar, and simultaneously chosen
actual trees. NoTwo is derived pointwise from the actual prescribed
reduction, and orientation is the original well-formed orientation.
Fullness, native connectedness, support time order,
the same-E realization and the printed large-Gamma scale remain explicit
qualifications. Thus this is not the unrestricted Proposition 15.1 or
the corrected exact-root equation (3.20) / Proposition 6.3 bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open RawIncidence
open scoped NNReal
noncomputable section
open Classical

/-- Exact finite splitting and actual native execution conclusion for the
unchanged integrated Q. It is constructed below, never an external input. -/
def Section15NativeInputCutting (source : MoleculeData) (d : ℕ) (epsilon : ℝ)
    (full : source.incidence.IsFull) (orientation : source.incidence.BondOrientationWellFormed)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ) (Cstar : ℝ) : Prop :=
    let M := source.incidence
    let pieces := M.section15FinalInputCellPartition full orientation d epsilon Q
    let reader := M.toyFullRealAssociatedReaderEquiv full d
    (∑ profile : M.Section15CombinedProfile orientation, pieces profile) = Q ∧
    (∑ profile : M.Section15CombinedProfile orientation,
      M.section15FinalInputCellPartition full orientation d epsilon (fun _ => 1) profile) =
        (fun _ => 1) ∧
    Pairwise (fun first second : M.Section15CombinedProfile orientation =>
      Disjoint (Function.support (pieces first)) (Function.support (pieces second))) ∧
    (⋃ profile, Function.support (pieces profile)) = Function.support Q ∧
    (∀ profile, Measurable (pieces profile)) ∧
    (Fintype.card (M.Section15CombinedProfile orientation) : ℝ) ≤
      (2 ^ 82 : ℝ) ^ M.atomCount * |Real.log epsilon| ^ Cstar ∧
    ∃ (inventories : M.Section15CombinedProfile orientation →
        Section15QualifiedNativeInventory source d)
      (trees : M.Section15CombinedProfile orientation →
        Section15NativeCutTree M d ⟨source, id⟩),
      ∀ profile,
        (inventories profile).outputs.map Sigma.fst = (trees profile).leaves ∧
        (∀ output ∈ (inventories profile).outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
        (∀ entry : Section15QualifiedNativeComponentPosition (inventories profile),
          Section15NativeOutput.Good epsilon (reader '' Function.support (pieces profile))
              ((inventories profile).outputs.take entry.1.val)
              ((inventories profile).outputs.get entry.1) ∨
          Section15NativeOutput.Normal epsilon (reader '' Function.support (pieces profile))
              ((inventories profile).outputs.take entry.1.val)
              ((inventories profile).outputs.get entry.1) ∨
          Section15NativeOutput.Bad ((inventories profile).outputs.get entry.1)) ∧
        initialLinkUpsilon d / 2 ≤
          initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon
            (reader '' Function.support (pieces profile)) (inventories profile) : ℝ) -
            (d : ℝ) * (section15QualifiedNativeBadCount (inventories profile) : ℝ)

/-- Split the original integrated input once and construct every actual
branch, retaining its exact readers, native components and paper margin. -/
theorem section15FinalNativeInputPartition
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon trajectory tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = trajectory)
    (input : SubintervalSubsystemBFKInput)
    (full : view.data.incidence.IsFull)
    (native : Subsingleton view.data.incidence.MoleculeComponent)
    (Q : Definition73RealAssociatedVariables d view.data.incidence → ℝ)
    (measurable : Measurable Q)
    (ordered : ∀ z ∈ Function.support Q, ∀ a b,
      view.data.incidence.Parent a b → z.2 b ≤ z.2 a)
    (Gamma : ℕ)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma)
    (rankWindow : (Gamma : ℤ) < view.data.incidence.recollisionNumber
        view.wellFormed.bondOrientation Finset.univ ∧
      view.data.incidence.recollisionNumber view.wellFormed.bondOrientation Finset.univ ≤
        2 * (Gamma : ℤ))
    (Cstar : ℝ) (logLarge : 1 ≤ |Real.log epsilon|) (exponent : 0 ≤ Cstar) :
    Section15NativeInputCutting view.data d epsilon full view.wellFormed.bondOrientation Q Cstar := by
  dsimp only [Section15NativeInputCutting]
  let M := view.data.incidence
  let orientation := view.wellFormed.bondOrientation
  have noTwo := reduction.section15PhysicalNoTwo view.isCMolecule
  let pieces := M.section15FinalInputCellPartition full orientation d epsilon Q
  let reader := M.toyFullRealAssociatedReaderEquiv full d
  have branches : ∀ profile : M.Section15CombinedProfile orientation,
      Section15NativeCellGain view.data d epsilon
        (reader '' Function.support (pieces profile)) := by
    intro profile
    have contained : reader '' Function.support (pieces profile) ⊆
        M.section15CombinedCell orientation d epsilon profile := by
      rw [M.section15FinalInputCellPartition_reader_support full orientation d epsilon Q profile]
      exact Set.inter_subset_right
    have branchOrder := M.section15FinalInputCellPartition_reader_ordered
      full orientation d epsilon Q ordered profile
    exact section15FinalNativeSource_of_gamma view reduction labels certificate sameTrajectory
      input full noTwo native orientation profile _ contained branchOrder Gamma gammaLarge rankWindow
  have executions := branches
  simp only [Section15NativeCellGain] at executions
  choose inventories trees leaves noEmpty classification gain using executions
  refine ⟨M.section15FinalInputCellPartition_sum full orientation d epsilon Q,
    M.section15FinalInputCellPartition_sum full orientation d epsilon (fun _ => 1),
    M.section15FinalInputCellPartition_pairwise_support_disjoint full orientation d epsilon Q,
    M.section15FinalInputCellPartition_iUnion_support full orientation d epsilon Q,
    M.section15FinalInputCellPartition_measurable full orientation d epsilon Q measurable,
    M.section15FinalCellPartition_log_budget orientation view.wellFormed.atomsHaveTwoTopPorts
      view.wellFormed.atomsHaveTwoBottomPorts epsilon Cstar logLarge exponent,
    inventories, trees, ?_⟩
  intro profile
  exact ⟨leaves profile, noEmpty profile, classification profile, gain profile⟩

end
end Boltzmann.HardSphere.Section15
