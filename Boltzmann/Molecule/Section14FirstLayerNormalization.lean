module

public import Boltzmann.Molecule.Section14PhysicalInputNormalization
public import Boltzmann.Molecule.Section14PhysicalPrefactor

/-!
# The actual single-layer molecule after the clock change in Section 14

Rebase the original no-link molecule to layer one, retaining every original
atom, port, edge, particle, C/O kind, end decoration and root label. The
complete well-formedness certificate is produced. The original strict
domain and signed input (14.1) then become the first-layer domain and input
under the existing all-edge clock equivalence. This is the literal source
normalization needed before using the first-layer estimates in (14.2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical

noncomputable section

private def firstBounds : LayerBounds := ⟨1, 1, le_rfl⟩

private def firstLayers (M : LabeledMolecule) : LayerData M.data.incidence where
  bounds := firstBounds
  atomLayer _ := firstBounds.bottom
  startLayer _ := firstBounds.bottom
  finishLayer line := if M.data.layers.IsRootLine line then .rootSentinel
    else .physical firstBounds.bottom

private def firstData (M : LabeledMolecule) : MoleculeData where
  incidence := M.data.incidence
  layers := firstLayers M
  links := M.data.links

private theorem firstWellFormed (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) : (firstData M).WellFormed where
  linePathWellFormed := M.wellFormed.linePathWellFormed
  atomsHaveTwoTopPorts := M.wellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := M.wellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := M.wellFormed.parentAcyclic
  layerWellFormed :=
    { parentLayersMonotone := by intro parent child related; exact le_rfl
      atomsWithinLifespans := by
        intro atom line onLine
        refine ⟨le_rfl, ?_⟩
        change (if M.data.layers.IsRootLine line then FinishLayer.rootSentinel
          else .physical firstBounds.bottom).Contains firstBounds.bottom
        split_ifs
        · trivial
        · exact le_rfl }
  initialLinkWellFormed :=
    { linkEnds_injective := M.wellFormed.initialLinkWellFormed.linkEnds_injective
      ellLo_eq_one := by intro link; rfl
      endpoints_start_at_one := by
        intro link
        exact Fin.elim0 (Fin.cast noLinks link.val) }

/-- The original molecule rebased to the first layer. Only the numerical
layer data change; all finite identities and decorations are retained. -/
def section14FirstLayer (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) : LabeledMolecule where
  data := firstData M
  wellFormed := firstWellFormed M noLinks
  labels := M.labels

/-- The actual root predicate is unchanged by the first-layer rebase. -/
theorem section14FirstLayer_isRoot_iff (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) (line : M.data.incidence.Line) :
    (M.section14FirstLayer noLinks).data.layers.IsRootLine line ↔
      M.data.layers.IsRootLine line := by
  change (if M.data.layers.IsRootLine line then FinishLayer.rootSentinel
    else .physical firstBounds.bottom) = .rootSentinel ↔ _
  by_cases root : M.data.layers.IsRootLine line <;> simp [root]

/-- The same original line and label one give the unique root after rebase. -/
theorem section14FirstLayer_uniqueRoot (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M) :
    MoleculeData.HasUniqueRootLabeledOne (M.section14FirstLayer noLinks) := by
  refine ⟨⟨M.section14RootLine uniqueRoot, ?_, ?_⟩, ?_⟩
  · exact (M.section14FirstLayer_isRoot_iff noLinks _).mpr
      (M.section14RootLine_isRoot uniqueRoot)
  · intro line root
    exact (Classical.choose_spec uniqueRoot.1).2 line
      ((M.section14FirstLayer_isRoot_iff noLinks line).mp root)
  · intro line root
    exact uniqueRoot.2 line ((M.section14FirstLayer_isRoot_iff noLinks line).mp root)

/-- The normalized root reader is the identical original root line. -/
theorem section14FirstLayer_rootLine (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M) :
    (M.section14FirstLayer noLinks).section14RootLine
        (M.section14FirstLayer_uniqueRoot noLinks uniqueRoot) = M.section14RootLine uniqueRoot := by
  exact (Classical.choose_spec uniqueRoot.1).2 _
    ((M.section14FirstLayer_isRoot_iff noLinks _).mp
      ((M.section14FirstLayer noLinks).section14RootLine_isRoot _))

/-- The entire strict original time domain, including all parent
inequalities, is transported to that of the actual first-layer molecule. -/
theorem section14FirstLayer_timeDomain_iff (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (tau : PositiveLayerWidth) (times : Definition73RealAtomTimes M.data.incidence) :
    (fun atom => times atom - ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) ∈
        definition73RealAssociatedTimeDomain (M.section14FirstLayer noLinks).data.layers tau ↔
      times ∈ definition73RealAssociatedTimeDomain M.data.layers tau := by
  rw [section14_realTimeDomain_clockOrigin_iff M.data singleLayer]
  simp only [section14FirstLayer, firstData, firstLayers, firstBounds, LayerBounds.bottom,
    definition73RealAssociatedTimeDomain, Nat.cast_one,
    sub_self, zero_mul, one_mul]
  rfl

/-- Equation (14.1), with its sign and full domain, becomes literally the
first-layer input after the paper's simultaneous clock/phase change. -/
theorem section14FirstLayer_inputQ (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    {d : ℕ} (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
    (M.section14FirstLayer noLinks).data.section14InputQ tau g
        ((definition73AllEdgeClockOriginMeasurableEquiv (M := M.data.incidence)
          (((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ))).symm state) =
      M.data.section14InputQ tau g state := by
  let origin : ℝ := ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)
  have firstInput (z : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
      (M.section14FirstLayer noLinks).data.section14InputQ tau g z =
        if z.2 ∈ definition73RealAssociatedTimeDomain (firstLayers M) tau then
          ∏ edge : M.data.incidence.BottomEnd, g (z.1 edge.val) else 0 := by
    simp only [MoleculeData.section14InputQ, section14FirstLayer, firstData,
      firstLayers, firstBounds, Nat.cast_one, sub_self, zero_mul, zero_smul, add_zero]
    rfl
  rw [firstInput]
  have shift : (definition73AllEdgeClockOriginMeasurableEquiv
      (d := d) (M := M.data.incidence) origin).symm state =
        (fun edge => Kinetic.freeTransport origin (state.1 edge),
          fun atom => state.2 atom - origin) := rfl
  change (if ((definition73AllEdgeClockOriginMeasurableEquiv
      (d := d) (M := M.data.incidence) origin).symm state).2 ∈
        definition73RealAssociatedTimeDomain (firstLayers M) tau then
      ∏ edge : M.data.incidence.BottomEnd,
        g (((definition73AllEdgeClockOriginMeasurableEquiv
          (d := d) (M := M.data.incidence) origin).symm state).1 edge.val)
    else 0) = _
  rw [shift]
  have domain := M.section14FirstLayer_timeDomain_iff noLinks singleLayer tau state.2
  change ((fun atom => state.2 atom - origin) ∈
    definition73RealAssociatedTimeDomain (firstLayers M) tau ↔ _) at domain
  rw [domain]
  rfl

end
end Boltzmann.Molecule.LabeledMolecule
