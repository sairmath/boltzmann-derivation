module

public import Boltzmann.HardSphere.Section5CreationTraceOriginalPairs
public import Boltzmann.HardSphere.Section5ClockedIncidenceComparison

/-!
# Physical uniqueness of original ordered creation traces

Traces over the same original C base and selected overlaps have identical
mixed atom catalogues, physical pairs and clocks. The established finite
incidence reconstruction then yields a physical molecule isomorphism.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Complete O-deletion preserves the free-end condition in reverse as well. -/
theorem full_source_of_complete_deletion {source target : MoleculeData}
    (deletion : AllODeletion source target) (full : target.IsFull) : source.IsFull := by
  induction deletion with
  | done _ _ _ => exact full
  | @step source middle target first rest ih =>
      have middleFull := ih full
      change source.incidence.IsFull
      rw [RawIncidence.isFull_iff_no_fixedEnd]
      intro edge fixed
      by_cases removed : edge ∈ first.site.removedEdges
      · rw [ODeletionSite.mem_removedEdges_iff] at removed
        rcases removed with rfl | rfl | rfl | rfl
        · have invalid := first.firstReplacementForm
          rw [fixed] at invalid
          exact OSpliceEdgeForms.not_fixed_first _ _ invalid
        · have invalid := first.firstReplacementForm
          rw [fixed] at invalid
          exact OSpliceEdgeForms.not_fixed_second _ _ invalid
        · have invalid := first.secondReplacementForm
          rw [fixed] at invalid
          exact OSpliceEdgeForms.not_fixed_first _ _ invalid
        · have invalid := first.secondReplacementForm
          rw [fixed] at invalid
          exact OSpliceEdgeForms.not_fixed_second _ _ invalid
      · exact (middle.incidence.isFull_iff_no_fixedEnd.mp middleFull (first.edgeMap edge))
          ((first.survivingEdgeForm_map ⟨edge, removed⟩).trans fixed)

namespace ActualChronologicalCreation

variable {d N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
  {tau : PositiveLayerWidth} {initial : Definition51FullConfiguration d N}
  {witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
    ActualMoleculeWitness hd positive Lambda Gamma tau.1
      ((definition55CanonicalIndexedComponentFamily base).component index) initial}
  {G : Finset (Definition510PossibleOverlap base)}
  (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)

/-- Actual original clocks and the literal paper ordering determine a unique
physical created molecule, independently of the chosen creation schedule. -/
theorem exists_physicalIso_of_original_order
    (full : base.1.data.IsFull) (noLinks : base.1.data.incidence.linkCount = 0)
    (roots : ∀ line, base.1.data.layers.IsRootLine line)
    {first second : Definition57OneLayerMolecule ell}
    {firstSchedule secondSchedule : Definition510OverlapSchedule base G}
    (firstTrace : Definition510CreationTrace base G firstSchedule first.molecule)
    (secondTrace : Definition510CreationTrace base G secondSchedule second.molecule)
    (firstOrder : Definition57OverlapOrderEvent first
      (fun atom => created.times (Sum.inr (firstTrace.canonicalTargetOAtomEquivSet atom.1))))
    (secondOrder : Definition57OverlapOrderEvent second
      (fun atom => created.times (Sum.inr (secondTrace.canonicalTargetOAtomEquivSet atom.1)))) :
    Nonempty (PhysicalLabeledMoleculeIso first.molecule second.molecule) := by
  let atoms := firstTrace.originalAtomEquiv.trans secondTrace.originalAtomEquiv.symm
  let lines := firstTrace.allODeletion.lineEquiv.trans secondTrace.allODeletion.lineEquiv.symm
  have catalogue (atom : first.molecule.data.incidence.Atom) :
      secondTrace.originalAtomEquiv (atoms atom) = firstTrace.originalAtomEquiv atom :=
    secondTrace.originalAtomEquiv.apply_symm_apply _
  have kinds (atom : first.molecule.data.incidence.Atom) :
      second.molecule.data.incidence.atomKind (atoms atom) = first.molecule.data.incidence.atomKind atom := by
    rw [← secondTrace.kind_originalAtomEquiv, catalogue, firstTrace.kind_originalAtomEquiv]
  have pairs (atom : first.molecule.data.incidence.Atom) :
      Sym2.map lines (first.molecule.data.incidence.lineEndpoints first.molecule.wellFormed.atomsHaveTwoBottomPorts atom) =
        second.molecule.data.incidence.lineEndpoints second.molecule.wellFormed.atomsHaveTwoBottomPorts (atoms atom) := by
    calc
      _ = Sym2.map secondTrace.allODeletion.lineEquiv.symm
          (Sym2.map firstTrace.allODeletion.lineEquiv
            (first.molecule.data.incidence.lineEndpoints first.molecule.wellFormed.atomsHaveTwoBottomPorts atom)) := by
        rw [Sym2.map_map]
        rfl
      _ = Sym2.map secondTrace.allODeletion.lineEquiv.symm
          (Sym2.map secondTrace.allODeletion.lineEquiv
            (second.molecule.data.incidence.lineEndpoints second.molecule.wellFormed.atomsHaveTwoBottomPorts (atoms atom))) := by
        rw [firstTrace.linePair_originalAtomEquiv, secondTrace.linePair_originalAtomEquiv, catalogue]
      _ = _ := by
        simp only [Sym2.map_map, Function.comp_def, Equiv.symm_apply_apply, Sym2.map_id']
        rfl
  have firstNoLinks : first.molecule.data.incidence.linkCount = 0 :=
    firstTrace.chain.linkCount_eq_start.trans noLinks
  have secondNoLinks : second.molecule.data.incidence.linkCount = 0 :=
    secondTrace.chain.linkCount_eq_start.trans noLinks
  obtain ⟨raw, _atomRead, lineRead⟩ := exists_fullRawIncidenceIso_of_clocks_and_linePairs
    first.molecule.wellFormed second.molecule.wellFormed
    (full_source_of_complete_deletion firstTrace.allODeletion full)
    (full_source_of_complete_deletion secondTrace.allODeletion full)
    firstNoLinks secondNoLinks atoms lines kinds pairs
    (fun atom => (created.originalTraceClock firstTrace atom : ℝ))
    (fun atom => (created.originalTraceClock secondTrace atom : ℝ))
    (NNReal.coe_injective.comp (created.originalTraceClock_injective firstTrace))
    (fun _ _ before => NNReal.coe_lt_coe.mpr (created.originalTraceClock_lt_of_precedes firstTrace firstOrder before))
    (fun _ _ before => NNReal.coe_lt_coe.mpr (created.originalTraceClock_lt_of_precedes secondTrace secondOrder before))
    (fun atom => by unfold originalTraceClock; rw [catalogue])
  have firstRoots (line : first.molecule.data.incidence.Line) : first.molecule.data.layers.IsRootLine line :=
    (firstTrace.chain.isRootLine_iff line).mpr (roots _)
  have secondRoots (line : second.molecule.data.incidence.Line) : second.molecule.data.layers.IsRootLine line :=
    (secondTrace.chain.isRootLine_iff line).mpr (roots _)
  have layerValue (M : Definition57OneLayerMolecule ell) (layer : AtomLayer M.molecule.data.layers.bounds) :
      layer.1 = ell := by
    have lower := layer.lower_le
    have upper := layer.le_upper
    simp only [M.lowestLayer_eq] at lower
    simp only [M.highestLayer_eq] at upper
    omega
  let dataIso : MoleculeDataIso first.molecule.data second.molecule.data := {
    incidenceIso := raw
    bounds_eq := firstTrace.allODeletion.bounds_eq.trans secondTrace.allODeletion.bounds_eq.symm
    atomLayer_map := fun atom => (layerValue second _).trans (layerValue first _).symm
    startLayer_map := fun line => (layerValue second _).trans (layerValue first _).symm
    finishLayer_map := fun line => by rw [firstRoots, secondRoots]; rfl
    linkEnds_map := fun link => by
      have bound := (Identity.equivFin link).isLt
      change (Identity.equivFin link).val < first.molecule.data.incidence.linkCount at bound
      omega }
  refine ⟨⟨dataIso, ?_⟩⟩
  intro line
  change second.molecule.labels (raw.lineEquiv line) = first.molecule.labels line
  rw [lineRead, secondTrace.label_allODeletion_lineEquiv, firstTrace.label_allODeletion_lineEquiv]
  change (definition510BaseLineLabeling base) (secondTrace.allODeletion.lineEquiv
    (secondTrace.allODeletion.lineEquiv.symm (firstTrace.allODeletion.lineEquiv line))) = _
  rw [Equiv.apply_symm_apply]

end ActualChronologicalCreation
end
end Boltzmann.HardSphere.Section5ActualAE.Topological
