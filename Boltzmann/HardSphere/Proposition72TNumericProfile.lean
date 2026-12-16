module

public import Boltzmann.HardSphere.Proposition72SingletonCoordinates
public import Boltzmann.HardSphere.ExactDefinition320TFinite

/-!
# The original T numerical profile

The existing exact-T source has its literal singleton layer, no initial
links and exactly one root. These prove s0=0, s=1 and rho=1+R for the
ORIGINAL Definition-7.1 readers. The direct original singleton incidence
code therefore uses exactly the fixed atom number and rho-1 extra edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- Absence of raw initial links forces the original initial support to vanish. -/
theorem proposition72InitialSupport_eq_zero_of_noLinks (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) : M.initialLinkParticleNumber = 0 := by
  letI : IsEmpty M.data.incidence.Link := Fintype.card_eq_zero_iff.mp (by
    simpa only [Identity.card] using noLinks)
  unfold LabeledMolecule.initialLinkParticleNumber
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro line _ linked
  obtain ⟨link, _⟩ := linked
  exact isEmptyElim link

variable {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
variable (source : MoleculeData.ExactIsTRepresentative parameters M)

include source

/-- The unique original root gives exactly one original crossing at top. -/
theorem proposition72T_crossing_eq_one :
    M.layerCrossingNumber M.data.layers.bounds.top = 1 :=
  source.2.2.2.1.topLayerCrossingCard_eq_one

/-- The original Definition-7.1 budget is exactly one plus the original
sole-layer recollision count; the initial term is zero, not suppressed. -/
theorem proposition72T_rho :
    M.definition71Rho = 1 + (M.layerRecollisionNumber M.data.layers.bounds.top).toNat := by
  letI : Unique (AtomLayer M.data.layers.bounds) :=
    ⟨⟨M.data.layers.bounds.top⟩, fun layer => source.layer_eq_top layer⟩
  unfold LabeledMolecule.definition71Rho
  rw [proposition72InitialSupport_eq_zero_of_noLinks M source.2.2.1]
  simp only [Finset.univ_unique, Finset.sum_singleton, Nat.zero_add]
  exact congrArg (fun s => s + (M.layerRecollisionNumber M.data.layers.bounds.top).toNat)
    (proposition72T_crossing_eq_one source)

/-- The zero-budget case is impossible for the original T family. -/
theorem proposition72T_rho_positive : 1 ≤ M.definition71Rho := by
  rw [proposition72T_rho source]
  omega

/-- Direct original singleton presentation at the literal T physical index. -/
def proposition72TPresentation : Proposition72SingleLayerPresentation :=
  proposition72SingletonPresentation M (source.1.trans source.2.1.symm)

/-- All original T empty edges fit the single original root budget. -/
theorem proposition72TPresentation_empty_le_one :
    (proposition72TPresentation source).incidenceCode.2 ≤ 1 :=
  (proposition72SingletonPresentation_empty_le_crossing M (source.1.trans source.2.1.symm)
    source.2.2.2.2.2.1).trans_eq (proposition72T_crossing_eq_one source)

/-- The exact-T actual bounded incidence reader stores the unchanged
original total atom number, rho-1 extra edges and all original empty edges. -/
def proposition72TBoundedLayerCode (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) : Proposition72BoundedLayerCode totalAtoms (rho - 1) 1 P :=
  proposition72BoundedLayerCodeOfPresentation (proposition72TPresentation source) totalAtoms (rho - 1) 1 P
    ((proposition72SingletonPresentation_atoms M (source.1.trans source.2.1.symm)).trans atoms)
    (by
      have profile := proposition72T_rho source
      have read := proposition72SingletonPresentation_extra M (source.1.trans source.2.1.symm)
      change (proposition72TPresentation source).incidenceCode.1.2.1 = _ at read
      omega)
    (proposition72TPresentation_empty_le_one source) lines

/-- The bounded T incidence reader retains the whole original actual code. -/
theorem proposition72TBoundedLayerCode_readback (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) :
    (proposition72TBoundedLayerCode source totalAtoms rho P atoms budget lines).realized.1 =
      (proposition72TPresentation source).incidenceCode :=
  proposition72BoundedLayerCodeOfPresentation_readback _ _ _ _ _ _ _ _ _

end
end Boltzmann.HardSphere
