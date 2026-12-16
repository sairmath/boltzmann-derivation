module

public import Boltzmann.HardSphere.Proposition72FiniteCodeCarrier
public import Boltzmann.HardSphere.Proposition72CutSequenceAtRoot
public import Boltzmann.HardSphere.Proposition72CodeLayerIndices
public import Boltzmann.Molecule.LayerCutLifespanBridges

/-!
# Actual original cuts in the complete finite layer-code family

The numerical profiles are read from the original source at the literal
physical index. All finite layer codes share one uniform complete line
bound P. The actual presentations map into exactly those code-dependent
canonical carriers; their root and terminal-label readbacks are exact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- The bounded actual-cut reader retains its entire actual incidence code. -/
theorem proposition72ActualBoundedLayerCode_readback (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (roots : M.data.Definition320ClauseBAt M.wellFormed layer)
    (P : ℕ) (lines : (M.data.layers.linesOccurringAt layer).card ≤ P) :
    (proposition72ActualBoundedLayerCode M layer roots P lines).realized.1 =
      proposition72ActualCutIncidenceCode M layer := by
  unfold proposition72ActualBoundedLayerCode
  exact proposition72BoundedLayerCodeOfPresentation_readback _ _ _ _ _ _ _ _ _

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

private abbrev physical (k : PositiveCumulantLayerIndex ell.1) :=
  layerCutSourcePhysicalLayer parameters ell M representative k

/-- Original atom count in each literal physical layer. -/
def proposition72OriginalAtomProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  (M.data.layers.atomsAt (physical parameters ell M representative k)).card

/-- Original nonnegative recollision count in each literal physical layer. -/
def proposition72OriginalExtraProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  (M.layerRecollisionNumber (physical parameters ell M representative k)).toNat

/-- Original crossing count in each literal physical layer. -/
def proposition72OriginalRootProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  M.layerCrossingNumber (physical parameters ell M representative k)

variable (P : ℕ) (lineBound : M.data.incidence.lineCount ≤ P)

include lineBound in
private theorem occurringBound (k : PositiveCumulantLayerIndex ell.1) :
    (M.data.layers.linesOccurringAt (physical parameters ell M representative k)).card ≤ P := by
  have bound := Finset.card_le_univ
    (M.data.layers.linesOccurringAt (physical parameters ell M representative k))
  rw [Identity.card] at bound
  exact bound.trans lineBound

/-- The full actual finite incidence-code family at the ORIGINAL profile,
with every complete line carrier bounded by the same P. -/
def proposition72ActualFiniteLayerFamily :
    Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
      (proposition72OriginalAtomProfile parameters ell M representative)
      (proposition72OriginalExtraProfile parameters ell M representative)
      (proposition72OriginalRootProfile parameters ell M representative) P :=
  fun k => proposition72ActualBoundedLayerCode M (physical parameters ell M representative k)
    (representative.2.2.2.2.1 _) P (occurringBound parameters ell M representative P lineBound k)

/-- Each finite code has exactly the original actual incidence code used
by the complete labeled reconstruction, with unchanged original indices. -/
theorem proposition72ActualFiniteLayerFamily_readback (k : PositiveCumulantLayerIndex ell.1) :
    ((proposition72ActualFiniteLayerFamily parameters ell M representative P lineBound) k).realized.1 =
      proposition72ActualCutIncidenceCode M (physical parameters ell M representative k) :=
  proposition72ActualBoundedLayerCode_readback _ _ _ _ _

/-- The actual original cut in precisely the realized code fiber selected
by the finite family, not a fresh finite enumeration coordinate. -/
def proposition72ActualFinitePresentation (k : PositiveCumulantLayerIndex ell.1) :
    Proposition72PresentationOfCode
      ((proposition72ActualFiniteLayerFamily parameters ell M representative P lineBound) k).realized :=
  ⟨proposition72ActualCutPresentation M (physical parameters ell M representative k),
    (proposition72ActualFiniteLayerFamily_readback parameters ell M representative P lineBound k).symm⟩

/-- The actual coordinate root subset has exactly the original s_layer. -/
theorem proposition72ActualFinitePresentation_roots_card (k : PositiveCumulantLayerIndex ell.1) :
    (proposition72ActualFinitePresentation parameters ell M representative P lineBound k).roots.card =
      proposition72OriginalRootProfile parameters ell M representative k := by
  rw [Proposition72PresentationOfCode.roots_card]
  exact M.data.layerCutLayerData_rootLineNumber M.wellFormed
    (physical parameters ell M representative k) _

/-- All original initial links fit the first finite code's canonical pair
carrier with the same original initial-support budget s0. -/
theorem proposition72ActualFinitePresentation_first_links_card_le :
    (proposition72ActualFinitePresentation parameters ell M representative P lineBound
      (proposition72FirstLayer ell)).links.card ≤ M.initialLinkParticleNumber := by
  rw [Proposition72PresentationOfCode.links_card]
  change M.data.layerCutInitialLinkCount (physical parameters ell M representative (proposition72FirstLayer ell)) ≤ _
  rw [M.data.layerCutInitialLinkCount_of_one _ rfl]
  exact proposition72OriginalLinkCount_le_initialSupport M representative.1 representative.2.2.2.2.2.1.2

/-- The terminal actual finite presentation has the same literal original
root-label fiber H, using the existing terminal cut-root theorem. -/
theorem proposition72ActualFinitePresentation_terminal_rootSet
    {H : Finset ℕ} (rootSet : M.labels.rootLabelSet M.data.layers = H) :
    (proposition72ActualFinitePresentation parameters ell M representative P lineBound
      (equation587TerminalPositiveLayer ell)).1.molecule.labels.rootLabelSet
        (proposition72ActualFinitePresentation parameters ell M representative P lineBound
          (equation587TerminalPositiveLayer ell)).1.molecule.data.layers = H :=
  (proposition72CutSequenceAtRoot parameters ell M representative rootSet).terminalPiece_rootLabelSet_eq

end
end Boltzmann.HardSphere
