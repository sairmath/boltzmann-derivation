module

public import Boltzmann.Molecule.Section15RootPaddingTime
public import Boltzmann.Molecule.Section15RootPaddingWord

/-!
# Original word clocks on the selected padded component

Source: (5.96) and the absolute time domain (7.5). The clock reads the
original event index through the canonical component restriction, then
through the genuine spectator-padding atom equivalence. Parent order is
proved from that SAME event order. For an actual one-layer history whose
original events lie strictly in (0,tau), the padded local events still lie
there, and their explicitly translated absolute clocks satisfy (7.5).

The next actual-history client derives the local event-window premise
from regularity, query <= tau and pointwise noncollision at zero. Neither
an associated reduction indicator nor a terminal splice is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical ComponentRestrictionConstruction
open scoped NNReal

variable {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (eventTime : Fin word.length → ℝ≥0)
  (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)
  (chronological : StrictMono eventTime) (particle : Fin N)

local notation "source" => physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded
local notation "wf" => physicalCollisionWordMoleculeData_wellFormed word ell ellPositive tau eventTime bounded chronological
local notation "owner" => RawIncidence.moleculeComponentOfLine (physicalCollisionWordRawIncidence word)
  (MoleculeData.WellFormed.lineEndWellFormed wf) (physicalCollisionWordLineEquivIdentity word particle)
local notation "actual" => canonicalComponentRestrictionRealization wf (Singleton.singleton owner)
local notation "component" => section15WordComponentLabeledMolecule word ell ellPositive tau eventTime bounded chronological particle
local notation "noLinks" => section15WordComponentLabeledMolecule_noLinks word ell ellPositive tau eventTime bounded chronological particle

/-- The SAME actual clock after reading the original retained event. -/
def section15WordComponentLocalTime : (component).data.incidence.Atom → ℝ≥0 :=
  fun atom => eventTime ((physicalCollisionWordAtomEquivIdentity word).symm
    ((actual).atomEquiv.symm atom).1)

theorem section15WordComponentLocalTime_original
    (atom : ComponentRestrictionAtom (source) {owner}) :
    section15WordComponentLocalTime word ell ellPositive tau eventTime bounded chronological particle
      ((actual).atomEquiv atom) =
        eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom.1) := by
  simp only [section15WordComponentLocalTime, Equiv.symm_apply_apply]

/-- An actual component parent bond decodes to an original parent bond,
and hence to strictly ordered original event indices. -/
theorem section15WordComponentLocalTime_parent
    (parent child : (component).data.incidence.Atom)
    (related : (component).data.incidence.Parent parent child) :
    section15WordComponentLocalTime word ell ellPositive tau eventTime bounded chronological particle child <
      section15WordComponentLocalTime word ell ellPositive tau eventTime bounded chronological particle parent := by
  rcases related with ⟨edge, via⟩
  have oldVia := ((actual).parentVia_iff ((actual).edgeEquiv.symm edge)
    ((actual).atomEquiv.symm parent) ((actual).atomEquiv.symm child)).mp
      (by simpa only [Equiv.apply_symm_apply, section15WordComponentLabeledMolecule,
        section15WordComponentData] using via)
  exact chronological (physicalCollisionWordRawIncidence_eventIndex_lt_of_parent word _ _
    ⟨_, oldVia⟩)

theorem section15WordComponentLocalTime_window
    (window : ∀ event, eventTime event ∈ Set.Ioo 0 tau.1)
    (atom : (component).data.incidence.Atom) :
    section15WordComponentLocalTime word ell ellPositive tau eventTime bounded chronological particle atom ∈
      Set.Ioo 0 tau.1 := window _

/-- Exact unchanged local event clock on the actual padded component. -/
def section15WordComponentRootPaddingLocalTime (outputLayer s : ℕ) :
    (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded chronological
      particle outputLayer s).data.incidence.Atom → ℝ≥0 :=
  section15RootPaddingLocalTime (component) outputLayer (paperParticleLabelSet s) (noLinks)
    (section15WordComponentLocalTime word ell ellPositive tau eventTime bounded chronological particle)

theorem section15WordComponentRootPaddingLocalTime_window (outputLayer s : ℕ)
    (window : ∀ event, eventTime event ∈ Set.Ioo 0 tau.1)
    (atom : (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded
      chronological particle outputLayer s).data.incidence.Atom) :
    section15WordComponentRootPaddingLocalTime word ell ellPositive tau eventTime bounded
      chronological particle outputLayer s atom ∈ Set.Ioo 0 tau.1 := by
  exact section15RootPaddingLocalTime_window (component) outputLayer (paperParticleLabelSet s)
    (noLinks) _ tau.1 (section15WordComponentLocalTime_window word ell ellPositive tau eventTime
      bounded chronological particle window) atom

/-- The LOCAL associated layer window contains the SAME physical event. -/
theorem section15WordComponentRootPaddingLocalTime_associated_window (outputLayer s : ℕ)
    (window : ∀ event, eventTime event ∈ Set.Ioo 0 tau.1)
    (atom : (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded
      chronological particle outputLayer s).data.incidence.Atom) :
    section15WordComponentRootPaddingLocalTime word ell ellPositive tau eventTime bounded
      chronological particle outputLayer s atom ∈
        associatedLayerTimeWindow
          (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded
            chronological particle outputLayer s).data tau.1
          ((section15WordComponentRootPadding word ell ellPositive tau eventTime bounded
            chronological particle outputLayer s).data.layers.atomLayer atom) := by
  simp only [section15WordComponentRootPadding, section15RootPadding_associatedLayerTimeWindow]
  have bounds := section15WordComponentRootPaddingLocalTime_window word ell ellPositive tau
    eventTime bounded chronological particle outputLayer s window atom
  exact ⟨bounds.1.le, bounds.2.le⟩

/-- The literal (7.5) tuple has the printed absolute-layer translation,
while preserving every original local atom time. -/
theorem section15WordComponentRootPaddingAbsoluteTime_mem_domain (outputLayer s : ℕ)
    (window : ∀ event, eventTime event ∈ Set.Ioo 0 tau.1) :
    (fun atom => ((outputLayer : ℝ) - 1) * (tau.1 : ℝ) +
      (section15WordComponentRootPaddingLocalTime word ell ellPositive tau eventTime bounded
        chronological particle outputLayer s atom : ℝ)) ∈
      definition73RealAssociatedTimeDomain
        (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded
          chronological particle outputLayer s).data.layers tau :=
  section15RootPaddingAbsoluteTime_mem_domain (component) outputLayer (paperParticleLabelSet s)
    (noLinks) tau _
    (section15WordComponentLocalTime_window word ell ellPositive tau eventTime bounded chronological
      particle window)
    (section15WordComponentLocalTime_parent word ell ellPositive tau eventTime bounded chronological particle)

end
end Boltzmann.Molecule
