module

public import Boltzmann.Estimates.Section6InitialGainCodeRecovery
public import Boltzmann.Estimates.Section6InitialGainFiniteCode
public import Boltzmann.Estimates.Section6InitialGainPhysicalCode
public import Boltzmann.Estimates.Section6InitialGainProfile

/-!
# Actual gain-source recovery from the packed finite code

The packed initial slot is a finite encoding only. Its off-diagonal filter
is supplied to the original physical-molecule decoder; the diagonal filter
records the separate actual gain set. The actual physical reader produces
both readbacks, with the unchanged total initial support as the slot budget.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainPackedRecovery

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Molecule.Section10
open Section6InitialGainFiniteCode Section6InitialGainCodeRecovery
noncomputable section

/-- Remove finite gain markers before using the physical link decoder.
All layer, root, matching, and terminal-label coordinates remain identical. -/
def erasedCode {Index Interface : Type*} {m R s : Index → ℕ} {P s0 : ℕ}
    {lower upper : Interface → Index} {first last : Index} {H : Finset ℕ}
    (packed : Proposition72FullCodeChoices Index Interface m R s P
      lower upper first last s0 H) :
    Proposition72FullCodeChoices Index Interface m R s P
      lower upper first last s0 H :=
  ⟨packed.1, packed.2.1, packed.2.2.1,
    ⟨decodeLinks packed.2.2.2.1.1,
      (Finset.card_filter_le _ _).trans packed.2.2.2.1.2⟩,
    packed.2.2.2.2⟩

private def packOldInput {Index Interface : Type*} {m R s : Index → ℕ}
    {P oldS0 newS0 : ℕ} {lower upper : Interface → Index}
    {first last : Index} {H : Finset ℕ}
    (old : Proposition72FullCodeChoices Index Interface m R s P
      lower upper first last oldS0 H)
    (initial : InitialData (old.1 first).realized newS0) :
    FullCodeInput Index Interface m R s P lower upper first last newS0 H :=
  ⟨old.1, old.2.1, old.2.2.1, initial, old.2.2.2.2⟩

section Recovery
variable {scales : RealScaleSequence}
variable {ell : PositiveCumulantLayerIndex scales.layers}
variable {m R s : PositiveCumulantLayerIndex ell.1 → ℕ} {P s0 : ℕ} {H : Finset ℕ}

/-- The original decoder sees only physical links. The gain readback is
a distinct finite set on its same canonical first-layer line carrier. -/
structure PackedRealization
    (packed : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) m R s P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) s0 H)
    {decorated : InitialGainMolecule}
    (geometry : Proposition72LayeredCodeGeometry ell decorated.molecule) : Prop where
  physical : TruncationFullCodeRealization (erasedCode packed) geometry
  gains : gainCoordinates decorated geometry physical =
    decodeGain packed.2.2.2.1.1

/-- One packed code recovers the full original molecule and its actual
selected gains, through the existing decoder of its erased physical code. -/
def initialGainIso
    {packed : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) m R s P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) s0 H}
    {source target : InitialGainMolecule}
    {sourceGeometry : Proposition72LayeredCodeGeometry ell source.molecule}
    {targetGeometry : Proposition72LayeredCodeGeometry ell target.molecule}
    (left : PackedRealization packed sourceGeometry)
    (right : PackedRealization packed targetGeometry) : InitialGainMoleculeIso source target :=
  Section6InitialGainCodeRecovery.initialGainIso left.physical right.physical
    (left.gains.trans right.gains.symm)

private theorem physicalRealization_of_links
    {oldS0 newS0 : ℕ}
    {old : Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) m R s P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) oldS0 H}
    {decorated : InitialGainMolecule}
    {geometry : Proposition72LayeredCodeGeometry ell decorated.molecule}
    (realization : TruncationFullCodeRealization old geometry)
    (initial : InitialData (old.1 (proposition72FirstLayer ell)).realized newS0)
    (sameLinks : initial.links = old.2.2.2.1.1) :
    TruncationFullCodeRealization
      (erasedCode (Section6InitialGainFiniteCode.fullCode (packOldInput old initial)))
      geometry where
  rootSet := realization.rootSet
  incidence := realization.incidence
  roots := realization.roots
  initialLinks := realization.initialLinks.trans
    (sameLinks.symm.trans (initialCode_links initial).symm)
  matchingGraphs := realization.matchingGraphs
  terminalLabels := realization.terminalLabels

end Recovery

section Actual
variable {scales : RealScaleSequence}
variable {ell : PositiveCumulantLayerIndex scales.layers}
variable {decorated : InitialGainMolecule} {P : ℕ} {H : Finset ℕ}
variable (source : Section6InitialGainPhysicalCode.Input ell decorated P)
variable (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H)

private theorem actualFirstForest :
    (source.finitePresentation (proposition72FirstLayer ell)).1.molecule.data.BottomInitialLinkGraphIsForest
      (source.finitePresentation (proposition72FirstLayer ell)).1.molecule.wellFormed := by
  change (decorated.molecule.layerCut
    (source.geometry.physicalLayer (proposition72FirstLayer ell))).data.BottomInitialLinkGraphIsForest
      (decorated.molecule.layerCut
        (source.geometry.physicalLayer (proposition72FirstLayer ell))).wellFormed
  rw [source.geometry.physicalLayer_first]
  exact (decorated.molecule.data.layerCutBottomInitialLinkGraphIsForest_iff
    decorated.molecule.wellFormed).mp source.initialForest

private def actualInitialData :
    InitialData ((source.fullCode rootSet).1 (proposition72FirstLayer ell)).realized
      decorated.initialSupportParticleNumber where
  links := (source.fullCode rootSet).2.2.2.1.1
  gain := gainCoordinates decorated source.geometry (source.fullCode_realization rootSet)
  noDiag := by
    change ∀ pair ∈ (source.finitePresentation (proposition72FirstLayer ell)).links,
      ¬ pair.IsDiag
    exact presentationLinks_not_isDiag
      (source.finitePresentation (proposition72FirstLayer ell)) rfl
      (actualFirstForest source)
  size := by
    rw [gainCoordinates_card, decorated.initialSupportParticleNumber_eq]
    exact Nat.add_le_add_right (source.fullCode rootSet).2.2.2.1.2 _

/-- The actual physical reader supplies all old coordinates and both
initial sets. Its budget is the original corrected H0 cardinality. -/
def actualCodeInput : FullCodeInput
    (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    source.atomProfile source.extraProfile source.rootProfile P
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell)
    decorated.initialSupportParticleNumber H :=
  packOldInput (source.fullCode rootSet) (actualInitialData source rootSet)

/-- Pack only the finite initial payload of the same actual source. -/
def actualPackedCode : Proposition72FullCodeChoices
    (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    source.atomProfile source.extraProfile source.rootProfile P
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell)
    decorated.initialSupportParticleNumber H :=
  Section6InitialGainFiniteCode.fullCode (actualCodeInput source rootSet)

private theorem actualPhysicalRealization :
    TruncationFullCodeRealization (erasedCode (actualPackedCode source rootSet))
      source.geometry :=
  physicalRealization_of_links (source.fullCode_realization rootSet)
    (actualInitialData source rootSet) rfl

/-- Both packed readbacks are produced from the actual source, so the
recovery interface adds no assumption about a reconstructed molecule. -/
theorem actualPackedRealization :
    PackedRealization (actualPackedCode source rootSet) source.geometry where
  physical := actualPhysicalRealization source rootSet
  gains := by
    change _ = decodeGain (initialCode (actualInitialData source rootSet)).1
    exact (initialCode_gain (actualInitialData source rootSet)).symm

end Actual
end
end Boltzmann.Estimates.Section6InitialGainPackedRecovery
