module

public import Boltzmann.Estimates.Prop97ActualSourceFamilyQualification
public import Boltzmann.HardSphere.Proposition75InitialGainGeometricPlusIntegral

/-!
# The attained first-error image enters its original magnitude PLUS

The original selected empty-forest source keeps its physical width and literal
roots. Its finite-product root chart preserves volume, so the existing
Proposition 7.5 bounds the same whole geometric integral by its approved PLUS.
This is the first-error ingress for the class-rate consumer, not a numerical rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Prop97ActualFirstErrorImagePlusIngress

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Prop97ActualSourceFamilyQualification
open Section5FirstPieceInitialForestErrorSourceInjection Section5ChosenFirstErrorGeometricMajorant
open Section15StructuralEngine Section5FirstExceptionalSourceInjection
open Section5FirstExceptionalGeometricProduct
open Definition322323GeometricDynamicsIntegral
open Section5InitialGainGeometricMajorant Proposition75InitialGainGeometricPlusIntegral
open scoped NNReal ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}

private abbrev ingressAttainedSource (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :=
  firstErrorAttainedSource first rootCap target

private abbrev ingressAttainedSelected (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :=
  chosenSource first (ingressAttainedSource first rootCap target).1

private abbrev ingressAttainedSequence (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :=
  firstErrorSequence first (ingressAttainedSelected first rootCap target)

private abbrev ingressAttainedTerminal (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :=
  definition511FErrorRemark513ChosenNormalizedRepresentative
    (parameters.definition57ParametersAt ell) ell.1 s
    (ingressAttainedSelected first rootCap target).1

private theorem ingressAttainedPiece_read (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    ((ingressAttainedSequence first rootCap target).pieces (equation588FirstPositiveLayer ell)).1 =
      (ingressAttainedTerminal first rootCap target).1 := by
  rcases ell with ⟨level, bounds⟩
  change level = 1 at first
  subst level
  rfl

private theorem ingressAttainedAllFull (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    ∀ piece, ((ingressAttainedSequence first rootCap target).pieces piece).1.data.IsFull := by
  intro piece
  have same : piece = equation588FirstPositiveLayer ell := by
    apply Subtype.ext
    have bounds := Finset.mem_Icc.mp piece.2
    change piece.1 = 1
    omega
  subst piece
  rw [ingressAttainedPiece_read]
  exact (chosenSource_full_iff first (ingressAttainedSource first rootCap target).1).mpr
    (ingressAttainedSource first rootCap target).2

private def ingressAttainedWholeDeletion (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    AllODeletedCMolecule (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule.data :=
  section5FullSourceWholeDeletion (ingressAttainedSequence first rootCap target)
    (ingressAttainedAllFull first rootCap target)

private theorem ingressAttainedOriginalPairs_empty (first : ell.1 = 1)
    (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    (ingressAttainedSource first rootCap target).1.2.2.pairs = ∅ := rfl

private theorem ingressAttainedSelectedPairs_empty (first : ell.1 = 1)
    (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    (ingressAttainedSelected first rootCap target).2.2.1.pairs = ∅ := by
  change (ingressAttainedSource first rootCap target).1.2.2.pairs.image _ = ∅
  rw [ingressAttainedOriginalPairs_empty, Finset.image_empty]

private theorem ingressAttainedSelectedEdge_empty (first : ell.1 = 1)
    (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    IsEmpty (ingressAttainedSelected first rootCap target).2.2.1.Edge := by
  refine ⟨fun edge => ?_⟩
  have belongs : edge.1 ∈ (∅ : Finset _) := by
    simpa only [ingressAttainedSelectedPairs_empty first rootCap target] using edge.2
  exact Finset.notMem_empty _ belongs

private theorem ingressAttainedWholeLink_empty (first : ell.1 = 1)
    (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    IsEmpty (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule.data.incidence.Link := by
  rcases ell with ⟨level, bounds⟩
  change level = 1 at first
  subst level
  let selected := ingressAttainedSelected rfl rootCap target
  let structural := ingressAttainedSequence rfl rootCap target
  let terminal := ingressAttainedTerminal rfl rootCap target
  letI : IsEmpty selected.2.2.1.Edge := ingressAttainedSelectedEdge_empty rfl rootCap target
  refine ⟨fun link => ?_⟩
  exact isEmptyElim
    ((selected.2.2.1.linkEquivOfRealizes terminal.1 selected.2.2.2).symm
      (equation588CandidateRawLinkEquivFirstPieceLink structural link))

private def ingressAttainedRootRead (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (root : LabelConfiguration d (Finset.Icc 1 s)) :
    MoleculeRootConfiguration d (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule.data :=
  firstRootCoordinates (ingressAttainedSequence first rootCap target) first
    ((congrArg (fun M : LabeledMolecule => MoleculeRootConfiguration d M.data)
      (ingressAttainedPiece_read first rootCap target)).symm ▸
        rootConfigurationFromLabels (ingressAttainedTerminal first rootCap target).1
          (ingressAttainedTerminal first rootCap target).2.1.2.2.1 root)

private theorem ingressAttainedWholeMajorant_read (first : ell.1 = 1)
    (rootCap : s ≤ parameters.A ell.1) (hd : 2 ≤ d)
    (fA : ApproximateOneParticleDensity d)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) (head : Configuration d s) :
    firstErrorTargetWholeMajorant first hd parameters.epsilon_positive parameters.tau fA rootCap
      target.1 head =
      geometricUnsignedIntegral (ingressAttainedWholeDeletion first rootCap target) Identity.equivFin
        (actualFirstErrorAttainedRepresentative first rootCap target).2.1.1.1.symm.le
        hd parameters.epsilon_positive parameters.tau fA (fun _ => .near)
        (ingressAttainedRootRead first rootCap target ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  rw [firstErrorAttainedTargetWholeMajorant_read]
  unfold chosenFirstErrorWholeMajorant
  congr 1
  funext link
  exact False.elim ((ingressAttainedWholeLink_empty first rootCap target).false link)

private def ingressPaperTerminalRootChart (terminal : LabeledMolecule)
    (roots : terminal.labels.rootLabelSet terminal.data.layers = Finset.Icc 1 s) :
    Configuration d s ≃ᵐ MoleculeRootConfiguration d terminal.data :=
  let names : RootLine terminal.data.layers ≃ PaperParticleLabel s :=
    (LineLabeling.rootLineEquivRootLabelSet terminal).trans
      (Equiv.subtypeEquivRight (fun label => by rw [roots, paperParticleLabelSet]))
  let finiteNames := names.trans (paperParticleLabelEquivFin s)
  MeasurableEquiv.piCongrLeft (fun _ : RootLine terminal.data.layers => PhasePoint d)
    finiteNames.symm

private theorem ingressPaperTerminalRootChart_preserving (terminal : LabeledMolecule)
    (roots : terminal.labels.rootLabelSet terminal.data.layers = Finset.Icc 1 s) :
    MeasurePreserving (ingressPaperTerminalRootChart (d := d) terminal roots)
      (volume : Measure (Configuration d s))
      (volume : Measure (MoleculeRootConfiguration d terminal.data)) :=
  volume_measurePreserving_piCongrLeft _ _

private theorem ingressPaperTerminalRootChart_apply (terminal : LabeledMolecule)
    (roots : terminal.labels.rootLabelSet terminal.data.layers = Finset.Icc 1 s)
    (head : Configuration d s) :
    ingressPaperTerminalRootChart terminal roots head =
      rootConfigurationFromLabels terminal roots
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
  let names : RootLine terminal.data.layers ≃ PaperParticleLabel s :=
    (LineLabeling.rootLineEquivRootLabelSet terminal).trans
      (Equiv.subtypeEquivRight (fun label => by rw [roots, paperParticleLabelSet]))
  let finiteNames := names.trans (paperParticleLabelEquivFin s)
  change MeasurableEquiv.piCongrLeft
      (fun _ : RootLine terminal.data.layers => PhasePoint d) finiteNames.symm head =
    rootConfigurationFromLabels terminal roots
      ((paperConfigurationMeasurableEquiv d s).symm head)
  funext line
  have coordinate := MeasurableEquiv.piCongrLeft_apply_apply finiteNames.symm
    (β := fun _ : RootLine terminal.data.layers => PhasePoint d) head (finiteNames line)
  rw [Equiv.symm_apply_apply] at coordinate
  rw [coordinate]
  unfold rootConfigurationFromLabels
  rw [paperConfigurationMeasurableEquiv_symm_apply]
  rfl

private def ingressAttainedRootChart (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    Configuration d s ≃ᵐ MoleculeRootConfiguration d
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule.data := by
  rcases ell with ⟨level, bounds⟩
  change level = 1 at first
  subst level
  let structural := ingressAttainedSequence rfl rootCap target
  let terminal := ingressAttainedTerminal rfl rootCap target
  change Configuration d s ≃ᵐ MoleculeRootConfiguration d
    (equation588CandidateMoleculeData structural)
  exact (ingressPaperTerminalRootChart terminal.1 terminal.2.1.2.2.1).trans
    (firstRootCoordinates structural rfl)

private theorem ingressAttainedRootChart_preserving (first : ell.1 = 1)
    (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    MeasurePreserving (ingressAttainedRootChart (d := d) first rootCap target)
      (volume : Measure (Configuration d s))
      (volume : Measure (MoleculeRootConfiguration d
        (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule.data)) := by
  rcases ell with ⟨level, bounds⟩
  change level = 1 at first
  subst level
  let structural := ingressAttainedSequence rfl rootCap target
  let terminal := ingressAttainedTerminal rfl rootCap target
  have wholePreserving : MeasurePreserving (firstRootCoordinates structural rfl (d := d))
      (volume : Measure (MoleculeRootConfiguration d terminal.1.data))
      (volume : Measure (MoleculeRootConfiguration d
        (equation588CandidateMoleculeData structural))) :=
    volume_measurePreserving_piCongrLeft _ _
  change MeasurePreserving
    ((ingressPaperTerminalRootChart terminal.1 terminal.2.1.2.2.1).trans
      (firstRootCoordinates structural rfl)) volume volume
  exact wholePreserving.comp
    (ingressPaperTerminalRootChart_preserving terminal.1 terminal.2.1.2.2.1)

private theorem ingressAttainedRootChart_apply (first : ell.1 = 1)
    (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) (head : Configuration d s) :
    ingressAttainedRootChart first rootCap target head =
      ingressAttainedRootRead first rootCap target
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
  rcases ell with ⟨level, bounds⟩
  change level = 1 at first
  subst level
  let structural := ingressAttainedSequence rfl rootCap target
  let terminal := ingressAttainedTerminal rfl rootCap target
  change firstRootCoordinates structural rfl
      (ingressPaperTerminalRootChart terminal.1 terminal.2.1.2.2.1 head) =
    firstRootCoordinates structural rfl
      (rootConfigurationFromLabels terminal.1 terminal.2.1.2.2.1
        ((paperConfigurationMeasurableEquiv d s).symm head))
  rw [ingressPaperTerminalRootChart_apply]

/-- The attained original first-error root mass reaches its SAME full
approved magnitude PLUS, with the original root epsilon factor and empty gain. -/
theorem actualFirstErrorAttainedWhole_lintegral_le_fullPLUS
    (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    (∫⁻ head : Configuration d s,
      firstErrorTargetWholeMajorant first hd parameters.epsilon_positive parameters.tau
        (actualMeasurableLayerApproximation parameters hd two f0 finite) rootCap target.1 head) ≤
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        actualFirstErrorAttainedOriginalPlusMass first rootCap hd two f0 finite .near target := by
  classical
  rcases ell with ⟨level, bounds⟩
  change level = 1 at first
  subst level
  let representative := actualFirstErrorAttainedRepresentative rfl rootCap target
  let M := representative.1
  let deleted : AllODeletedCMolecule M.molecule.data :=
    ingressAttainedWholeDeletion rfl rootCap target
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let input := actualFirstErrorAttainedPhysicalInput rfl rootCap hd two f0 finite .near target
  have lowest : M.molecule.data.layers.bounds.ellLo = 1 := representative.2.1.1.1
  let chart : Configuration d s ≃ᵐ MoleculeRootConfiguration d M.molecule.data :=
    ingressAttainedRootChart rfl rootCap target
  have chartPreserving : MeasurePreserving chart volume volume :=
    ingressAttainedRootChart_preserving rfl rootCap target
  have gainRead : M.gain.factor d parameters.epsilon = 1 :=
    InitialGainSet.empty_factor M.molecule.data d parameters.epsilon
  have massRead :
      (∫⁻ head : Configuration d s,
        firstErrorTargetWholeMajorant rfl hd parameters.epsilon_positive parameters.tau
          fA rootCap target.1 head) =
        ∫⁻ root : MoleculeRootConfiguration d M.molecule.data,
          initialGainGeometricUnsignedIntegral M.gain deleted Identity.equivFin lowest.symm.le
            hd parameters.epsilon_positive parameters.tau fA (fun _ => .near) root := by
    calc
      _ = ∫⁻ head : Configuration d s,
          initialGainGeometricUnsignedIntegral M.gain deleted Identity.equivFin lowest.symm.le
            hd parameters.epsilon_positive parameters.tau fA (fun _ => .near) (chart head) := by
        apply lintegral_congr
        intro head
        rw [ingressAttainedWholeMajorant_read,
          initialGainGeometricUnsignedIntegral_eq, gainRead, ENNReal.ofReal_one, one_mul]
        exact congrArg (geometricUnsignedIntegral deleted Identity.equivFin lowest.symm.le
          hd parameters.epsilon_positive parameters.tau fA (fun _ => .near))
          (ingressAttainedRootChart_apply rfl rootCap target head).symm
      _ = _ := chartPreserving.lintegral_comp_emb chart.measurableEmbedding _
  have rootCount : Fintype.card (RootLine M.molecule.data.layers) = s := by
    rw [fintypeCard_rootLine]
    exact rootLineNumber_eq_of_rootLabelSet_eq_Icc M.molecule s representative.2.2.2
  have exponentRead :
      (((d - 1 : ℕ) : ℤ) * (Fintype.card (RootLine M.molecule.data.layers) : ℤ)) =
        ((s * (d - 1) : ℕ) : ℤ) := by
    rw [rootCount, Nat.cast_mul]
    ring
  let magnitude := fun state : Definition73RealAssociatedVariables d M.molecule.data.incidence =>
    ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels input.tau
        input.fA input.initialLinks) state)
  let J := M.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    input.full M.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon magnitude
  have scalarRead : ENNReal.ofReal (M.gain.factor d parameters.epsilon) * J =
      actualFirstErrorAttainedOriginalPlusMass rfl rootCap hd two f0 finite .near target := by
    change ENNReal.ofReal (M.gain.factor d parameters.epsilon) * J =
      M.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
        input.full M.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon
        (fun state => ENNReal.ofReal (M.gain.factor d parameters.epsilon) * magnitude state)
    dsimp only [J]
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_left_comm _ _ _
  have bound := proposition75_initialGainGeometricUnsignedIntegral_lintegral_le_fullPLUS
    M.molecule.wellFormed representative.2.2.1 lowest M.gain deleted Identity.equivFin
    hd parameters.epsilon_positive parameters.tau fA (fun _ => InitialLinkBoundaryConvention.near)
  rw [exponentRead, zpow_natCast] at bound
  change (∫⁻ root : MoleculeRootConfiguration d M.molecule.data,
    initialGainGeometricUnsignedIntegral M.gain deleted Identity.equivFin lowest.symm.le
      hd parameters.epsilon_positive parameters.tau fA (fun _ => InitialLinkBoundaryConvention.near) root) ≤
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      ENNReal.ofReal (M.gain.factor d parameters.epsilon) * J at bound
  have paid :
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
          ENNReal.ofReal (M.gain.factor d parameters.epsilon) * J =
        ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
          actualFirstErrorAttainedOriginalPlusMass rfl rootCap hd two f0 finite .near target := by
    rw [mul_assoc, scalarRead]
  exact massRead.trans_le (bound.trans_eq paid)

end
end Boltzmann.Estimates.Prop97ActualFirstErrorImagePlusIngress
