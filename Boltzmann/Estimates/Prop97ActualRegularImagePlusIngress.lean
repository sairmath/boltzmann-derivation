module

public import Boltzmann.Estimates.Prop97ActualSourceFamilyQualification
public import Boltzmann.HardSphere.Proposition75InitialGainGeometricPlusIntegral

/-!
# The actual regular image enters its original magnitude PLUS

The original attained-source root integral is transported by the already
proved terminal-label chart and then bounded by the existing Proposition 7.5.
The right side reuses the published actual input with its gain inside the
whole collision integral exactly once. This supplies the geometric ingress
needed by the actual regular class rate; it does not produce that rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Prop97ActualRegularImagePlusIngress

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperSum
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainFullSourceHistoryCoordinates Section5InitialGainGeometricMajorant
open Section5FullSourcePaperHistory Section15StructuralEngine
open Section5ActualMeasurableLayerApproximation Proposition75InitialGainGeometricPlusIntegral
open Prop97ActualSourceFamilyQualification
open scoped ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ} {d : ℕ}

/-- The actual regular whole-image root mass reaches the SAME selected
source's full approved magnitude PLUS. P7.5 preserves the physical width,
literal roots and original gain, with the root epsilon factor kept outside. -/
theorem actualRegularImageWhole_lintegral_le_fullPLUS
    (cap : H.card ≤ parameters.A ell.1) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (target : ↥(fullSourceTargetImage cap)) :
    (∫⁻ root : LabelConfiguration d H,
      fullSourceImageWholeGeometricMajorant cap hd parameters.epsilon_positive parameters.tau
        (actualMeasurableLayerApproximation parameters hd two f0 finite)
        (fun _ _ _ => convention) target root) ≤
      ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
        actualRegularImageFullPLUS cap hd two f0 finite convention target := by
  classical
  -- This is the identical literal choice expression used by the private
  -- sourceForImage in WholeSum, not a different quotient representative.
  let choice : FullSource parameters ell H := Classical.choose (Finset.mem_image.mp target.2)
  let representative := fullSourceImageRepresentative cap target
  let M := representative.1
  let source := Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) choice.1
  let structural := Section15StructuralSequence.ofRegular source
  let deleted : AllODeletedCMolecule M.molecule.data :=
    section5FullSourceWholeDeletion structural choice.2
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let input := actualRegularImagePhysicalInput cap hd two f0 finite convention target
  have lowest : M.molecule.data.layers.bounds.ellLo = 1 := representative.2.1.1
  let chart : LabelConfiguration d H ≃ᵐ MoleculeRootConfiguration d M.molecule.data :=
    fullSourceLiteralRootChart choice.1
  have chartPreserving : MeasurePreserving chart volume volume :=
    measurePreserving_fullSourceLiteralRootChart choice.1
  have massRead :
      (∫⁻ root : LabelConfiguration d H,
        fullSourceImageWholeGeometricMajorant cap hd parameters.epsilon_positive parameters.tau
          fA (fun _ _ _ => convention) target root) =
        ∫⁻ root : MoleculeRootConfiguration d M.molecule.data,
          initialGainGeometricUnsignedIntegral M.gain deleted Identity.equivFin lowest.symm.le
            hd parameters.epsilon_positive parameters.tau fA (fun _ => convention) root := by
    -- The constant original forest boundary is still constant after the
    -- genuine initialGainSourceBoundary identity enumeration.
    change (∫⁻ root : LabelConfiguration d H,
      initialGainGeometricUnsignedIntegral M.gain deleted Identity.equivFin lowest.symm.le
        hd parameters.epsilon_positive parameters.tau fA (fun _ => convention) (chart root)) = _
    exact chartPreserving.lintegral_comp_emb chart.measurableEmbedding _
  have rootCount : Fintype.card (RootLine M.molecule.data.layers) = H.card := by
    rw [fintypeCard_rootLine, ← M.molecule.labels.card_rootLabelSet, representative.2.2.2]
  have exponentRead :
      (((d - 1 : ℕ) : ℤ) * (Fintype.card (RootLine M.molecule.data.layers) : ℤ)) =
        ((H.card * (d - 1) : ℕ) : ℤ) := by
    rw [rootCount, Nat.cast_mul]
    ring
  let magnitude := fun state : Definition73RealAssociatedVariables d M.molecule.data.incidence =>
    ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullProofPlusMagnitudeInput input.full input.lowest input.labels input.tau
        input.fA input.initialLinks) state)
  let J := M.molecule.wellFormed.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    input.full M.molecule.wellFormed.linePathWellFormed input.presentations parameters.epsilon magnitude
  have scalarRead : ENNReal.ofReal (M.gain.factor d parameters.epsilon) * J =
      actualRegularImageFullPLUS cap hd two f0 finite convention target := by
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
    hd parameters.epsilon_positive parameters.tau fA (fun _ => convention)
  rw [exponentRead, zpow_natCast] at bound
  change (∫⁻ root : MoleculeRootConfiguration d M.molecule.data,
    initialGainGeometricUnsignedIntegral M.gain deleted Identity.equivFin lowest.symm.le
      hd parameters.epsilon_positive parameters.tau fA (fun _ => convention) root) ≤
    ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
      ENNReal.ofReal (M.gain.factor d parameters.epsilon) * J at bound
  have paid :
      ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
          ENNReal.ofReal (M.gain.factor d parameters.epsilon) * J =
        ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
          actualRegularImageFullPLUS cap hd two f0 finite convention target := by
    rw [mul_assoc, scalarRead]
  exact massRead.trans_le (bound.trans_eq paid)

end
end Boltzmann.Estimates.Prop97ActualRegularImagePlusIngress
