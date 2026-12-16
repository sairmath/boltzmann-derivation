module

public import Boltzmann.HardSphere.Section5FirstExceptionalGeometricProduct
public import Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorSourceInjection

/-!
# The chosen first-error source at the original literal paper roots

The actual forest-attachment source selects its existing normalized error
representative. Its sole structural piece is that very representative.
Apply the proved one-piece geometric product bound and pull the native root
conull set back to the literal Icc roots. No class or weight is replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ChosenFirstErrorGeometricMajorant

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FirstPieceInitialForestErrorSourceInjection
open Section15StructuralEngine Section5FirstExceptionalSourceInjection
open Section5FirstExceptionalGeometricProduct Section5GeometricCSourceWeight
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (first : ell.1 = 1)
  (source : Source (parameters.definition57ParametersAt ell) ell.1 s)

private abbrev chosen := chosenSource first source
private abbrev representative := definition511FErrorRemark513ChosenNormalizedRepresentative
  (parameters.definition57ParametersAt ell) ell.1 s (chosen first source).1
private abbrev sequence := firstErrorSequence first (chosen first source)
private abbrev piece := equation588FirstPositiveLayer ell
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData (sequence first source)
private abbrev oldRepresentative := definition511FErrorRemark513ChosenNormalizedRepresentative
  (parameters.definition57ParametersAt ell) ell.1 s source.1.1

private theorem piece_read : ((sequence first source).pieces piece).1 = (representative first source).1 := by
  rcases ell with ⟨level, levelGood⟩
  change level = 1 at first
  subst level
  rfl

variable (full : (oldRepresentative source).1.data.IsFull)

include full in
private theorem allFull : ∀ index, ((sequence first source).pieces index).1.data.IsFull := by
  intro index
  have same : index = piece (ell := ell) := by
    apply Subtype.ext
    have bounds := Finset.mem_Icc.mp index.2
    change index.1 = 1
    omega
  subst index
  rw [piece_read]
  exact (chosenSource_full_iff first source).mpr full

/-- The genuine canonical deletion of the sole actual chosen source piece,
read on the SAME chosen normalized representative used by the PAPER row. -/
def chosenFirstErrorDeletion : AllODeletedCMolecule (representative first source).1.data :=
  (congrArg LabeledMolecule.data (piece_read first source)) ▸
    section5FullSourcePieceDeletion (sequence first source) (allFull first source full) piece

private def rootRead {d : ℕ} (root : LabelConfiguration d (Finset.Icc 1 s)) :
    MoleculeRootConfiguration d (whole first source) :=
  firstRootCoordinates (sequence first source) first
    ((congrArg (fun M : LabeledMolecule => MoleculeRootConfiguration d M.data)
      (piece_read first source)).symm ▸
      rootConfigurationFromLabels (representative first source).1
        (representative first source).2.1.2.2.1 root)

private def linkBoundary
    (boundary : (chosen first source).2.2.1.Edge → InitialLinkBoundaryConvention) :
    (whole first source).incidence.Link → InitialLinkBoundaryConvention := by
  rcases ell with ⟨level, levelGood⟩
  change level = 1 at first
  subst level
  exact fun link => boundary (((chosen rfl source).2.2.1.linkEquivOfRealizes
    (representative rfl source).1 (chosen rfl source).2.2.2).symm
      (Section15StructuralEngine.equation588CandidateRawLinkEquivFirstPieceLink (sequence rfl source) link))

/-- Existing whole-candidate geometric Q integral with the original literal
root and the exact chosen forest boundary pulled through the actual link map. -/
def chosenFirstErrorWholeMajorant {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundary : (chosen first source).2.2.1.Edge → InitialLinkBoundaryConvention)
    (root : LabelConfiguration d (Finset.Icc 1 s)) : ℝ≥0∞ :=
  geometricUnsignedIntegral
    (section5FullSourceWholeDeletion (sequence first source) (allFull first source full))
    Identity.equivFin (by exact le_rfl) hd positive tau fA (linkBoundary first source full boundary)
    (rootRead first source root)

private theorem literalRoot_preserving (d : ℕ) :
    MeasurePreserving
      (rootConfigurationFromLabels (d := d) (representative first source).1
        (representative first source).2.1.2.2.1)
      (volume : Measure (LabelConfiguration d (Finset.Icc 1 s)))
      (volume : Measure (MoleculeRootConfiguration d (representative first source).1.data)) := by
  let M := (representative first source).1
  let names := (LineLabeling.rootLineEquivRootLabelSet M).trans
    (Equiv.subtypeEquivRight (fun label => by rw [(representative first source).2.1.2.2.1]))
  let chart := MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) names.symm
  have read : rootConfigurationFromLabels (d := d) M (representative first source).2.1.2.2.1 = chart := by
    funext root line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply names.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) root (names line)
    rw [Equiv.symm_apply_apply] at coordinate
    exact coordinate.symm
  rw [read]
  exact volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) names.symm

/-- The exact chosen positive row in the first PAPER error majorant is
bounded by the same whole-Q candidate. ONE original Icc-root conull set
precedes all original densities and every chosen-forest boundary. -/
theorem ae_chosenFirstErrorSource_geometric_whole_majorant
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : LabelConfiguration d (Finset.Icc 1 s) ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : (chosen first source).2.2.1.Edge → InitialLinkBoundaryConvention),
        ENNReal.ofReal (associatedIntegralEpsilonFactor d (representative first source).1.data epsilon) *
          (∫⁻ nonroot : MoleculeNonrootConfiguration d (representative first source).1.data,
            ENNReal.ofReal (geometricUnsignedOperator (chosenFirstErrorDeletion first source full)
              Identity.equivFin hd positive tau
              (sourceInput (representative first source).1 (chosen first source).2.1.1
                (chosen first source).2.1.2 (fun point => |fA 0 point|)
                (initialForestInput (chosen first source).2.2.1 epsilon fA boundary))
              (assembleMoleculeConfiguration Identity.equivFin
                (rootConfigurationFromLabels (representative first source).1
                  (representative first source).2.1.2.2.1 root, nonroot)))) ≤
        chosenFirstErrorWholeMajorant first source full hd positive tau fA boundary root := by
  rcases ell with ⟨level, levelGood⟩
  change level = 1 at first
  subst level
  have structural := ae_firstLayer_sourceIntegral_whole_majorant (sequence rfl source) rfl
    (chosen rfl source).2.2.1 (chosen rfl source).2.2.2 (allFull rfl source full) hd positive tau
  have pulled := (literalRoot_preserving rfl source d).quasiMeasurePreserving.ae structural
  filter_upwards [pulled] with root bound
  intro fA boundary
  let input := sourceInput (representative rfl source).1 (chosen rfl source).2.1.1
    (chosen rfl source).2.1.2 (fun point => |fA 0 point|)
    (initialForestInput (chosen rfl source).2.2.1 epsilon fA boundary)
  let rootCoordinates := rootConfigurationFromLabels (representative rfl source).1
    (representative rfl source).2.1.2.2.1 root
  let nativeRow : ℝ≥0∞ := ENNReal.ofReal
    (associatedIntegralEpsilonFactor d (representative rfl source).1.data epsilon) *
    ∫⁻ nonroot : MoleculeNonrootConfiguration d (representative rfl source).1.data,
      ENNReal.ofReal (geometricUnsignedOperator
        (section5FullSourcePieceDeletion (sequence rfl source) (allFull rfl source full) piece)
        Identity.equivFin hd positive tau input
        (assembleMoleculeConfiguration Identity.equivFin (rootCoordinates, nonroot)))
  let actualBoundary := fun link => boundary
    (((chosen rfl source).2.2.1.linkEquivOfRealizes (representative rfl source).1
      (chosen rfl source).2.2.2).symm
      (Section15StructuralEngine.equation588CandidateRawLinkEquivFirstPieceLink (sequence rfl source) link))
  let wholeRow : ℝ≥0∞ := geometricUnsignedIntegral
    (section5FullSourceWholeDeletion (sequence rfl source) (allFull rfl source full))
    Identity.equivFin (by exact le_rfl) hd positive tau fA actualBoundary
    (firstRootCoordinates (sequence rfl source) rfl rootCoordinates)
  have nativeBound := bound fA boundary
  change nativeRow ≤ wholeRow at nativeBound
  change nativeRow ≤ wholeRow
  exact nativeBound

end
end Boltzmann.HardSphere.Section5ChosenFirstErrorGeometricMajorant
