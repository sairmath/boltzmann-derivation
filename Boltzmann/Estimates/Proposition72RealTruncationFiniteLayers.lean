module

public import Boltzmann.HardSphere.Proposition72TruncationCutCode
public import Boltzmann.HardSphere.Proposition72FiniteCodeCarrier
public import Boltzmann.HardSphere.Proposition72CodeLayerIndices
public import Boltzmann.Estimates.Section10RealScaleTruncationSize
public import Boltzmann.Estimates.Proposition72RealScaleCanonicalLineCap
public import Boltzmann.Molecule.LayerCutLifespanBridges

/-!
# Original real truncation layers in the unchanged full finite carrier

Only the original source's endpoint equalities identify physical indices.
All actual exceptional and lower cuts enter the existing complete incidence
code, with the common line cap proved from the original real scales. Every
profile coordinate and complete root/initial-link carrier is retained.
No top regularity or full-code reconstruction premise is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

/-- Literal last physical index without any auxiliary regular-source caps. -/
def proposition72LastLayer {L : ℕ} (ell : PositiveCumulantLayerIndex L) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨ell.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ell.2).1, le_rfl⟩⟩

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)

namespace RealScaleTruncationFClauses

/-- The same positive physical index, using only the original endpoints. -/
def physicalLayer (k : PositiveCumulantLayerIndex ell.1) : AtomLayer M.data.layers.bounds :=
  ⟨k.1, by rw [source.lowest, source.highest]; exact k.2⟩

/-- All original physical layers, without changing any index or multiplicity. -/
def physicalLayerEquiv : PositiveCumulantLayerIndex ell.1 ≃ AtomLayer M.data.layers.bounds where
  toFun := source.physicalLayer
  invFun layer := ⟨layer.1, Finset.mem_Icc.mpr
    ⟨source.lowest.symm.trans_le layer.lower_le, layer.le_upper.trans_eq source.highest⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The last common index is precisely the original exceptional top. -/
theorem physicalLayer_terminal :
    source.physicalLayer (proposition72LastLayer ell) = M.data.layers.bounds.top :=
  Subtype.ext source.highest.symm

/-- The first common index is precisely the original initial layer. -/
theorem physicalLayer_first :
    source.physicalLayer (proposition72FirstLayer ell) = M.data.layers.bounds.bottom :=
  Subtype.ext source.lowest.symm

/-- The exact atom, original rank and crossing coordinates of every cut. -/
def atomProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  (M.data.layers.atomsAt (source.physicalLayer k)).card

def extraProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  (M.layerRecollisionNumber (source.physicalLayer k)).toNat

def rootProfile (k : PositiveCumulantLayerIndex ell.1) : ℕ :=
  M.layerCrossingNumber (source.physicalLayer k)

/-- The profile counts each original atom exactly once. -/
theorem atomProfile_sum : (∑ k, source.atomProfile k) = M.data.incidence.atomCount := by
  calc
    _ = ∑ layer, (M.data.layers.atomsAt layer).card :=
      Fintype.sum_equiv source.physicalLayerEquiv _ _ (fun _ => rfl)
    _ = _ := M.data.atomCount_eq_sum_card_atomsAt.symm

/-- The profile retains the original Definition-7.1 budget, including the
same initial-link support and every original physical crossing/rank. -/
theorem profile_rho :
    M.initialLinkParticleNumber + (∑ k, source.extraProfile k) + (∑ k, source.rootProfile k) =
      M.definition71Rho := by
  have roots : (∑ k, source.rootProfile k) = ∑ layer, M.layerCrossingNumber layer :=
    Fintype.sum_equiv source.physicalLayerEquiv _ _ (fun _ => rfl)
  have extra : (∑ k, source.extraProfile k) = ∑ layer, (M.layerRecollisionNumber layer).toNat :=
    Fintype.sum_equiv source.physicalLayerEquiv _ _ (fun _ => rfl)
  rw [roots, extra]
  unfold LabeledMolecule.definition71Rho
  omega

variable (dimension : 1 ≤ scales.dimension)
variable (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)

include dimension small in
private theorem occurringBound (k : PositiveCumulantLayerIndex ell.1) :
    (M.data.layers.linesOccurringAt (source.physicalLayer k)).card ≤ scales.proposition72LineCap := by
  have count := Finset.card_le_univ (M.data.layers.linesOccurringAt (source.physicalLayer k))
  rw [Identity.card] at count
  exact count.trans (RealScaleTruncationFClauses.lineCount_le_floor_log_pow
    scales dimension Gamma small ell M source)

/-- Actual full incidence codes of every original cut, with the line cap
DERIVED from the real source rather than supplied to this final reader. -/
def finiteLayerFamily : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
    source.atomProfile source.extraProfile source.rootProfile scales.proposition72LineCap :=
  fun k => proposition72TruncationActualBoundedLayerCode source (source.physicalLayer k)
    scales.proposition72LineCap (source.occurringBound dimension small k)

/-- Every coordinate still reads the original existing cut incidence code. -/
theorem finiteLayerFamily_readback (k : PositiveCumulantLayerIndex ell.1) :
    ((source.finiteLayerFamily dimension small) k).realized.1 =
      proposition72ActualCutIncidenceCode M (source.physicalLayer k) :=
  proposition72TruncationActualBoundedLayerCode_readback _ _ _ _

/-- The actual cut, in the SAME code-dependent canonical line carrier. -/
def finitePresentation (k : PositiveCumulantLayerIndex ell.1) :
    Proposition72PresentationOfCode ((source.finiteLayerFamily dimension small) k).realized :=
  ⟨proposition72ActualCutPresentation M (source.physicalLayer k),
    (source.finiteLayerFamily_readback dimension small k).symm⟩

/-- The canonical root subset has exactly the original crossing cardinal. -/
theorem finitePresentation_roots_card (k : PositiveCumulantLayerIndex ell.1) :
    (source.finitePresentation dimension small k).roots.card = source.rootProfile k := by
  rw [Proposition72PresentationOfCode.roots_card]
  exact M.data.layerCutLayerData_rootLineNumber M.wellFormed (source.physicalLayer k) _

/-- Every original initial link is charged to the SAME original s0, using
the already proved initial-forest count and the actual bottom cut. -/
theorem finitePresentation_first_links_card_le :
    (source.finitePresentation dimension small (proposition72FirstLayer ell)).links.card ≤
      M.initialLinkParticleNumber := by
  rw [Proposition72PresentationOfCode.links_card]
  change M.data.layerCutInitialLinkCount (source.physicalLayer (proposition72FirstLayer ell)) ≤ _
  rw [M.data.layerCutInitialLinkCount_of_one _ rfl]
  exact proposition72OriginalLinkCount_le_initialSupport M source.lowest source.initialForest

/-- The actual terminal presentation keeps exactly the literal root labels. -/
theorem finitePresentation_terminal_rootSet {H : Finset ℕ}
    (rootSet : M.labels.rootLabelSet M.data.layers = H) :
    (source.finitePresentation dimension small (proposition72LastLayer ell)).1.molecule.labels.rootLabelSet
      (source.finitePresentation dimension small (proposition72LastLayer ell)).1.molecule.data.layers = H := by
  change (M.layerCut (source.physicalLayer (proposition72LastLayer ell))).labels.rootLabelSet
    (M.layerCut (source.physicalLayer (proposition72LastLayer ell))).data.layers = H
  rw [source.physicalLayer_terminal, M.layerCut_rootLabelSet,
    M.data.layers.linesCrossingAt_top_eq_rootLines]
  exact rootSet

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
