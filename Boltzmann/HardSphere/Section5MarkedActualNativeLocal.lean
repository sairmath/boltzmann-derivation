module

public import Boltzmann.HardSphere.Section5MarkedActualOperatorReadback
public import Boltzmann.HardSphere.Section5CanonicalFiberMarginal
public import Boltzmann.HardSphere.Definition514MarkedInputOperatorProduct

/-!
# Native local operators for the original marked-input factorization

The full physical operator has exactly the existing native raw fibers at a
frozen complement. Its complete multiplier depends only on its own labels.
This identifies the actual operator used above with the native local linear
operator required by the existing equation-(5.42) input/product interface.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)
private abbrev whole := markedActualRootedOneLayer split small
private abbrev localM (part : Part split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (retained split small) Hprev part

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)


private abbrev localChart (part : Part split small Hprev) :=
  canonicalProductCoordinates (localM split small Hprev part)
    (markedActualComponentBounds split small Hprev roots part) d
private abbrev localFlow (part : Part split small Hprev) :=
  fun initial : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount =>
    geometricTrajectory (markedActualDeletion split small Hprev roots part) Identity.equivFin hd positive tau initial tau.1

/-- The same complete actual local multiplier in its native line coordinates. -/
def markedActualNativeLocalWeight (part : Part split small Hprev)
    (initial : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount) : ℝ :=
  markedActualComponentLocalWeight split small Hprev roots hd positive tau part
    ((localChart split small Hprev roots part).symm (initial, 0))

private theorem weight_read (part : Part split small Hprev)
    (initial : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount)
    (frozen : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N (localM split small Hprev part).molecule)) :
    markedActualComponentLocalWeight split small Hprev roots hd positive tau part
        ((localChart split small Hprev roots part).symm (initial, frozen)) =
      markedActualNativeLocalWeight split small Hprev roots hd positive tau part initial := by
  apply markedActualComponentLocalWeight_input_congr split small Hprev roots hd positive tau part
  intro label member
  obtain ⟨line, lineEq⟩ := ((localM split small Hprev part).molecule.labels.mem_labelSet label.1).mp member
  have physical : (⟨(localM split small Hprev part).molecule.labels line,
      markedActualComponentBounds split small Hprev roots part line⟩ : Definition46ParticleLabel N) = label :=
    Subtype.ext lineEq
  have inputRead (rest : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N (localM split small Hprev part).molecule)) :
      canonicalPhysicalInput (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part)
        ((localChart split small Hprev roots part).symm (initial, rest)) = initial :=
    (canonicalProductCoordinates_fst (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part)
      ((localChart split small Hprev roots part).symm (initial, rest))).symm.trans
      (congrArg Prod.fst ((localChart split small Hprev roots part).apply_symm_apply (initial, rest)))
  rw [← physical,
    ← canonicalPhysicalInput_line (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part)
      ((localChart split small Hprev roots part).symm (initial, frozen)) line,
    ← canonicalPhysicalInput_line (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part)
      ((localChart split small Hprev roots part).symm (initial, 0)) line,
    inputRead frozen, inputRead 0]

/-- The actual native local signed operator is linear on all real inputs;
its genuine finite fibers provide the required summability. -/
def markedActualNativeLocalOperator (part : Part split small Hprev) :
    Definition57LinearOperator (Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount) where
  toFun density := phaseFiberSumReal (localFlow split small Hprev roots hd positive tau part)
    (fun initial => markedActualNativeLocalWeight split small Hprev roots hd positive tau part initial * density initial)
  map_add' first second := by
    funext output
    have finite := finite_fiber_alexanderModifiedFlow hd positive
      (allOGeometricGoverning (markedActualDeletion split small Hprev roots part) Identity.equivFin tau) tau.1 output
    letI : Fintype {initial // localFlow split small Hprev roots hd positive tau part initial = output} := finite.fintype
    simp only [phaseFiberSumReal, tsum_fintype, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' scalar density := by
    funext output
    change phaseFiberSumReal _ (fun initial => _ * (scalar * density initial)) output = scalar * _
    unfold phaseFiberSumReal
    rw [← tsum_mul_left]
    apply tsum_congr
    intro initial
    exact mul_left_comm _ _ _

/-- The complete ambient component operator reads the exact native local
operator with the original frozen complement and coupled input. -/
theorem markedActualLocalOperator_native_read (part : Part split small Hprev)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) :
    markedActualLocalOperator split small Hprev roots hd positive tau part density output =
      markedActualNativeLocalOperator split small Hprev roots hd positive tau part
        (fun initial => density ((localChart split small Hprev roots part).symm
          (initial, (localChart split small Hprev roots part output).2)))
        (localChart split small Hprev roots part output).1 := by
  have original := canonicalOperator_fixedComplement (localM split small Hprev part)
    (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
    hd positive tau tau.1
    (fun initial => markedActualComponentLocalWeight split small Hprev roots hd positive tau part initial * density initial)
    (localChart split small Hprev roots part output).1 (localChart split small Hprev roots part output).2
  rw [(localChart split small Hprev roots part).symm_apply_apply] at original
  refine original.trans ?_
  apply tsum_congr
  intro initial
  exact congrArg (fun value => value * density ((localChart split small Hprev roots part).symm
    (initial.1, (localChart split small Hprev roots part output).2)))
    (weight_read split small Hprev roots hd positive tau part initial.1 _)

/-- The native local input is the already established original marked
component reader, with the literal physical line decoder. -/
theorem markedActualLocalInput_eq_componentRead (part : Part split small Hprev)
    (initial : Definition51FullConfiguration d N) :
    canonicalPhysicalInput (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part) initial =
      definition514ComponentConfigurationAt (retained split small) Hprev d Identity.equivFin part Identity.equivFin
        (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial) := by
  funext particle
  change initial ⟨(localM split small Hprev part).molecule.labels (Identity.equivFin.symm particle), _⟩ =
    initial ⟨(retained split small).1.labels
      (definition514ComponentLineEmbedding (retained split small) Hprev part (Identity.equivFin.symm particle)), _⟩
  apply congrArg initial
  apply Subtype.ext
  exact (definition514ComponentLineEmbedding_label (retained split small) Hprev part (Identity.equivFin.symm particle)).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
