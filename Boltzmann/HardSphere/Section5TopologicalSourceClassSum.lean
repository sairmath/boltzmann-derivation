module

public import Boltzmann.HardSphere.Section5PhysicalSourceClassFinite
public import Boltzmann.HardSphere.Section5TopologicalSourceClassOperator

/-!
# The complete body source-class sum and its original raw fibers

The proved finite original source quotient makes the complete class-operator
family summable at every output for every density. On one physical output
conull set before all densities, this sum reads as the ABSOLUTELY summable
joint series over every original source class and every raw preimage of its
actual cluster product. Any section of the existing quotient gives the same
readback. This does not evaluate the Penrose sum as a truncated evolution
or perform the later root-label averaging.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- ALL physical raw preimages of the original source cluster product.
No geometric indicator or supported-preimage restriction enters this index. -/
def physicalSourceRawOutputFiber
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (output : Definition51FullConfiguration d N) :=
  let target := definition510Equation525PhysicalForget source
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  {initial : Definition51FullConfiguration d N //
    ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
      (definition57PhysicalClusterSubsets M boundary.toExactBoundary) tau.1 initial = output}

/-- The entire actual source-class operator family is summable at EVERY
output for EVERY density, by the proved finite original class carrier. -/
theorem physicalSourceClassOperators_summable :
    Definition57PointwiseSummableLinearOperatorFamily
      (physicalSourceClassOperator (N := N) (ell := ell) (s_le_N := s_le_N) hd positive two tau) := by
  letI := definition510PhysicalExtensionalSourceClass_finite (N := N) (ell := ell)
    (s_le_N := s_le_N) two
  intro density output
  exact Summable.of_finite

/-- The COMPLETE original physical source-class sum is a genuine linear
operator, with coefficient one for each original class and its full weight. -/
def physicalSourceClassSum : Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition57LinearOperatorSeries
    (physicalSourceClassOperator (N := N) (ell := ell) (s_le_N := s_le_N) hd positive two tau)
    (physicalSourceClassOperators_summable hd positive two tau)

/-- Any representative section of the EXISTING quotient reads the entire
class sum as the complete joint original raw series. One OUTPUT conull set
works before ALL densities; joint absolute summability is proved, not a
premise. This is section independence in the actual output-AE sense. -/
theorem ae_physicalSourceClassSum_eq_sectionRaw
    (representatives : Definition510Equation525PhysicalExtensionalSourceClass N ell s parameters s_le_N →
      Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (represents : ∀ sourceClass,
      definition510Equation525PhysicalExtensionalSourceClass (representatives sourceClass) = sourceClass) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun indexed : Σ sourceClass,
          physicalSourceRawOutputFiber hd positive tau (representatives sourceClass) output =>
            |physicalSourceWeight hd positive two tau.1 (representatives indexed.1) indexed.2.1 *
              density indexed.2.1|) ∧
        physicalSourceClassSum (ell := ell) (s_le_N := s_le_N) hd positive two tau density output =
          ∑' indexed : Σ sourceClass,
            physicalSourceRawOutputFiber hd positive tau (representatives sourceClass) output,
              physicalSourceWeight hd positive two tau.1 (representatives indexed.1) indexed.2.1 *
                density indexed.2.1 := by
  letI := definition510PhysicalExtensionalSourceClass_finite (N := N) (ell := ell)
    (s_le_N := s_le_N) two
  have each := ae_all_iff.mpr (fun sourceClass =>
    ae_physicalSourceClassOperator_eq_raw hd positive two tau (representatives sourceClass))
  filter_upwards [each] with output reads
  intro density
  let term := fun indexed : Σ sourceClass,
      physicalSourceRawOutputFiber hd positive tau (representatives sourceClass) output =>
        physicalSourceWeight hd positive two tau.1 (representatives indexed.1) indexed.2.1 *
          density indexed.2.1
  have absolute : Summable (fun indexed => |term indexed|) :=
    (summable_sigma_of_nonneg (fun indexed => abs_nonneg (term indexed))).mpr
      ⟨fun sourceClass => (reads sourceClass density).1, Summable.of_finite⟩
  have signed : Summable term := Summable.of_norm (by simpa only [Real.norm_eq_abs] using absolute)
  refine ⟨absolute, ?_⟩
  change (∑' sourceClass, physicalSourceClassOperator hd positive two tau sourceClass density output) =
    ∑' indexed, term indexed
  rw [signed.tsum_sigma]
  apply tsum_congr
  intro sourceClass
  have read := (reads sourceClass density).2
  rw [represents sourceClass] at read
  exact read

/-- The canonical quotient representatives need NO section premise. The
complete actual source-class sum reads as the absolutely summable original
joint raw series, on one output conull set before every density. -/
theorem ae_physicalSourceClassSum_eq_raw :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun indexed : Σ sourceClass :
          Definition510Equation525PhysicalExtensionalSourceClass N ell s parameters s_le_N,
          physicalSourceRawOutputFiber hd positive tau sourceClass.out output =>
            |physicalSourceWeight hd positive two tau.1 indexed.1.out indexed.2.1 * density indexed.2.1|) ∧
        physicalSourceClassSum (ell := ell) (s_le_N := s_le_N) hd positive two tau density output =
          ∑' indexed : Σ sourceClass :
            Definition510Equation525PhysicalExtensionalSourceClass N ell s parameters s_le_N,
            physicalSourceRawOutputFiber hd positive tau sourceClass.out output,
              physicalSourceWeight hd positive two tau.1 indexed.1.out indexed.2.1 * density indexed.2.1 := by
  exact ae_physicalSourceClassSum_eq_sectionRaw hd positive two tau (fun sourceClass => sourceClass.out)
    (fun sourceClass => Quotient.out_eq sourceClass)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
