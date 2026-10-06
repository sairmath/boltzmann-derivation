module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalEquation517Source
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPostL1Series

/-!
# Strict physical source coherence for a local actual-error sector

For a normalized no-link exact-error molecule `M` with `p` particle lines
and a tail count `k`, this file places the literal representative `M` in the
strict physical retained quotient at ambient particle number `p + k`.  The
retained actual-error operator is then taken directly from the concrete
equation-(5.25)/(5.26) source of equation (5.36), including its genuine
quotient-level discarded-complement fiber.

Only the analytic data not supplied by that source remain in the local
boundary: a full-carrier unsigned block, universal summability of the
complementary flow, and the Definition-1.6(7) `O1` estimate against their
composition.  In particular, the `O1` estimate is still an explicit
boundary; it is not derived in this file.  No independent pair-operator
family, retained operator, or substitute complement fiber is introduced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ## The literal normalized retained representative -/

/-- The root count of an exact-error molecule fits in every shifted ambient
carrier consisting of its particle lines followed by `k` tail particles. -/
theorem definition536Equation517PhysicalActualError_rootCount_le_ambient
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s) (k : ℕ) :
    s ≤ M.1.data.incidence.lineCount + k := by
  have rootLabels :
      M.1.labels.rootLabelSet M.1.data.layers = Finset.Icc 1 s :=
    M.2.1.2.2.1
  have rootCount_le_particleLineNumber :
      s ≤ M.1.data.incidence.particleLineNumber :=
    rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
      M.1 s rootLabels
  rw [M.1.data.incidence.particleLineNumber_eq_lineCount] at rootCount_le_particleLineNumber
  omega

/-- The literal normalized no-link exact-error molecule as a strict physical
retained representative in the ambient sector `p + k`.

Normalization supplies the physical-label bound.  The no-link certificate
upgrades the source-exact error predicate to the strict physical predicate. -/
def definition536Equation517PhysicalActualErrorRetainedRepresentative
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (noLinks : M.1.data.incidence.linkCount = 0) (k : ℕ) :
    Definition510Equation517PhysicalRetainedRepresentative
      (M.1.data.incidence.lineCount + k) ell s parameters := by
  refine ⟨M.1, ⟨Or.inr ⟨M.2, noLinks⟩, ?_⟩⟩
  intro label label_mem
  rw [normalized] at label_mem
  have bounds := Finset.mem_Icc.mp label_mem
  apply Finset.mem_Icc.mpr
  constructor
  · exact bounds.1
  · rw [M.1.data.incidence.particleLineNumber_eq_lineCount] at bounds
    omega

@[simp]
theorem
    definition536Equation517PhysicalActualErrorRetainedRepresentative_val
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (noLinks : M.1.data.incidence.linkCount = 0) (k : ℕ) :
    (definition536Equation517PhysicalActualErrorRetainedRepresentative
      M normalized noLinks k).1 = M.1 :=
  rfl

/-- The strict physical retained error class represented literally by `M`.
The quotient is the existing all-physical-label-preserving quotient used by
the source expansion. -/
def definition536Equation517PhysicalActualErrorRetainedClass
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (noLinks : M.1.data.incidence.linkCount = 0) (k : ℕ) :
    Definition510Equation517PhysicalErrorRetainedClass
      (M.1.data.incidence.lineCount + k) ell s parameters := by
  let retained :=
    definition536Equation517PhysicalActualErrorRetainedRepresentative
      M normalized noLinks k
  refine ⟨definition510Equation517PhysicalRetainedClass retained, ?_⟩
  exact
    (definition510Equation517PhysicalRetainedClassIsError_mk retained).2
      ⟨M.2, noLinks⟩

@[simp]
theorem definition536Equation517PhysicalActualErrorRetainedClass_val
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (noLinks : M.1.data.incidence.linkCount = 0) (k : ℕ) :
    (definition536Equation517PhysicalActualErrorRetainedClass
        M normalized noLinks k).1 =
      definition510Equation517PhysicalRetainedClass
        (definition536Equation517PhysicalActualErrorRetainedRepresentative
          M normalized noLinks k) :=
  rfl

/-! ## The remaining local analytic boundary -/

/-- The remaining data needed to turn one strict physical source into the
local actual-error sector used after equation (5.38).

The unsigned block is an explicit parameter so that this structure remains
proof-valued.  The actual-error operator is not a parameter: it is exactly
the retained operator of `source` at the literal strict physical class of
`M`.  The final field is the still-unproved Definition-1.6(7) analytic
boundary. -/
structure Definition536Equation517PhysicalActualErrorSectorBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k))
    (unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k))) : Prop where
  complementFlowSummable :
    Definition510Equation517ComplementFlowUniversallySummable
      (family.truncated (M.1.data.incidence.lineCount + k))
      M.1 parameters.tau
  actualErrorOperator_O1_physicalMajorant :
    Definition16OperatorO1
      (source.physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k))
      (unsignedBlock.comp
        (definition510Equation517ComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau complementFlowSummable))

namespace Definition536Equation517PhysicalActualErrorSectorBoundary

/-- Construct the operative local actual-error sector.  Its actual operator
is the strict physical source operator by construction, while the unsigned
majorant and its `O1` estimate remain exactly the supplied analytic
boundary. -/
def toActualErrorSector
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {support : Definition538Equation517ActualErrorPhysicalSupport M}
    {k : ℕ}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k))}
    (boundary : Definition536Equation517PhysicalActualErrorSectorBoundary
      M support k source unsignedBlock) :
    Definition538Equation517ActualErrorSector data i family M k where
  normalized := support.1
  noLinks := support.2
  actualErrorOperator :=
    source.physicalRetainedActualErrorOperator
      (definition536Equation517PhysicalActualErrorRetainedClass
        M support.1 support.2 k)
  unsignedBlock := unsignedBlock
  complementFlowSummable := boundary.complementFlowSummable
  actualErrorOperator_O1_physicalMajorant :=
    boundary.actualErrorOperator_O1_physicalMajorant

@[simp]
theorem toActualErrorSector_actualErrorOperator
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {support : Definition538Equation517ActualErrorPhysicalSupport M}
    {k : ℕ}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)}
    {unsignedBlock : Definition57LinearOperator
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k))}
    (boundary : Definition536Equation517PhysicalActualErrorSectorBoundary
      M support k source unsignedBlock) :
    boundary.toActualErrorSector.actualErrorOperator =
      source.physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k) :=
  rfl

end Definition536Equation517PhysicalActualErrorSectorBoundary

/-! ## A coherent family obtained from ambient physical sources -/

/-- A concrete strict physical source at every ambient particle number for
which the root count fits. -/
abbrev Definition536Equation517PhysicalAmbientSourceFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i) :=
  (N : ℕ) → (s_le_N : s ≤ N) →
    Definition536Equation517PhysicalAmbientSourceData
      data i family N s_le_N

/-- The full-carrier unsigned block selected at each supported molecule and
tail count.  It remains separate from the strict physical source because its
later equation-(5.32) identification is an additional analytic/geometric
statement. -/
abbrev Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    (_data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) :=
  (M : Definition57ExactFError
    (parameters.definition57ParametersAt i) (i.1 + 1) s) →
  Definition538Equation517ActualErrorPhysicalSupport M →
  (k : ℕ) →
  Definition57LinearOperator
    (Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k))

/-- The pointwise analytic boundary needed by the family constructor below.
It adds no source or operator choices beyond `sources` and `unsignedBlocks`. -/
def Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i) : Prop :=
  ∀ (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ),
    Definition536Equation517PhysicalActualErrorSectorBoundary
      M support k
        (sources (M.1.data.incidence.lineCount + k)
          (definition536Equation517PhysicalActualError_rootCount_le_ambient
            M k))
        (unsignedBlocks M support k)

/-- Restrict ambient equation-(5.36) sources to the literal strict physical
retained class of each supported exact-error representative.  The result has
the precise local-sector shape required by the post-`L1` construction. -/
def definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks) :
    Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family :=
  fun M support k ↦
    (boundaries M support k).toActualErrorSector

@[simp]
theorem
    definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource_actualErrorOperator
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    (definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
        sources unsignedBlocks boundaries M support k).actualErrorOperator =
      (sources (M.1.data.incidence.lineCount + k)
        (definition536Equation517PhysicalActualError_rootCount_le_ambient
          M k)).physicalRetainedActualErrorOperator
        (definition536Equation517PhysicalActualErrorRetainedClass
          M support.1 support.2 k) :=
  rfl

end

end Boltzmann.HardSphere
