module

public import Boltzmann.Molecule.Definition73TopOutputInsertion

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: measurable carrier for compatible local output insertion

To push a local outgoing-phase kernel into the associated phase variables, we
first need a carrier on which the proposed ordered outgoing pair is compatible
with the supplied fixed-end parameters.  This file uses the exact subtype of

`(outgoing phase pair) x (original star-edge phase configuration)`

cut out by C330's fixed-output compatibility predicate.  It then packages the
C330 update as a measurable map from that subtype into the exact fixed-phase
fiber.  The map reads back the requested outgoing coordinates and leaves every
unrelated star coordinate unchanged.

No measure is assigned to the compatibility subtype here, and no
measure-preservation or pushforward identity is asserted.  In particular,
this does not restrict a local kernel to the subtype, compose updates at
different atoms, resolve shared-bond compatibility, or construct the global
product of atom distributions.
-/

namespace Boltzmann.Molecule

open MeasureTheory Classical

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## Exact compatible source carrier -/

/-- Ambient data for inserting one local output: the proposed ordered pair
and the pre-existing integrated star-edge phase configuration. -/
abbrev Definition73OutgoingStarAmbient (d : ℕ) (M : RawIncidence) :=
  (PhasePoint d × PhasePoint d) ×
    Definition73StarPhaseConfiguration d M

/-- The measurable-set presentation of the fixed-compatible local-output
carrier inside the ambient output-pair/star-configuration product. -/
def compatibleOutgoingStarSet {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Set (Definition73OutgoingStarAmbient d M) :=
  {source |
    presentation.Definition73OutgoingPairCompatibleWithFixed
      zFixed source.1}

/-- The exact carrier on which a local outgoing pair can be inserted while
the supplied fixed-end parameters remain fixed. -/
abbrev Definition73CompatibleOutgoingStarSource {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :=
  presentation.compatibleOutgoingStarSet zFixed

/-- The compatibility locus is measurable in the ambient product.  Depending
on the two literal top-edge forms, it is the intersection of zero, one, or two
measurable equality fibers. -/
theorem measurableSet_compatibleOutgoingStarSet {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    MeasurableSet (presentation.compatibleOutgoingStarSet zFixed) := by
  by_cases hfirst :
      M.portEdge presentation.topFirst ∈ M.fixedEndEdges
  · by_cases hsecond :
        M.portEdge presentation.topSecond ∈ M.fixedEndEdges
    · have hfirstMeas : MeasurableSet
          {source : Definition73OutgoingStarAmbient d M |
            source.1.1 =
              zFixed ⟨M.portEdge presentation.topFirst, hfirst⟩} :=
        measurableSet_eq_fun
          (measurable_fst.comp measurable_fst) measurable_const
      have hsecondMeas : MeasurableSet
          {source : Definition73OutgoingStarAmbient d M |
            source.1.2 =
              zFixed ⟨M.portEdge presentation.topSecond, hsecond⟩} :=
        measurableSet_eq_fun
          (measurable_snd.comp measurable_fst) measurable_const
      convert hfirstMeas.inter hsecondMeas using 1
      ext source
      simp [compatibleOutgoingStarSet,
        Definition73OutgoingPairCompatibleWithFixed, hfirst, hsecond]
    · have hfirstMeas : MeasurableSet
          {source : Definition73OutgoingStarAmbient d M |
            source.1.1 =
              zFixed ⟨M.portEdge presentation.topFirst, hfirst⟩} :=
        measurableSet_eq_fun
          (measurable_fst.comp measurable_fst) measurable_const
      convert hfirstMeas using 1
      ext source
      simp [compatibleOutgoingStarSet,
        Definition73OutgoingPairCompatibleWithFixed, hfirst, hsecond]
  · by_cases hsecond :
        M.portEdge presentation.topSecond ∈ M.fixedEndEdges
    · have hsecondMeas : MeasurableSet
          {source : Definition73OutgoingStarAmbient d M |
            source.1.2 =
              zFixed ⟨M.portEdge presentation.topSecond, hsecond⟩} :=
        measurableSet_eq_fun
          (measurable_snd.comp measurable_fst) measurable_const
      convert hsecondMeas using 1
      ext source
      simp [compatibleOutgoingStarSet,
        Definition73OutgoingPairCompatibleWithFixed, hfirst, hsecond]
    · convert MeasurableSet.univ using 1
      ext source
      simp [compatibleOutgoingStarSet,
        Definition73OutgoingPairCompatibleWithFixed, hfirst, hsecond]

/-- The subtype coercion is a measurable embedding because the exact
compatibility locus is measurable.  This is the explicit bridge between the
named compatible carrier and its ambient pair/star representation. -/
theorem measurableEmbedding_compatibleOutgoingStarSource_val {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    MeasurableEmbedding
      ((↑) : presentation.Definition73CompatibleOutgoingStarSource zFixed →
        Definition73OutgoingStarAmbient d M) :=
  MeasurableEmbedding.subtype_coe
    (presentation.measurableSet_compatibleOutgoingStarSet zFixed)

/-- For a full molecule the compatible locus is the whole ambient
output-pair/star carrier. -/
theorem compatibleOutgoingStarSet_eq_univ_of_full {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    presentation.compatibleOutgoingStarSet zFixed = Set.univ := by
  ext source
  simp only [Set.mem_univ, iff_true]
  exact presentation.outgoingPairCompatibleWithFixed_of_full hfull
    zFixed source.1

/-- Under fullness, every ambient output-pair/star tuple has a canonical
proof that it belongs to the compatible subtype. -/
def compatibleOutgoingStarSourceOfFull {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73OutgoingStarAmbient d M) :
    presentation.Definition73CompatibleOutgoingStarSource zFixed :=
  ⟨source,
    presentation.outgoingPairCompatibleWithFixed_of_full hfull
      zFixed source.1⟩

/-- For a full molecule, the ambient pair/star carrier and the compatible
subtype are measurably equivalent.  This is a carrier bridge only; it does
not assert that any measure is preserved. -/
def fullOutgoingStarAmbientMeasurableEquivCompatible {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Definition73OutgoingStarAmbient d M ≃ᵐ
      presentation.Definition73CompatibleOutgoingStarSource zFixed where
  toEquiv :=
    { toFun := presentation.compatibleOutgoingStarSourceOfFull hfull zFixed
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  measurable_toFun := measurable_id.subtype_mk
  measurable_invFun := measurable_subtype_coe

@[simp]
theorem fullOutgoingStarAmbientMeasurableEquivCompatible_apply_val {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hfull : M.IsFull)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73OutgoingStarAmbient d M) :
    (presentation.fullOutgoingStarAmbientMeasurableEquivCompatible hfull
      zFixed source).1 = source :=
  rfl

/-! ## Literal projections from the compatible subtype -/

/-- The proposed ordered local output carried by a compatible source. -/
def compatibleOutgoingPair {d : ℕ}
    {presentation : M.Definition73AtomBranchPresentation atom}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    PhasePoint d × PhasePoint d :=
  source.1.1

/-- The original integrated phase configuration carried by a compatible
source, before inserting the proposed local output. -/
def compatibleOriginalStarPhase {d : ℕ}
    {presentation : M.Definition73AtomBranchPresentation atom}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    Definition73StarPhaseConfiguration d M :=
  source.1.2

/-- The subtype proof is exactly C330's fixed-output compatibility witness. -/
theorem compatibleOutgoingPair_compatible {d : ℕ}
    {presentation : M.Definition73AtomBranchPresentation atom}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    presentation.Definition73OutgoingPairCompatibleWithFixed
      zFixed (compatibleOutgoingPair source) :=
  source.2

@[simp]
theorem compatibleOutgoingPair_apply {d : ℕ}
    {presentation : M.Definition73AtomBranchPresentation atom}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    compatibleOutgoingPair source = source.1.1 :=
  rfl

@[simp]
theorem compatibleOriginalStarPhase_apply {d : ℕ}
    {presentation : M.Definition73AtomBranchPresentation atom}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    compatibleOriginalStarPhase source = source.1.2 :=
  rfl

/-- Reading the proposed output pair from the compatible subtype is
measurable. -/
theorem measurable_compatibleOutgoingPair {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable
      (compatibleOutgoingPair (presentation := presentation)
        (zFixed := zFixed)) := by
  exact measurable_fst.comp measurable_subtype_coe

/-- Reading the original star phase configuration from the compatible
subtype is measurable. -/
theorem measurable_compatibleOriginalStarPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable
      (compatibleOriginalStarPhase (presentation := presentation)
        (zFixed := zFixed)) := by
  exact measurable_snd.comp measurable_subtype_coe

/-! ## Measurable insertion into the exact fixed fiber -/

/-- Apply C330's compatibility-gated update to the star block carried by the
source. -/
def insertedCompatibleStarPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    Definition73StarPhaseConfiguration d M :=
  presentation.insertOutgoingStarPhase hpath zFixed
    (compatibleOutgoingPair source) (compatibleOutgoingPair_compatible source)
    (compatibleOriginalStarPhase source)

/-- The compatibility-gated star insertion is measurable on its exact
subtype carrier.  This proves only measurability, not preservation of any
measure. -/
theorem measurable_insertedCompatibleStarPhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable (presentation.insertedCompatibleStarPhase hpath zFixed) := by
  unfold insertedCompatibleStarPhase compatibleOutgoingPair
    compatibleOriginalStarPhase insertOutgoingStarPhase
    definition73UpdateStarPhaseAtRawEdge
  refine measurable_pi_lambda _ fun edge ↦ ?_
  by_cases hsecond :
      edge.1 = M.portEdge presentation.topSecond
  · simp [hsecond]
    fun_prop
  · by_cases hfirst :
        edge.1 = M.portEdge presentation.topFirst
    · simp [hfirst, presentation.topEdge_ne hpath]
      fun_prop
    · simp [hsecond, hfirst]
      fun_prop

/-- Glue the updated star block to the supplied fixed parameters and retain
the exact proof that the resulting all-edge tuple lies in the fixed fiber. -/
def insertCompatibleOutgoingIntoFixedFiber {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    presentation.Definition73CompatibleOutgoingStarSource zFixed →
      Definition73FixedPhaseFiber d M zFixed :=
  fun source ↦
    ⟨definition73GlueFixedPhase d M zFixed
        (presentation.insertedCompatibleStarPhase hpath zFixed source),
      definition73GlueFixedPhase_agrees d M zFixed
        (presentation.insertedCompatibleStarPhase hpath zFixed source)⟩

/-- The local insertion into the exact fixed fiber is measurable. -/
theorem measurable_insertCompatibleOutgoingIntoFixedFiber {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable
      (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed) := by
  exact ((measurable_definition73GlueFixedPhase d M zFixed).comp
    (presentation.measurable_insertedCompatibleStarPhase hpath zFixed)).subtype_mk

/-- Forgetting the fixed-fiber proof exposes exactly the glued updated star
configuration. -/
@[simp]
theorem insertCompatibleOutgoingIntoFixedFiber_val {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
      source).1 =
      definition73GlueFixedPhase d M zFixed
        (presentation.insertedCompatibleStarPhase hpath zFixed source) :=
  rfl

/-- The insertion map lands pointwise in the supplied fixed-parameter fiber. -/
theorem insertCompatibleOutgoingIntoFixedFiber_agrees {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    Definition73AgreesWithFixed d M zFixed
      (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
        source).1 :=
  (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed source).2

/-! ## Coordinate readback and noninterference -/

/-- C328's literal outgoing-coordinate reader recovers exactly the proposed
pair after insertion into the fixed fiber. -/
@[simp]
theorem outgoingPhasePair_insertCompatibleOutgoingIntoFixedFiber {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    presentation.outgoingPhasePair
        (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
          source).1 = compatibleOutgoingPair source := by
  exact presentation.outgoingPhasePair_glue_insertOutgoingStarPhase hpath
    zFixed (compatibleOutgoingPair source)
      (compatibleOutgoingPair_compatible source)
      (compatibleOriginalStarPhase source)

/-- Restricting the inserted all-edge tuple back to `E_*` recovers exactly
the updated star block. -/
@[simp]
theorem restrictStarPhase_insertCompatibleOutgoingIntoFixedFiber {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed) :
    definition73RestrictStarPhase d M
        (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
          source).1 =
      presentation.insertedCompatibleStarPhase hpath zFixed source := by
  funext edge
  exact definition73GlueFixedPhase_apply_star d M zFixed _ edge

/-- Every unrelated star edge retains its phase from the original star
configuration after insertion into the fixed fiber. -/
theorem insertCompatibleOutgoingIntoFixedFiber_apply_of_ne {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : presentation.Definition73CompatibleOutgoingStarSource zFixed)
    (edge : Definition73StarEdge M)
    (hneFirst : edge.1 ≠ M.portEdge presentation.topFirst)
    (hneSecond : edge.1 ≠ M.portEdge presentation.topSecond) :
    (presentation.insertCompatibleOutgoingIntoFixedFiber hpath zFixed source).1
        edge.1 = compatibleOriginalStarPhase source edge := by
  exact presentation.glue_insertOutgoingStarPhase_apply_of_ne hpath zFixed
    (compatibleOutgoingPair source) (compatibleOutgoingPair_compatible source)
    (compatibleOriginalStarPhase source) edge hneFirst hneSecond

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
