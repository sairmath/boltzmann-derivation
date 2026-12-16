module

public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Definition 7.3 input-sign isolation for equation (7.8)

The locked v3 paper prints a spatial **minus** sign in equation (7.8): a
bottom-end phase is evaluated at
`(x_e - (ell_1[e] - 1) * tau * v_e, v_e)`.  This does not agree literally
with the **plus** free-flight shift in equation (3.13), nor with Remark 7.4's
convention that `x_e` is the position transported back to time zero and that
the actual position at time `t` is `x_e + t * v_e`.  The proof of Proposition
7.5 identifies `Q_M` with `|Q| * 1_D`, so it also needs the plus convention.

This module freezes both readings as different definitions.  The literal
equation-(7.8) definition retains the printed minus sign.  The proof-compatible
definition retains the plus sign required by (3.13) and Remark 7.4.  There is
no unconditional theorem equating them.  Their only comparison assumes an
explicit pointwise shift/reflection compatibility condition on `f^A`.

Equation (7.8) itself contains pointwise absolute values `|f^A|`, consistently
with the proof's identification `Q_M = |Q| * 1_D`.  Accordingly the literal
equation-(7.8) definition below is the magnitude version.  Separately named
`Raw` variants retain signed `f^A` values for algebraic comparison; they
coincide with the paper-facing versions only under an explicit nonnegativity
certificate for `f^A`.

Proposition 7.5 states (7.8) only for a full molecule.  Both paper-facing
wrappers therefore carry an explicit fullness proof, even though the finite
formula can be evaluated on a more general incidence structure.  The product
is indexed by the actual bottom-end carrier, including empty ends.  Its
initial-link factor is evaluated after the genuine
bottom-end-to-line carrier equivalence and the normalized line-label
equivalence; no cardinal equality substitutes for either coordinate map.
The start time is obtained from the exact start layer of each bottom end.

This slice does not define a Dirac distribution, `I_M`, or any assertion from
(7.7) or (7.10)--(7.15).  It does not choose a correction to the paper, and it
does not touch the signs inside (7.3), (7.4), or (7.8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Classical
open scoped BigOperators NNReal

noncomputable section

/-! ## Exact bottom-end coordinates -/

/-- The carrier equivalence's forward map is literally the unique bottom-end
map.  This evaluation lemma avoids unfolding the `Equiv.mk` proof fields. -/
@[simp]
theorem definition73LineEquivBottomEnd_apply {M : RawIncidence}
    (hends : M.LineEndWellFormed) (line : M.Line) :
    hends.lineEquivBottomEnd line = hends.bottomEndOf line :=
  rfl

/-- The paper's bottom-end variables, transported first to actual particle
lines and then to normalized configuration labels through two genuine carrier
equivalences. -/
def definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    {M : RawIncidence} (hends : M.LineEndWellFormed)
    (labels : NormalizedLineLabeling M) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d M ≃ᵐ
      Boltzmann.Configuration d M.lineCount :=
  (definition73BottomEndToLinePhaseMeasurableEquiv hends d).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : Fin M.lineCount ↦ Boltzmann.PhasePoint d) labels)

/-- Evaluation exposes the actual line-to-bottom-end bijection, rather than a
cardinality-only identification. -/
@[simp]
theorem definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply
    {M : RawIncidence} (hends : M.LineEndWellFormed)
    (labels : NormalizedLineLabeling M) (d : ℕ)
    (zBottom : Definition73BottomEndPhaseConfiguration d M)
    (line : M.Line) :
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        hends labels d zBottom (labels line) =
      zBottom (hends.bottomEndOf line) := by
  simp only [definition73BottomEndToNormalizedConfigurationMeasurableEquiv,
    MeasurableEquiv.trans_apply,
    MeasurableEquiv.piCongrLeft_apply_apply]
  change (MeasurableEquiv.piCongrLeft
      (fun _ : M.Line ↦ Boltzmann.PhasePoint d)
      hends.lineEquivBottomEnd.symm) zBottom line =
    zBottom (hends.bottomEndOf line)
  have happly := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : M.Line ↦ Boltzmann.PhasePoint d)
    hends.lineEquivBottomEnd.symm zBottom
      (hends.lineEquivBottomEnd line)
  rw [Equiv.symm_apply_apply] at happly
  rw [definition73LineEquivBottomEnd_apply] at happly
  exact happly

/-- Restrict all associated edge phases to the literal bottom-end carrier. -/
def definition73BottomEndPhaseRestriction {d : ℕ} {M : RawIncidence}
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    Definition73BottomEndPhaseConfiguration d M :=
  fun endEdge ↦ zEdges endEdge.1

@[simp]
theorem definition73BottomEndPhaseRestriction_apply
    {d : ℕ} {M : RawIncidence}
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (endEdge : M.BottomEnd) :
    definition73BottomEndPhaseRestriction zEdges endEdge =
      zEdges endEdge.1 :=
  rfl

/-- Coordinate restriction to bottom ends is measurable. -/
theorem measurable_definition73BottomEndPhaseRestriction
    {d : ℕ} {M : RawIncidence} :
    Measurable
      (definition73BottomEndPhaseRestriction (d := d) (M := M)) := by
  unfold definition73BottomEndPhaseRestriction
  fun_prop

/-- The normalized input configuration determined by all bottom-end phases. -/
def definition73NormalizedBottomEndConfiguration
    {d : ℕ} {M : RawIncidence} (hends : M.LineEndWellFormed)
    (labels : NormalizedLineLabeling M)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    Boltzmann.Configuration d M.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    hends labels d (definition73BottomEndPhaseRestriction zEdges)

/-- Every normalized line coordinate is exactly its unique bottom-end
coordinate. -/
@[simp]
theorem definition73NormalizedBottomEndConfiguration_apply
    {d : ℕ} {M : RawIncidence} (hends : M.LineEndWellFormed)
    (labels : NormalizedLineLabeling M)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (line : M.Line) :
    definition73NormalizedBottomEndConfiguration hends labels zEdges
        (labels line) =
      zEdges (hends.bottomEndOf line).1 := by
  simp [definition73NormalizedBottomEndConfiguration]

/-- The complete restriction-and-reindexing map used by the initial-link
factor is measurable. -/
theorem measurable_definition73NormalizedBottomEndConfiguration
    {d : ℕ} {M : RawIncidence} (hends : M.LineEndWellFormed)
    (labels : NormalizedLineLabeling M) :
    Measurable
      (definition73NormalizedBottomEndConfiguration
        (d := d) hends labels) :=
  (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    hends labels d).measurable.comp
      measurable_definition73BottomEndPhaseRestriction

/-! ## Exact start layer and the two spatial signs -/

/-- Equation (7.8)'s time argument on the actual bottom-end carrier, obtained
from Definition 3.1(2)'s exact start-layer map. -/
def definition73BottomEndStartTime {data : MoleculeData}
    (_lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (endEdge : data.incidence.BottomEnd) : ℝ≥0 :=
  (((data.layers.startLayerOfBottomEnd endEdge).1 - 1 : ℕ) : ℝ≥0) *
    tau.1

/-- The bottom-end time agrees with equation (3.13)'s line time through the
actual line/bottom-end equivalence. -/
@[simp]
theorem definition73BottomEndStartTime_bottomEndOf
    {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (hends : data.incidence.LineEndWellFormed)
    (tau : PositiveLayerWidth) (line : data.incidence.Line) :
    definition73BottomEndStartTime lowestLayerPositive tau
        (hends.bottomEndOf line) =
      associatedInputStartTime lowestLayerPositive tau line := by
  simp [definition73BottomEndStartTime, associatedInputStartTime]

/-- The literal spatial argument printed in v3 equation (7.8), retaining its
minus sign. -/
def associatedInputQMLiteralEquation78Phase
    {d : ℕ} {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (endEdge : data.incidence.BottomEnd) : Boltzmann.PhasePoint d :=
  (Boltzmann.position (zEdges endEdge.1) -
      (definition73BottomEndStartTime lowestLayerPositive tau endEdge : ℝ) •
        Boltzmann.velocity (zEdges endEdge.1),
    Boltzmann.velocity (zEdges endEdge.1))

/-- The plus spatial argument compatible with equation (3.13), Remark 7.4,
and the identification used in the proof of Proposition 7.5. -/
def associatedInputQMProofCompatiblePlusPhase
    {d : ℕ} {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (endEdge : data.incidence.BottomEnd) : Boltzmann.PhasePoint d :=
  (Boltzmann.position (zEdges endEdge.1) +
      (definition73BottomEndStartTime lowestLayerPositive tau endEdge : ℝ) •
        Boltzmann.velocity (zEdges endEdge.1),
    Boltzmann.velocity (zEdges endEdge.1))

/-- The literal-minus phase is measurable in all edge phases. -/
theorem measurable_associatedInputQMLiteralEquation78Phase
    {d : ℕ} {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (endEdge : data.incidence.BottomEnd) :
    Measurable (fun zEdges :
        Definition73AllEdgePhaseConfiguration d data.incidence ↦
      associatedInputQMLiteralEquation78Phase
        lowestLayerPositive tau zEdges endEdge) := by
  unfold associatedInputQMLiteralEquation78Phase
    Boltzmann.position Boltzmann.velocity
  fun_prop

/-- The proof-compatible-plus phase is measurable in all edge phases. -/
theorem measurable_associatedInputQMProofCompatiblePlusPhase
    {d : ℕ} {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (endEdge : data.incidence.BottomEnd) :
    Measurable (fun zEdges :
        Definition73AllEdgePhaseConfiguration d data.incidence ↦
      associatedInputQMProofCompatiblePlusPhase
        lowestLayerPositive tau zEdges endEdge) := by
  unfold associatedInputQMProofCompatiblePlusPhase
    Boltzmann.position Boltzmann.velocity
  fun_prop

/-- The narrow compatibility certificate needed because (3.13) shifts by
`(ell_1 - ellLo) * tau`, whereas (7.8) uses `(ell_1 - 1) * tau`. -/
structure Definition73ProofCompatiblePlusCertificate
    (data : MoleculeData) : Prop where
  ellLo_eq_one : data.layers.bounds.ellLo = 1

/-- Under the explicit lowest-layer certificate, the two displayed shift
durations are definitionally the same arithmetic quantity. -/
theorem Definition73ProofCompatiblePlusCertificate.spatialShiftDuration_eq_startTime
    {data : MoleculeData}
    (compatibility : Definition73ProofCompatiblePlusCertificate data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (line : data.incidence.Line) :
    associatedInputSpatialShiftDuration tau line =
      associatedInputStartTime lowestLayerPositive tau line := by
  simp [associatedInputSpatialShiftDuration, associatedInputStartTime,
    compatibility.ellLo_eq_one]

/-- The plus bottom-end phase is exactly the phase from (3.13), after the
actual bottom-end/line/normalized-label coordinate equivalences. -/
theorem associatedInputQMProofCompatiblePlusPhase_bottomEndOf_eq_shiftedPhase
    {d : ℕ} {data : MoleculeData}
    (hends : data.incidence.LineEndWellFormed)
    (compatibility : Definition73ProofCompatiblePlusCertificate data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (line : data.incidence.Line) :
    associatedInputQMProofCompatiblePlusPhase lowestLayerPositive tau zEdges
        (hends.bottomEndOf line) =
      associatedInputShiftedPhase labels tau
        (definition73NormalizedBottomEndConfiguration hends labels zEdges)
        line := by
  unfold associatedInputQMProofCompatiblePlusPhase
    associatedInputShiftedPhase
  rw [definition73BottomEndStartTime_bottomEndOf
      lowestLayerPositive hends tau line,
    compatibility.spatialShiftDuration_eq_startTime
      lowestLayerPositive tau line]
  simp

/-! ## Raw and magnitude readings of `Q_M` -/

/-- Signed auxiliary variant of the printed-minus expression.  It retains raw
`f^A` values instead of the pointwise absolute values printed in (7.8). -/
def associatedInputQMLiteralMinusRaw
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (_hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence) : ℝ :=
  if times ∈ definition73AssociatedTimeDomain data.layers tau then
    initialLinks.value
        (definition73NormalizedBottomEndConfiguration
          wellFormed.lineEndWellFormed labels zEdges) *
      ∏ endEdge : data.incidence.BottomEnd,
        fA (definition73BottomEndStartTime
              lowestLayerPositive tau endEdge)
          (associatedInputQMLiteralEquation78Phase
            lowestLayerPositive tau zEdges endEdge)
  else
    0

/-- The raw plus-sign reading required to compare (7.8) with equation (3.13)
inside the proof of Proposition 7.5.  Fullness remains explicit. -/
def associatedInputQMProofCompatiblePlus
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (_hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence) : ℝ :=
  if times ∈ definition73AssociatedTimeDomain data.layers tau then
    initialLinks.value
        (definition73NormalizedBottomEndConfiguration
          wellFormed.lineEndWellFormed labels zEdges) *
      ∏ endEdge : data.incidence.BottomEnd,
        fA (definition73BottomEndStartTime
              lowestLayerPositive tau endEdge)
          (associatedInputQMProofCompatiblePlusPhase
            lowestLayerPositive tau zEdges endEdge)
  else
    0

/-- Literal v3 equation (7.8), in the full-molecule scope of Proposition 7.5.
The strict indicator is (7.5), the link factor uses the exact equation-(3.9)
semantics, the spatial argument retains the printed minus sign, and every
`f^A` factor has the pointwise absolute value printed in the source. -/
def associatedInputQMLiteralEquation78
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (_hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence) : ℝ :=
  if times ∈ definition73AssociatedTimeDomain data.layers tau then
    initialLinks.value
        (definition73NormalizedBottomEndConfiguration
          wellFormed.lineEndWellFormed labels zEdges) *
      ∏ endEdge : data.incidence.BottomEnd,
        |fA (definition73BottomEndStartTime
              lowestLayerPositive tau endEdge)
          (associatedInputQMLiteralEquation78Phase
            lowestLayerPositive tau zEdges endEdge)|
  else
    0

/-- Separately named magnitude reading of the proof-compatible plus formula;
this is the version that bridges to `absoluteAssociatedInputQ`. -/
def associatedInputQMProofCompatiblePlusMagnitude
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (_hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence) : ℝ :=
  if times ∈ definition73AssociatedTimeDomain data.layers tau then
    initialLinks.value
        (definition73NormalizedBottomEndConfiguration
          wellFormed.lineEndWellFormed labels zEdges) *
      ∏ endEdge : data.incidence.BottomEnd,
        |fA (definition73BottomEndStartTime
              lowestLayerPositive tau endEdge)
          (associatedInputQMProofCompatiblePlusPhase
            lowestLayerPositive tau zEdges endEdge)|
  else
    0

@[simp]
theorem associatedInputQMLiteralMinusRaw_of_mem
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    {times : Definition73AtomTimes data.incidence}
    (htimes : times ∈ definition73AssociatedTimeDomain data.layers tau) :
    associatedInputQMLiteralMinusRaw hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times =
      initialLinks.value
          (definition73NormalizedBottomEndConfiguration
            wellFormed.lineEndWellFormed labels zEdges) *
        ∏ endEdge : data.incidence.BottomEnd,
          fA (definition73BottomEndStartTime
                lowestLayerPositive tau endEdge)
            (associatedInputQMLiteralEquation78Phase
              lowestLayerPositive tau zEdges endEdge) := by
  simp [associatedInputQMLiteralMinusRaw, htimes]

@[simp]
theorem associatedInputQMLiteralMinusRaw_of_not_mem
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    {times : Definition73AtomTimes data.incidence}
    (htimes : times ∉ definition73AssociatedTimeDomain data.layers tau) :
    associatedInputQMLiteralMinusRaw hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times = 0 := by
  simp [associatedInputQMLiteralMinusRaw, htimes]

/-- On the strict time domain, the literal equation-(7.8) input exposes its
printed-minus phases and pointwise absolute density factors. -/
@[simp]
theorem associatedInputQMLiteralEquation78_of_mem
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    {times : Definition73AtomTimes data.incidence}
    (htimes : times ∈ definition73AssociatedTimeDomain data.layers tau) :
    associatedInputQMLiteralEquation78 hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times =
      initialLinks.value
          (definition73NormalizedBottomEndConfiguration
            wellFormed.lineEndWellFormed labels zEdges) *
        ∏ endEdge : data.incidence.BottomEnd,
          |fA (definition73BottomEndStartTime
                lowestLayerPositive tau endEdge)
            (associatedInputQMLiteralEquation78Phase
              lowestLayerPositive tau zEdges endEdge)| := by
  simp [associatedInputQMLiteralEquation78, htimes]

/-- Outside the strict time domain, the literal equation-(7.8) input
vanishes. -/
@[simp]
theorem associatedInputQMLiteralEquation78_of_not_mem
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    {times : Definition73AtomTimes data.incidence}
    (htimes : times ∉ definition73AssociatedTimeDomain data.layers tau) :
    associatedInputQMLiteralEquation78 hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times = 0 := by
  simp [associatedInputQMLiteralEquation78, htimes]

@[simp]
theorem associatedInputQMProofCompatiblePlus_of_mem
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    {times : Definition73AtomTimes data.incidence}
    (htimes : times ∈ definition73AssociatedTimeDomain data.layers tau) :
    associatedInputQMProofCompatiblePlus hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times =
      initialLinks.value
          (definition73NormalizedBottomEndConfiguration
            wellFormed.lineEndWellFormed labels zEdges) *
        ∏ endEdge : data.incidence.BottomEnd,
          fA (definition73BottomEndStartTime
                lowestLayerPositive tau endEdge)
            (associatedInputQMProofCompatiblePlusPhase
              lowestLayerPositive tau zEdges endEdge) := by
  simp [associatedInputQMProofCompatiblePlus, htimes]

@[simp]
theorem associatedInputQMProofCompatiblePlus_of_not_mem
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    {times : Definition73AtomTimes data.incidence}
    (htimes : times ∉ definition73AssociatedTimeDomain data.layers tau) :
    associatedInputQMProofCompatiblePlus hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times = 0 := by
  simp [associatedInputQMProofCompatiblePlus, htimes]

/-! ## Pointwise bridges to equation (3.13), `Q`, and `|Q|` -/

/-- Reindexing the raw plus bottom-end product along the exact carrier
equivalence gives the raw line product from equation (3.13). -/
theorem associatedInputQMProofCompatiblePlus_bottomEndProduct_eq_lineProduct
    {d : ℕ} {data : MoleculeData}
    (hends : data.incidence.LineEndWellFormed)
    (compatibility : Definition73ProofCompatiblePlusCertificate data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence) :
    (∏ endEdge : data.incidence.BottomEnd,
        fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
          (associatedInputQMProofCompatiblePlusPhase
            lowestLayerPositive tau zEdges endEdge)) =
      ∏ line : data.incidence.Line,
        fA (associatedInputStartTime lowestLayerPositive tau line)
          (associatedInputShiftedPhase labels tau
            (definition73NormalizedBottomEndConfiguration hends labels zEdges)
            line) := by
  rw [← hends.lineEquivBottomEnd.prod_comp]
  apply Fintype.prod_congr
  intro line
  rw [definition73LineEquivBottomEnd_apply]
  rw [definition73BottomEndStartTime_bottomEndOf
      lowestLayerPositive hends tau line,
    associatedInputQMProofCompatiblePlusPhase_bottomEndOf_eq_shiftedPhase
      hends compatibility lowestLayerPositive labels tau zEdges line]

/-- Under the explicit lowest-layer certificate, the raw plus version is
exactly equation (3.13)'s `Q`, multiplied by the strict-domain indicator. -/
theorem associatedInputQMProofCompatiblePlus_eq_associatedInputQ
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (compatibility : Definition73ProofCompatiblePlusCertificate data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence) :
    associatedInputQMProofCompatiblePlus hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times =
      if times ∈ definition73AssociatedTimeDomain data.layers tau then
        associatedInputQ lowestLayerPositive labels tau fA initialLinks
          (definition73NormalizedBottomEndConfiguration
            wellFormed.lineEndWellFormed labels zEdges)
      else
        0 := by
  classical
  by_cases htimes :
      times ∈ definition73AssociatedTimeDomain data.layers tau
  · rw [associatedInputQMProofCompatiblePlus_of_mem
        hfull _ _ _ _ _ _ htimes,
      ite_eq_left htimes]
    unfold associatedInputQ
    rw [associatedInputQMProofCompatiblePlus_bottomEndProduct_eq_lineProduct
      wellFormed.lineEndWellFormed compatibility]
  · simp [associatedInputQMProofCompatiblePlus, htimes]

/-- Positivity of the exact initial-link relation lets the absolute value of
`Q` pass through the link factor while retaining absolute values on every
density factor. -/
theorem absoluteAssociatedInputQ_eq_initialLink_mul_product_abs
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    absoluteAssociatedInputQ lowestLayerPositive labels tau fA initialLinks z =
      initialLinks.value z *
        ∏ line : data.incidence.Line,
          |fA (associatedInputStartTime lowestLayerPositive tau line)
            (associatedInputShiftedPhase labels tau z line)| := by
  rw [absoluteAssociatedInputQ, associatedInputQ, abs_mul, Finset.abs_prod,
    abs_of_pos ((initialLinks.satisfies z).pos hepsilon)]

/-- The exact carrier reindexing also transports the pointwise magnitude
product, without using a cardinality equality. -/
theorem associatedInputQMProofCompatiblePlusMagnitude_bottomEndProduct_eq_lineProduct
    {d : ℕ} {data : MoleculeData}
    (hends : data.incidence.LineEndWellFormed)
    (compatibility : Definition73ProofCompatiblePlusCertificate data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence) :
    (∏ endEdge : data.incidence.BottomEnd,
        |fA (definition73BottomEndStartTime
              lowestLayerPositive tau endEdge)
          (associatedInputQMProofCompatiblePlusPhase
            lowestLayerPositive tau zEdges endEdge)|) =
      ∏ line : data.incidence.Line,
        |fA (associatedInputStartTime lowestLayerPositive tau line)
          (associatedInputShiftedPhase labels tau
            (definition73NormalizedBottomEndConfiguration hends labels zEdges)
            line)| := by
  rw [← hends.lineEquivBottomEnd.prod_comp]
  apply Fintype.prod_congr
  intro line
  rw [definition73LineEquivBottomEnd_apply]
  rw [definition73BottomEndStartTime_bottomEndOf
      lowestLayerPositive hends tau line,
    associatedInputQMProofCompatiblePlusPhase_bottomEndOf_eq_shiftedPhase
      hends compatibility lowestLayerPositive labels tau zEdges line]

/-- The separately named plus-magnitude version is the existing `|Q|` on the
strict time domain, using positivity of the exact initial-link factor. -/
theorem associatedInputQMProofCompatiblePlusMagnitude_eq_absoluteAssociatedInputQ
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull) (hepsilon : 0 < epsilon)
    (compatibility : Definition73ProofCompatiblePlusCertificate data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence) :
    associatedInputQMProofCompatiblePlusMagnitude hfull lowestLayerPositive
        labels tau fA initialLinks zEdges times =
      if times ∈ definition73AssociatedTimeDomain data.layers tau then
        absoluteAssociatedInputQ lowestLayerPositive labels tau fA initialLinks
          (definition73NormalizedBottomEndConfiguration
            wellFormed.lineEndWellFormed labels zEdges)
      else
        0 := by
  classical
  by_cases htimes :
      times ∈ definition73AssociatedTimeDomain data.layers tau
  · rw [associatedInputQMProofCompatiblePlusMagnitude,
      ite_eq_left htimes, ite_eq_left htimes,
      absoluteAssociatedInputQ_eq_initialLink_mul_product_abs hepsilon,
      associatedInputQMProofCompatiblePlusMagnitude_bottomEndProduct_eq_lineProduct
        wellFormed.lineEndWellFormed compatibility]
  · simp [associatedInputQMProofCompatiblePlusMagnitude, htimes]

/-! ## Raw-versus-magnitude semantics -/

/-- The narrow missing semantic field in the current density structure:
pointwise nonnegativity of the approximate one-particle density. -/
structure Definition73ApproximateDensityNonnegative
    {d : ℕ} (fA : ApproximateOneParticleDensity d) : Prop where
  nonnegative : ∀ time phase, 0 ≤ fA time phase

/-- With pointwise nonnegativity supplied explicitly, the signed auxiliary
variant agrees with the literal equation-(7.8) input. -/
theorem associatedInputQMLiteralMinusRaw_eq_literalEquation78_of_nonnegative
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence)
    (densityNonnegative : Definition73ApproximateDensityNonnegative fA) :
    associatedInputQMLiteralMinusRaw hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times =
      associatedInputQMLiteralEquation78 hfull lowestLayerPositive
        labels tau fA initialLinks zEdges times := by
  classical
  by_cases htimes :
      times ∈ definition73AssociatedTimeDomain data.layers tau
  · simp only [associatedInputQMLiteralMinusRaw,
      associatedInputQMLiteralEquation78, ite_eq_left htimes]
    congr 1
    apply Fintype.prod_congr
    intro endEdge
    rw [abs_of_nonneg (densityNonnegative.nonnegative _ _)]
  · simp [associatedInputQMLiteralMinusRaw,
      associatedInputQMLiteralEquation78, htimes]

/-- The same nonnegativity certificate identifies the raw plus formula with
its plus-magnitude counterpart. -/
theorem associatedInputQMProofCompatiblePlus_eq_magnitude_of_nonnegative
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence)
    (densityNonnegative : Definition73ApproximateDensityNonnegative fA) :
    associatedInputQMProofCompatiblePlus hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times =
      associatedInputQMProofCompatiblePlusMagnitude hfull lowestLayerPositive
        labels tau fA initialLinks zEdges times := by
  classical
  by_cases htimes :
      times ∈ definition73AssociatedTimeDomain data.layers tau
  · simp only [associatedInputQMProofCompatiblePlus,
      associatedInputQMProofCompatiblePlusMagnitude, ite_eq_left htimes]
    congr 1
    apply Fintype.prod_congr
    intro endEdge
    rw [abs_of_nonneg (densityNonnegative.nonnegative _ _)]
  · simp [associatedInputQMProofCompatiblePlus,
      associatedInputQMProofCompatiblePlusMagnitude, htimes]

/-! ## Conditional comparison of the two signs -/

/-- Raw pointwise compatibility of the printed-minus and proof-plus density
values at the fixed edge configuration in question. -/
def Definition73Equation78ShiftReflectionCompatible
    {d : ℕ} {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence) : Prop :=
  ∀ endEdge : data.incidence.BottomEnd,
    fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
        (associatedInputQMLiteralEquation78Phase
          lowestLayerPositive tau zEdges endEdge) =
      fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
        (associatedInputQMProofCompatiblePlusPhase
          lowestLayerPositive tau zEdges endEdge)

/-- A distinct absolute-value compatibility predicate for the magnitude
readings.  It is not used to infer raw equality. -/
def Definition73Equation78MagnitudeShiftReflectionCompatible
    {d : ℕ} {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence) : Prop :=
  ∀ endEdge : data.incidence.BottomEnd,
    |fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
      (associatedInputQMLiteralEquation78Phase
        lowestLayerPositive tau zEdges endEdge)| =
    |fA (definition73BottomEndStartTime lowestLayerPositive tau endEdge)
      (associatedInputQMProofCompatiblePlusPhase
        lowestLayerPositive tau zEdges endEdge)|

/-- Raw compatibility implies magnitude compatibility by applying absolute
value pointwise; the converse is intentionally absent. -/
theorem Definition73Equation78ShiftReflectionCompatible.magnitude
    {d : ℕ} {data : MoleculeData}
    {lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo}
    {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity d}
    {zEdges : Definition73AllEdgePhaseConfiguration d data.incidence}
    (compatible : Definition73Equation78ShiftReflectionCompatible
      lowestLayerPositive tau fA zEdges) :
    Definition73Equation78MagnitudeShiftReflectionCompatible
      lowestLayerPositive tau fA zEdges := by
  intro endEdge
  exact congrArg abs (compatible endEdge)

/-- Only raw pointwise shift/reflection compatibility equates the two raw
`Q_M` readings. -/
theorem associatedInputQMLiteralMinusRaw_eq_proofCompatiblePlus_of_compatible
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence)
    (compatible : Definition73Equation78ShiftReflectionCompatible
      lowestLayerPositive tau fA zEdges) :
    associatedInputQMLiteralMinusRaw hfull lowestLayerPositive labels tau fA
        initialLinks zEdges times =
      associatedInputQMProofCompatiblePlus hfull lowestLayerPositive labels tau
        fA initialLinks zEdges times := by
  classical
  by_cases htimes :
      times ∈ definition73AssociatedTimeDomain data.layers tau
  · rw [associatedInputQMLiteralMinusRaw_of_mem
        hfull _ _ _ _ _ _ htimes,
      associatedInputQMProofCompatiblePlus_of_mem
        hfull _ _ _ _ _ _ htimes]
    congr 1
    apply Fintype.prod_congr
    exact compatible
  · simp [associatedInputQMLiteralMinusRaw,
      associatedInputQMProofCompatiblePlus, htimes]

/-- The magnitude readings are equated only by their separately named
absolute-value compatibility condition. -/
theorem associatedInputQMLiteralEquation78_eq_proofCompatiblePlusMagnitude_of_compatible
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zEdges : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : Definition73AtomTimes data.incidence)
    (compatible : Definition73Equation78MagnitudeShiftReflectionCompatible
      lowestLayerPositive tau fA zEdges) :
    associatedInputQMLiteralEquation78 hfull lowestLayerPositive
        labels tau fA initialLinks zEdges times =
      associatedInputQMProofCompatiblePlusMagnitude hfull lowestLayerPositive
        labels tau fA initialLinks zEdges times := by
  classical
  by_cases htimes :
      times ∈ definition73AssociatedTimeDomain data.layers tau
  · simp only [associatedInputQMLiteralEquation78,
      associatedInputQMProofCompatiblePlusMagnitude, ite_eq_left htimes]
    congr 1
    apply Fintype.prod_congr
    exact compatible
  · simp [associatedInputQMLiteralEquation78,
      associatedInputQMProofCompatiblePlusMagnitude, htimes]

end

end Boltzmann.Molecule
