module

public import Boltzmann.Molecule.ActualNormalCNativeFactory
public import Boltzmann.Molecule.ActualNormalThreeAngularChart
public import Boltzmann.Molecule.ActualNormalCAngularOuter
public import Boltzmann.Molecule.ActualTopCAngularOuter
public import Boltzmann.Molecule.ActualNativeFreeSpine
public import Boltzmann.Molecule.ActualNormalThreeNormalization

/-!
# Finite actual mixed C/O normal prefixes with a native remainder

The geometric prefix follows actual co-singleton cuts of the existing
CutTree. It may alternate C and O any finite number of times, and stops
at an existing native FreeSpine. All fixed children are the actual leaves.
There is no source, alignment, kernel or analytic-law field.

Root fullness precedes the geometric choices; actual free fullness is
derived recursively. C2294 chooses the genuine C side and extreme original
schedule before dimension, epsilon and the complete test. Restoration runs
from the tail towards the root, so each current flux reads the complete
already-restored free state. Top C uses the free BOTTOM anchor, bottom C
the free TOP anchor, and both keep the true C scattering update.

All angular variables are outside the independently defined native
remainder. Empty components, all signed clocks and the same full Q remain.
This is finite mixed normal-prefix coverage, not arbitrary separated
normal-terminal extraction or unrestricted equation (9.66).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedNormalAngularPrefix

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

/-- Actual geometry only, indexed by the existing literal cut tree. -/
inductive Prefix : {data : MoleculeData} → {wf : data.WellFormed} →
    CutTree data wf → Type
  | stop {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
      (spine : FreeSpine tree) : Prefix tree
  | overlap {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (next : Prefix free) :
      Prefix (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | collision {source : MoleculeData} (wf : source.WellFormed)
      (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
      (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
      (free : CutTree (generalCutOutputData source wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true))
      (next : Prefix free) :
      Prefix (CutTree.cut (data := source) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) false)))

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Top-first or bottom-last actual original schedule; no analytic data. -/
abbrev CGeometry (source : MoleculeData) (site : source.incidence.Atom) :=
  {schedule : source.incidence.Definition73AtomLinearization // (schedule.indexOf site).val = 0} ⊕
  {schedule : source.incidence.Definition73AtomLinearization //
    (schedule.indexOf site).val + 1 = source.incidence.atomCount}

def length {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (chain : Prefix tree) : ℕ :=
  match chain with
  | .stop _ => 0
  | .overlap _ _ _ next => length next + 1
  | .collision _ _ _ _ _ next => length next + 1

def remainderData {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (chain : Prefix tree) : MoleculeData :=
  match chain with
  | .stop _ => data
  | .overlap _ _ _ next => remainderData next
  | .collision _ _ _ _ _ next => remainderData next

theorem remainderWellFormed {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (chain : Prefix tree) : (remainderData chain).WellFormed :=
  match chain with
  | .stop _ => wf
  | .overlap _ _ _ next => remainderWellFormed next
  | .collision _ _ _ _ _ next => remainderWellFormed next

def remainderTree {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (chain : Prefix tree) :
    CutTree (remainderData chain) (remainderWellFormed chain) :=
  match chain with
  | .stop _ => tree
  | .overlap _ _ _ next => remainderTree next
  | .collision _ _ _ _ _ next => remainderTree next

def remainderSpine {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (chain : Prefix tree) : FreeSpine (remainderTree chain) :=
  match chain with
  | .stop rest => rest
  | .overlap _ _ _ next => remainderSpine next
  | .collision _ _ _ _ _ next => remainderSpine next

theorem remainderFull {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (chain : Prefix tree) : data.IsFull → (remainderData chain).IsFull :=
  match chain with
  | .stop _ => fun full => full
  | .overlap deletion _ _ next => fun full =>
      remainderFull next (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full)
  | .collision wf site _ _ _ next => fun full =>
      remainderFull next (generalCutOutput_free_isFull _ wf (Finset.univ.erase site) full)

/-- The O old edge and the C extreme schedule are chosen before d/epsilon/Q. -/
def Choices {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (chain : Prefix tree) : Type :=
  match chain with
  | .stop _ => PUnit
  | .overlap deletion _ _ next =>
      (generalCutOutputData _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence.Edge × Choices next
  | @Prefix.collision source _ site _ _ _ next => CGeometry source site × Choices next

@[reducible] def Angles {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (chain : Prefix tree) (d : ℕ) : Type :=
  match chain with
  | .stop _ => PUnit
  | .overlap _ _ _ next => AngularVariables d × Angles next d
  | .collision _ _ _ _ _ next => AngularVariables d × Angles next d

@[reducible] private def angleSpace {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (chain : Prefix tree) (d : ℕ) : MeasurableSpace (Angles chain d) :=
  match chain with
  | .stop _ => inferInstanceAs (MeasurableSpace PUnit)
  | .overlap _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d))) (angleSpace next d)
  | .collision _ _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d))) (angleSpace next d)

@[reducible] instance measurableSpaceAngles (chain : Prefix tree) (d : ℕ) :
    MeasurableSpace (Angles chain d) := angleSpace chain d

def prefixAngularMeasure {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (chain : Prefix tree) (d : ℕ) : Measure (Angles chain d) :=
  match chain with
  | .stop _ => Measure.dirac PUnit.unit
  | .overlap _ _ _ next => (angularMeasure d).prod (prefixAngularMeasure next d)
  | .collision _ _ _ _ _ next => (angularMeasure d).prod (prefixAngularMeasure next d)

instance sFinite_prefixAngularMeasure (chain : Prefix tree) (d : ℕ) :
    SFinite (prefixAngularMeasure chain d) := by
  induction chain with
  | stop _ => change SFinite (Measure.dirac PUnit.unit); infer_instance
  | overlap deletion shape free next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (prefixAngularMeasure next d))
      infer_instance
  | collision wf site kind shape free next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (prefixAngularMeasure next d))
      infer_instance

private def regularSource (M : MoleculeData) (path : M.WellFormed) (d : ℕ) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d M.incidence) :=
  path.parentAcyclic.definition73AtomLinearization.definition73ScheduledRegularJointMeasure
    path.definition73AtomBranchPresentationFamily epsilon

def remainingSource (chain : Prefix tree) (d : ℕ) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence) :=
  regularSource (remainderData chain) (remainderWellFormed chain) d epsilon

private instance remainingSource_sfinite (chain : Prefix tree) (d : ℕ) (epsilon : ℝ) :
    SFinite (remainingSource chain d epsilon) :=
  (remainderWellFormed chain).parentAcyclic.definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
    (remainderWellFormed chain).definition73AtomBranchPresentationFamily epsilon

def remainingNativeMeasure (chain : Prefix tree) (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence) :=
  nativeMeasure (remainderSpine chain) (remainderFull chain full) d epsilon

theorem remainingNativeMeasure_eq_remainingSource
    (chain : Prefix tree) (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    remainingNativeMeasure chain full d epsilon = remainingSource chain d epsilon :=
  nativeMeasure_eq_scheduledRegularJointMeasure (remainderSpine chain) (remainderFull chain full)
    (remainderWellFormed chain).parentAcyclic.definition73AtomLinearization
    (remainderWellFormed chain).definition73AtomBranchPresentationFamily d epsilon

section Collision

variable (source : MoleculeData) (path : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source path (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)

local notation "A" => generalCutOutputData source path (Finset.univ.erase site) true
local notation "awf" => generalCutOutputData_wellFormed source path (Finset.univ.erase site) true
local notation "P" => ActualNormalCBottomAngular.chosenPresentations source path site full kind shape
  path.definition73AtomBranchPresentationFamily

private def collisionRestore {d : ℕ} (geometry : CGeometry source site) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d) : Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  match geometry with
  | .inl first => ActualTopCSourceAngular.restore source path site full kind shape
      first.val first.property P epsilon state theta
  | .inr last => ActualNormalCFreeRawAngular.restore source path site full kind shape
      last.val last.property P epsilon state theta.1 theta.2.1 theta.2.2

private def collisionFlux {d : ℕ} (geometry : CGeometry source site)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d) : ℝ≥0∞ :=
  match geometry with
  | .inl _ => ActualTopCAngularVariables.flux
      (ActualTopCSourceAngular.rawAnchor source path site full kind shape state) theta
  | .inr _ => ActualNormalCFreeRawAngular.incomingFlux source path site full kind shape
      state theta.2.1 theta.2.2

private theorem measurable_collisionRestore {d : ℕ} (geometry : CGeometry source site)
    (epsilon : ℝ) : Measurable (fun input :
      Definition73AllEdgeRealAssociatedVariables d (A).incidence × AngularVariables d =>
      collisionRestore source path site full kind shape geometry epsilon input.1 input.2) := by
  cases geometry with
  | inl first =>
      exact ActualTopCAngularOuter.measurable_restore source path site full kind shape
        first.val first.property P epsilon
  | inr last =>
      exact (ActualNormalCFreeRawAngular.measurable_restore source path site full kind shape
        last.val last.property P epsilon).comp
        (f := fun input : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
          AngularVariables d => (((input.1, input.2.1), input.2.2.1), input.2.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst |>.prodMk
          measurable_snd.snd.snd)

private theorem measurable_collisionFlux {d : ℕ} (geometry : CGeometry source site) :
    Measurable (fun input : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
      AngularVariables d => collisionFlux source path site full kind shape geometry input.1 input.2) := by
  cases geometry with
  | inl first =>
      simpa only [collisionFlux, mul_one] using
        (ActualTopCAngularOuter.measurable_productTest source path site full kind shape (d := d)
          first.val first.property P (0 : ℝ) (Q := fun _ => (1 : ℝ≥0∞)) measurable_const)
  | inr last =>
      simpa only [collisionFlux, mul_one] using
        (ActualNormalCAngularOuter.measurable_productTest source path site full kind shape (d := d)
          last.val last.property P (0 : ℝ) (Q := fun _ => (1 : ℝ≥0∞)) measurable_const)

private theorem collision_source {d : ℕ} (geometry : CGeometry source site) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂regularSource source path d epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
        collisionFlux source path site full kind shape geometry state theta *
          Q (collisionRestore source path site full kind shape geometry epsilon state theta)
        ∂regularSource A awf d epsilon ∂angularMeasure d := by
  cases geometry with
  | inl first =>
      exact ActualTopCAngularOuter.lintegral_original_eq_angular_free source path site full kind shape
        first.val first.property path.definition73AtomBranchPresentationFamily
        path.parentAcyclic.definition73AtomLinearization path.definition73AtomBranchPresentationFamily
        (awf).parentAcyclic.definition73AtomLinearization (awf).definition73AtomBranchPresentationFamily
        hd he hQ
  | inr last =>
      exact ActualNormalCAngularOuter.lintegral_original_eq_angular_free source path site full kind shape
        last.val last.property path.definition73AtomBranchPresentationFamily
        path.parentAcyclic.definition73AtomLinearization path.definition73AtomBranchPresentationFamily
        (awf).parentAcyclic.definition73AtomLinearization (awf).definition73AtomBranchPresentationFamily
        hd he hQ

end Collision

/-- Tail states are completely restored before the current atom is inserted. -/
def restorePrefix {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (chain : Prefix tree) (d : ℕ) : data.IsFull → Choices chain → ℝ →
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence →
        Angles chain d → Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  match chain with
  | .stop _ => fun _ _ _ state _ => state
  | .overlap deletion _ _ next => fun full choices epsilon state theta =>
      restore deletion choices.1 epsilon
        (restorePrefix next d (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices.2 epsilon state theta.2) theta.1
  | .collision path site kind shape _ next => fun full choices epsilon state theta =>
      collisionRestore _ path site full kind shape choices.1 epsilon
        (restorePrefix next d (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
          choices.2 epsilon state theta.2) theta.1

/-- Exactly one actual flux per extracted C/O, evaluated at its restored free state. -/
def fluxProduct {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (chain : Prefix tree) (d : ℕ) : data.IsFull → Choices chain → ℝ →
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence →
        Angles chain d → ℝ≥0∞ :=
  match chain with
  | .stop _ => fun _ _ _ _ _ => 1
  | .overlap deletion _ _ next => fun full choices epsilon state theta =>
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      fluxProduct next d freeFull choices.2 epsilon state theta.2 *
        flux deletion choices.1
          (restorePrefix next d freeFull choices.2 epsilon state theta.2) theta.1
  | .collision path site kind shape _ next => fun full choices epsilon state theta =>
      let freeFull := generalCutOutput_free_isFull _ path (Finset.univ.erase site) full
      fluxProduct next d freeFull choices.2 epsilon state theta.2 *
        collisionFlux _ path site full kind shape choices.1
          (restorePrefix next d freeFull choices.2 epsilon state theta.2) theta.1

theorem measurable_restorePrefix (chain : Prefix tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices chain), Measurable (fun input :
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence × Angles chain d =>
      restorePrefix chain d full choices epsilon input.1 input.2) := by
  induction chain with
  | stop _ => intro full choices; exact measurable_fst
  | overlap deletion shape free next ih =>
      rintro full ⟨old, choices⟩
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      have dropMeas : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) => (input.1, input.2.2)) :=
        measurable_fst.prodMk measurable_snd.snd
      have tailRead := (ih freeFull choices).comp dropMeas
      exact (measurable_restore deletion (d := d) old epsilon).comp
        (f := fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) =>
          (restorePrefix next d freeFull choices epsilon input.1 input.2.2, input.2.1))
        (tailRead.prodMk measurable_snd.fst)
  | collision path site kind shape free next ih =>
      rintro full ⟨geometry, choices⟩
      let freeFull := generalCutOutput_free_isFull _ path (Finset.univ.erase site) full
      have dropMeas : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) => (input.1, input.2.2)) :=
        measurable_fst.prodMk measurable_snd.snd
      have tailRead := (ih freeFull choices).comp dropMeas
      exact (measurable_collisionRestore _ path site full kind shape geometry epsilon).comp
        (f := fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) =>
          (restorePrefix next d freeFull choices epsilon input.1 input.2.2, input.2.1))
        (tailRead.prodMk measurable_snd.fst)

theorem measurable_fluxProduct (chain : Prefix tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices chain), Measurable (fun input :
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence × Angles chain d =>
      fluxProduct chain d full choices epsilon input.1 input.2) := by
  induction chain with
  | stop _ => intro full choices; exact measurable_const
  | overlap deletion shape free next ih =>
      rintro full ⟨old, choices⟩
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      have dropMeas : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) => (input.1, input.2.2)) :=
        measurable_fst.prodMk measurable_snd.snd
      have tailFlux := (ih freeFull choices).comp dropMeas
      have tailRead := (measurable_restorePrefix next d epsilon freeFull choices).comp dropMeas
      exact tailFlux.mul ((measurable_flux deletion (d := d) old).comp
        (f := fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) =>
          (restorePrefix next d freeFull choices epsilon input.1 input.2.2, input.2.1))
        (tailRead.prodMk measurable_snd.fst))
  | collision path site kind shape free next ih =>
      rintro full ⟨geometry, choices⟩
      let freeFull := generalCutOutput_free_isFull _ path (Finset.univ.erase site) full
      have dropMeas : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) => (input.1, input.2.2)) :=
        measurable_fst.prodMk measurable_snd.snd
      have tailFlux := (ih freeFull choices).comp dropMeas
      have tailRead := (measurable_restorePrefix next d epsilon freeFull choices).comp dropMeas
      exact tailFlux.mul ((measurable_collisionFlux _ path site full kind shape geometry).comp
        (f := fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) =>
          (restorePrefix next d freeFull choices epsilon input.1 input.2.2, input.2.1))
        (tailRead.prodMk measurable_snd.fst))

def angularPairing (chain : Prefix tree) (choices : Choices chain) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ theta, ∫⁻ state, fluxProduct chain d full choices epsilon state theta *
    Q (restorePrefix chain d full choices epsilon state theta)
    ∂remainingSource chain d epsilon ∂prefixAngularMeasure chain d

/-- The independent existing native remainder, inside every extracted angle. -/
def nativeAngularPairing (chain : Prefix tree) (choices : Choices chain) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ theta, ∫⁻ state, fluxProduct chain d full choices epsilon state theta *
    Q (restorePrefix chain d full choices epsilon state theta)
    ∂remainingNativeMeasure chain full d epsilon ∂prefixAngularMeasure chain d

theorem nativeAngularPairing_eq_angularPairing
    (chain : Prefix tree) (choices : Choices chain) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    nativeAngularPairing chain choices full d epsilon Q =
      angularPairing chain choices full d epsilon Q := by
  unfold nativeAngularPairing angularPairing
  rw [remainingNativeMeasure_eq_remainingSource]

/-- Only finite-product Fubini for the existing complete tail continuation.
This private calculation is shared by the two genuine geometric constructors. -/
private theorem angularPairing_prepend
    (chain : Prefix tree) (choices : Choices chain) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence × AngularVariables d → ℝ≥0∞)
    (hG : Measurable G) :
    (∫⁻ theta, angularPairing chain choices full d epsilon
      (fun state => G (state, theta)) ∂angularMeasure d) =
      ∫⁻ theta : AngularVariables d × Angles chain d, ∫⁻ state,
        fluxProduct chain d full choices epsilon state theta.2 *
          G (restorePrefix chain d full choices epsilon state theta.2, theta.1)
        ∂remainingSource chain d epsilon
        ∂(angularMeasure d).prod (prefixAngularMeasure chain d) := by
  let X := (AngularVariables d × Angles chain d) ×
    Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence
  have dropMeas : Measurable (fun input : X => (input.2, input.1.2)) :=
    measurable_snd.prodMk measurable_fst.snd
  have hRead := (measurable_restorePrefix chain d epsilon full choices).comp
    (f := fun input : X => (input.2, input.1.2)) dropMeas
  have hFlux := (measurable_fluxProduct chain d epsilon full choices).comp
    (f := fun input : X => (input.2, input.1.2)) dropMeas
  have hWhole : Measurable (fun input : X =>
      fluxProduct chain d full choices epsilon input.2 input.1.2 *
        G (restorePrefix chain d full choices epsilon input.2 input.1.2, input.1.1)) :=
    hFlux.mul (hG.comp (hRead.prodMk measurable_fst.fst))
  have hInner := hWhole.lintegral_prod_right' (ν := remainingSource chain d epsilon)
  rw [lintegral_prod _ hInner.aemeasurable]
  rfl

private theorem exists_canonical_pairing (chain : Prefix tree) :
    ∀ (full : data.IsFull), ∃ choices : Choices chain, ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state ∂regularSource data wf d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain *
          angularPairing chain choices full d epsilon Q := by
  induction chain with
  | @stop data wf tree spine =>
      intro full
      refine ⟨PUnit.unit, ?_⟩
      intro d _ epsilon _ Q _
      change (∫⁻ state, Q state ∂regularSource data wf d epsilon) =
        (1 : ℝ≥0∞) * ∫⁻ _theta : PUnit,
          ∫⁻ state, (1 : ℝ≥0∞) * Q state
            ∂regularSource data wf d epsilon ∂Measure.dirac PUnit.unit
      simp only [one_mul, lintegral_dirac]
  | @overlap source target deletion shape free next ih =>
      intro full
      let freeWF := generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨old, oneStep⟩ := exists_lintegral_original_eq_angular_product deletion shape
        deletion.sourceWellFormed.parentAcyclic.definition73AtomLinearization
        deletion.targetWellFormed.parentAcyclic.definition73AtomLinearization
        freeWF.parentAcyclic.definition73AtomLinearization
        deletion.sourceWellFormed.definition73AtomBranchPresentationFamily
        deletion.targetWellFormed.definition73AtomBranchPresentationFamily
        freeWF.definition73AtomBranchPresentationFamily
      obtain ⟨choices, tailLaw⟩ := ih freeFull
      refine ⟨(old, choices), ?_⟩
      intro d hd epsilon he Q hQ
      let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let mu := regularSource A freeWF d epsilon
      letI : SFinite mu :=
        freeWF.parentAcyclic.definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
          freeWF.definition73AtomBranchPresentationFamily epsilon
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1 input.2 *
          Q (restore deletion old epsilon input.1 input.2)
      have hG : Measurable G :=
        (measurable_flux deletion old).mul (hQ.comp (measurable_restore deletion old epsilon))
      have finite : c ^ length next ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have tailIntegral (theta : AngularVariables d) :
          (∫⁻ state, G (state, theta) ∂mu) = c ^ length next *
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta)) :=
        tailLaw d hd epsilon he (fun state => G (state, theta))
          (hG.comp (f := fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (state, theta)) (measurable_id.prodMk measurable_const))
      calc
        _ = c * ∫⁻ state, ∫⁻ theta, G (state, theta) ∂angularMeasure d ∂mu :=
          oneStep d hd epsilon he Q hQ
        _ = c * ∫⁻ theta, ∫⁻ state, G (state, theta) ∂mu ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_lintegral_swap hG.aemeasurable)
        _ = c * ∫⁻ theta, c ^ length next *
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta))
              ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_congr tailIntegral)
        _ = c * (c ^ length next * ∫⁻ theta,
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta))
              ∂angularMeasure d) := by
          rw [lintegral_const_mul' _ _ finite]
        _ = c ^ (length next + 1) *
            angularPairing (.overlap deletion shape free next) (old, choices) full d epsilon Q := by
          rw [← mul_assoc, ← pow_succ']
          apply congrArg (fun value : ℝ≥0∞ => c ^ (length next + 1) * value)
          apply (angularPairing_prepend next choices freeFull d epsilon G hG).trans
          apply lintegral_congr
          intro theta
          apply lintegral_congr
          intro state
          exact (mul_assoc _ _ _).symm
  | @collision source path site kind shape free next ih =>
      intro full
      let freeWF := generalCutOutputData_wellFormed source path (Finset.univ.erase site) true
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      obtain ⟨_port, schedule, _fixed, _unique, oriented⟩ :=
        ActualNormalCNativeFactory.exists_extreme_native_source source path site full kind shape
          path.definition73AtomBranchPresentationFamily
      obtain ⟨geometry⟩ : Nonempty (CGeometry source site) := by
        rcases oriented with top | bottom
        · exact ⟨Sum.inl ⟨schedule, top.2.1⟩⟩
        · exact ⟨Sum.inr ⟨schedule, bottom.2.1⟩⟩
      obtain ⟨choices, tailLaw⟩ := ih freeFull
      refine ⟨(geometry, choices), ?_⟩
      intro d hd epsilon he Q hQ
      let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let mu := regularSource A freeWF d epsilon
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => collisionFlux source path site full kind shape geometry input.1 input.2 *
          Q (collisionRestore source path site full kind shape geometry epsilon input.1 input.2)
      have hG : Measurable G :=
        (measurable_collisionFlux source path site full kind shape geometry).mul
          (hQ.comp (measurable_collisionRestore source path site full kind shape geometry epsilon))
      have finite : c ^ length next ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have tailIntegral (theta : AngularVariables d) :
          (∫⁻ state, G (state, theta) ∂mu) = c ^ length next *
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta)) :=
        tailLaw d hd epsilon he (fun state => G (state, theta))
          (hG.comp (f := fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (state, theta)) (measurable_id.prodMk measurable_const))
      calc
        _ = c * ∫⁻ theta, ∫⁻ state, G (state, theta) ∂mu ∂angularMeasure d :=
          collision_source source path site full kind shape geometry hd he hQ
        _ = c * ∫⁻ theta, c ^ length next *
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta))
              ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_congr tailIntegral)
        _ = c * (c ^ length next * ∫⁻ theta,
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta))
              ∂angularMeasure d) := by
          rw [lintegral_const_mul' _ _ finite]
        _ = c ^ (length next + 1) *
            angularPairing (.collision path site kind shape free next)
              (geometry, choices) full d epsilon Q := by
          rw [← mul_assoc, ← pow_succ']
          apply congrArg (fun value : ℝ≥0∞ => c ^ (length next + 1) * value)
          apply (angularPairing_prepend next choices freeFull d epsilon G hG).trans
          apply lintegral_congr
          intro theta
          apply lintegral_congr
          intro state
          exact (mul_assoc _ _ _).symm

/-- Finite interspersed C/O extraction with the SAME full original Q and
an independently defined existing native remainder. Geometric choices are
made after root fullness but before d, epsilon and Q. No analytic premise
other than measurability and the proved positive angular regime is supplied. -/
theorem exists_lintegral_original_eq_native_angular
    (chain : Prefix tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ choices : Choices chain, ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain *
          nativeAngularPairing chain choices full d epsilon Q := by
  obtain ⟨choices, law⟩ := exists_canonical_pairing chain full
  refine ⟨choices, ?_⟩
  intro d hd epsilon he Q hQ
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    wf.parentAcyclic.definition73AtomLinearization wf.linePathWellFormed
    presentations wf.definition73AtomBranchPresentationFamily epsilon,
    nativeAngularPairing_eq_angularPairing]
  exact law d hd epsilon he Q hQ

/-- Exact original epsilon factor telescopes at every actual C or O cut.
Only the existing kind-independent normal-three count identity is used. -/
theorem ofReal_original_mul_prefix_surfaceScalar (chain : Prefix tree)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (remainderData chain).incidence epsilon) := by
  induction chain with
  | stop _ => simp only [length, remainderData, pow_zero, mul_one]
  | @overlap source target deletion shape free next ih =>
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ (length next + 1) = _
      rw [pow_succ', ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar
          source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) shape d he]
      exact ih
  | @collision source path site kind shape free next ih =>
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ (length next + 1) = _
      rw [pow_succ', ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_generalCut_mul_surfaceScalar
          source path (Finset.univ.erase site) shape d he]
      exact ih

end

end Boltzmann.Molecule.ActualMixedNormalAngularPrefix
