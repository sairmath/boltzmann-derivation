module

public import Boltzmann.Molecule.ActualTerminalStarBlocks
public import Boltzmann.Molecule.Definition814ActualCutClassProduct

/-!
# Independent vector factors at one actual terminal

The actual terminal STAR chart retains untouched native coordinates and
every original split-class bond located here. Classes first owned here carry
their genuine selected-chain measure in the stable original bond order.
Previously owned classes carry translated residual Diracs at that SAME
earlier original root. A later-owned class has no bond here, proved from the
actual least-owner order; its empty product is retained rather than replaced
by an additional native root.

These factors define the local block law before its equality to the local
native-root image is proved. The terminal STAR law is only the literal
coordinate reindexing through the already proved terminal chart. It is not
defined as an image of the original whole source. Empty groups, empty-edge
components and dimension zero remain. Identification with terminal canonical
contact kernels, actual copied fixed incidence, radial factors and the common
joint profile limit are separate from this vector-source theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNativeVectorLaw

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalOwnedChain ActualTerminalRootGrouping
open ActualTerminalStarBlocks ActualTerminalClassStarSource
open RawIncidence.OvSegment AffectedSegmentPorts SelectedBondConditionalMeasure
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)

abbrev EarlierClass := {edgeClass : OriginalSplitClass tree //
  terminalEquivFin tree (classOwner tree edgeClass) < terminalEquivFin tree terminal}

abbrev NonOwnedClass := {edgeClass : OriginalSplitClass tree //
  classOwner tree edgeClass ≠ terminal}

/-- Actual owner order excludes every bond of a later-owned class here. -/
theorem isEmpty_bondAt_of_later (edgeClass : OriginalSplitClass tree)
    (later : terminalEquivFin tree terminal < terminalEquivFin tree (classOwner tree edgeClass)) :
    IsEmpty (BondAt tree terminal edgeClass) := by
  refine ⟨fun bond => ?_⟩
  have weak := owner_le_of_mem tree edgeClass.val
    (splitClass_bondCount_positive tree edgeClass) terminal bond.val
    ((mem_terminalBonds tree edgeClass.val terminal bond.val).mpr bond.property)
  exact (not_lt_of_ge weak) later

/-- A nonowned bond located here belongs to a strictly earlier owner. -/
theorem owner_before_of_nonowned_bond (edgeClass : NonOwnedClass tree terminal)
    (bond : BondAt tree terminal edgeClass.val) :
    terminalEquivFin tree (classOwner tree edgeClass.val) < terminalEquivFin tree terminal := by
  have weak := owner_le_of_mem tree edgeClass.val.val
    (splitClass_bondCount_positive tree edgeClass.val) terminal bond.val
    ((mem_terminalBonds tree edgeClass.val.val terminal bond.val).mpr bond.property)
  exact lt_of_le_of_ne weak (fun same => edgeClass.property
    ((terminalEquivFin tree).injective same))

/-- The selected owner carrier and BondAt are the SAME original bonds. -/
def ownerBondEquiv (edgeClass : OwnedClass tree terminal) :
    OwnerBond tree edgeClass.val.val (splitClass_bondCount_positive tree edgeClass.val) ≃
      BondAt tree terminal edgeClass.val where
  toFun bond := ⟨bond.val,
    ((mem_terminalBonds tree edgeClass.val.val _ bond.val).mp bond.property).trans
      edgeClass.property⟩
  invFun bond := ⟨bond.val,
    (mem_terminalBonds tree edgeClass.val.val _ bond.val).mpr
      (bond.property.trans edgeClass.property.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Nonowned bonds here are literal members of the owner's complement. -/
def otherBond (edgeClass : NonOwnedClass tree terminal)
    (bond : BondAt tree terminal edgeClass.val) :
    OtherBond tree edgeClass.val.val (splitClass_bondCount_positive tree edgeClass.val) :=
  ⟨bond.val, by
    intro member
    apply edgeClass.property
    exact ((mem_terminalBonds tree edgeClass.val.val _ bond.val).mp member).symm.trans
      bond.property⟩

variable (d : ℕ)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

abbrev OwnedPhases :=
  ∀ edgeClass : OwnedClass tree terminal, BondAt tree terminal edgeClass.val → PhasePoint d

abbrev CopyPhases :=
  ∀ edgeClass : NonOwnedClass tree terminal, BondAt tree terminal edgeClass.val → PhasePoint d

abbrev ClassPhases :=
  ∀ edgeClass : OriginalSplitClass tree, BondAt tree terminal edgeClass → PhasePoint d

/-- Only an actual original-bond reindexing of the independently defined chain. -/
def ownerPhaseEquiv (edgeClass : OwnedClass tree terminal) :
    (OwnerBond tree edgeClass.val.val (splitClass_bondCount_positive tree edgeClass.val) →
      PhasePoint d) ≃ᵐ (BondAt tree terminal edgeClass.val → PhasePoint d) :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d) (ownerBondEquiv tree terminal edgeClass)

def ownerAtChain (edgeClass : OwnedClass tree terminal) :
    Measure (BondAt tree terminal edgeClass.val → PhasePoint d) :=
  (ownerChainMeasure tree edgeClass.val.val (splitClass_bondCount_positive tree edgeClass.val) d).map
    (ownerPhaseEquiv tree terminal d edgeClass)

theorem ownerAtChain_eq_root_map (edgeClass : OwnedClass tree terminal) :
    ownerAtChain tree terminal d edgeClass =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d => fun _ : BondAt tree terminal edgeClass.val => root) := by
  have measurableRoot : Measurable (fun root : PhasePoint d =>
      fun _ : OwnerBond tree edgeClass.val.val
        (splitClass_bondCount_positive tree edgeClass.val) => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  rw [ownerAtChain, ownerChainMeasure, selectedChainMeasure_eq_diagonal,
    Measure.map_map (ownerPhaseEquiv tree terminal d edgeClass).measurable measurableRoot]
  rfl

private theorem embedding_owner_constant (edgeClass : OwnedClass tree terminal) :
    MeasurableEmbedding (fun root : PhasePoint d =>
      fun _ : BondAt tree terminal edgeClass.val => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro left right same
  exact congrFun same (ownerBondEquiv tree terminal edgeClass
    (ownerAnchor tree edgeClass.val.val (splitClass_bondCount_positive tree edgeClass.val)))

def ownedChains : Measure (OwnedPhases tree terminal d) :=
  Measure.pi (ownerAtChain tree terminal d)

private instance ownerAtChain_sigmaFinite (edgeClass : OwnedClass tree terminal) :
    SigmaFinite (ownerAtChain tree terminal d edgeClass) := by
  rw [ownerAtChain_eq_root_map]
  exact (embedding_owner_constant tree terminal d edgeClass).sigmaFinite_map

private instance ownedChains_sigmaFinite : SigmaFinite (ownedChains tree terminal d) :=
  Measure.pi.sigmaFinite _

def constantOwned (roots : OwnedClass tree terminal → PhasePoint d) :
    OwnedPhases tree terminal d := fun edgeClass _ => roots edgeClass

theorem measurable_constantOwned : Measurable (constantOwned tree terminal d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    measurable_pi_apply edgeClass

theorem ownedChains_eq_root_map : ownedChains tree terminal d =
    (volume : Measure (OwnedClass tree terminal → PhasePoint d)).map
      (constantOwned tree terminal d) := by
  classical
  letI : ∀ edgeClass : OwnedClass tree terminal,
      SigmaFinite ((volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d => fun _ : BondAt tree terminal edgeClass.val => root)) :=
    fun edgeClass => (embedding_owner_constant tree terminal d edgeClass).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : OwnedClass tree terminal =>
        (volume : Measure (PhasePoint d)).map
          (fun root : PhasePoint d => fun _ : BondAt tree terminal edgeClass.val => root)) := by
      unfold ownedChains
      congr 1
      funext edgeClass
      exact ownerAtChain_eq_root_map tree terminal d edgeClass
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : OwnedClass tree terminal => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : OwnedClass tree terminal) (root : PhasePoint d)
        (_ : BondAt tree terminal edgeClass.val) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

/-- No later/current root is an input to the copied coordinates. -/
def copies (earlier : EarlierClass tree terminal → PhasePoint d) : CopyPhases tree terminal d :=
  fun edgeClass bond => earlier
    ⟨edgeClass.val, owner_before_of_nonowned_bond tree terminal edgeClass bond⟩

theorem measurable_copies : Measurable (copies tree terminal d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
    measurable_pi_apply
      (⟨edgeClass.val, owner_before_of_nonowned_bond tree terminal edgeClass bond⟩ :
        EarlierClass tree terminal)

def copyProduct (earlier : EarlierClass tree terminal → PhasePoint d) :
    Measure (CopyPhases tree terminal d) :=
  Measure.pi fun edgeClass : NonOwnedClass tree terminal =>
    Measure.pi fun bond : BondAt tree terminal edgeClass.val =>
      definition814SerialResidualDirac (copies tree terminal d earlier edgeClass bond)

theorem copyProduct_eq_dirac (earlier : EarlierClass tree terminal → PhasePoint d) :
    copyProduct tree terminal d earlier = Measure.dirac (copies tree terminal d earlier) := by
  classical
  unfold copyProduct
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  have inner (edgeClass : NonOwnedClass tree terminal) :
      Measure.pi (fun bond : BondAt tree terminal edgeClass.val =>
        Measure.dirac (copies tree terminal d earlier edgeClass bond)) =
      Measure.dirac (copies tree terminal d earlier edgeClass) :=
    ActualCutClassProduct.finitePiDirac _
  simp_rw [inner]
  exact ActualCutClassProduct.finitePiDirac _

/-- The actual complement-copy measure restricts to precisely these bond
coordinates, including an empty terminal block, with no lost mass factor. -/
theorem map_ownerCopyFiber_restrict (edgeClass : NonOwnedClass tree terminal)
    (free : OwnerBond tree edgeClass.val.val
      (splitClass_bondCount_positive tree edgeClass.val) → PhasePoint d) :
    (ownerCopyFiber tree edgeClass.val.val
      (splitClass_bondCount_positive tree edgeClass.val) d free).map
        (fun phases bond => phases (otherBond tree terminal edgeClass bond)) =
      Measure.pi (fun _ : BondAt tree terminal edgeClass.val =>
        definition814SerialResidualDirac
          (free (ownerAnchor tree edgeClass.val.val
            (splitClass_bondCount_positive tree edgeClass.val)))) := by
  classical
  rw [ownerCopyFiber, complementCopyFiber_eq_dirac,
    Measure.map_dirac' (measurable_pi_iff.mpr fun bond =>
      measurable_pi_apply (otherBond tree terminal edgeClass bond))]
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  exact (ActualCutClassProduct.finitePiDirac _).symm

/-- Actual class-index partition; it does not collapse off-diagonal inputs. -/
def classSplit : ClassPhases tree terminal d ≃ᵐ
    (OwnedPhases tree terminal d × CopyPhases tree terminal d) :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun edgeClass : OriginalSplitClass tree => BondAt tree terminal edgeClass → PhasePoint d)
    (fun edgeClass => classOwner tree edgeClass = terminal)

/-- Independent selected chains and residual copies, then exact class reindexing. -/
def classMeasure (earlier : EarlierClass tree terminal → PhasePoint d) :
    Measure (ClassPhases tree terminal d) :=
  ((ownedChains tree terminal d).prod (copyProduct tree terminal d earlier)).map
    (classSplit tree terminal d).symm

def classRootReader (earlier : EarlierClass tree terminal → PhasePoint d)
    (roots : OwnedClass tree terminal → PhasePoint d) : ClassPhases tree terminal d :=
  (classSplit tree terminal d).symm
    (constantOwned tree terminal d roots, copies tree terminal d earlier)

theorem measurable_classRootReader (earlier : EarlierClass tree terminal → PhasePoint d) :
    Measurable (classRootReader tree terminal d earlier) :=
  (classSplit tree terminal d).symm.measurable.comp
    ((measurable_constantOwned tree terminal d).prodMk measurable_const)

theorem measurable_classRootReader_joint :
    Measurable (fun pair : (EarlierClass tree terminal → PhasePoint d) ×
        (OwnedClass tree terminal → PhasePoint d) =>
      classRootReader tree terminal d pair.1 pair.2) :=
  (classSplit tree terminal d).symm.measurable.comp
    (((measurable_constantOwned tree terminal d).comp measurable_snd).prodMk
      ((measurable_copies tree terminal d).comp measurable_fst))

theorem classRootReader_owned (earlier : EarlierClass tree terminal → PhasePoint d)
    (roots : OwnedClass tree terminal → PhasePoint d) (edgeClass : OwnedClass tree terminal)
    (bond : BondAt tree terminal edgeClass.val) :
    classRootReader tree terminal d earlier roots edgeClass.val bond = roots edgeClass := by
  change ((if h : classOwner tree edgeClass.val = terminal
    then constantOwned tree terminal d roots ⟨edgeClass.val, h⟩
    else copies tree terminal d earlier ⟨edgeClass.val, h⟩) :
      BondAt tree terminal edgeClass.val → PhasePoint d) bond = _
  rw [dite_eq_left edgeClass.property]
  rfl

theorem classRootReader_nonowned (earlier : EarlierClass tree terminal → PhasePoint d)
    (roots : OwnedClass tree terminal → PhasePoint d) (edgeClass : NonOwnedClass tree terminal)
    (bond : BondAt tree terminal edgeClass.val) :
    classRootReader tree terminal d earlier roots edgeClass.val bond =
      earlier ⟨edgeClass.val, owner_before_of_nonowned_bond tree terminal edgeClass bond⟩ := by
  change ((if h : classOwner tree edgeClass.val = terminal
    then constantOwned tree terminal d roots ⟨edgeClass.val, h⟩
    else copies tree terminal d earlier ⟨edgeClass.val, h⟩) :
      BondAt tree terminal edgeClass.val → PhasePoint d) bond = _
  rw [dite_eq_right edgeClass.property]
  rfl

/-- Local one-root-per-owner normalization, proved after independent definition. -/
theorem classMeasure_eq_root_map (earlier : EarlierClass tree terminal → PhasePoint d) :
    classMeasure tree terminal d earlier =
      (volume : Measure (OwnedClass tree terminal → PhasePoint d)).map
        (classRootReader tree terminal d earlier) := by
  classical
  rw [classMeasure, copyProduct_eq_dirac, Measure.prod_dirac, ownedChains_eq_root_map,
    Measure.map_map measurable_prodMk_right (measurable_constantOwned tree terminal d)]
  rw [Measure.map_map (classSplit tree terminal d).symm.measurable
    (measurable_prodMk_right.comp (measurable_constantOwned tree terminal d))]
  rfl

abbrev RootInput :=
  (UntouchedOwned tree terminal → PhasePoint d) × (OwnedClass tree terminal → PhasePoint d)

def rootMeasure : Measure (RootInput tree terminal d) :=
  (volume : Measure (UntouchedOwned tree terminal → PhasePoint d)).prod
    (volume : Measure (OwnedClass tree terminal → PhasePoint d))

/-- Native untouched volume and the independently defined actual class factors. -/
def blockMeasure (earlier : EarlierClass tree terminal → PhasePoint d) :
    Measure (TerminalPhaseBlocks tree d terminal) :=
  (volume : Measure (UntouchedOwned tree terminal → PhasePoint d)).prod
    (classMeasure tree terminal d earlier)

def blockRootReader (earlier : EarlierClass tree terminal → PhasePoint d)
    (input : RootInput tree terminal d) : TerminalPhaseBlocks tree d terminal :=
  (input.1, classRootReader tree terminal d earlier input.2)

theorem measurePreserving_blockRootReader (earlier : EarlierClass tree terminal → PhasePoint d) :
    MeasurePreserving (blockRootReader tree terminal d earlier) (rootMeasure tree terminal d)
      (blockMeasure tree terminal d earlier) := by
  classical
  have classes : MeasurePreserving (classRootReader tree terminal d earlier)
      (volume : Measure (OwnedClass tree terminal → PhasePoint d))
      (classMeasure tree terminal d earlier) :=
    ⟨measurable_classRootReader tree terminal d earlier,
      (classMeasure_eq_root_map tree terminal d earlier).symm⟩
  exact (MeasurePreserving.id
    (volume : Measure (UntouchedOwned tree terminal → PhasePoint d))).prod classes

/-- Reindex the independent block law through the literal terminal STAR chart. -/
def vectorMeasure (earlier : EarlierClass tree terminal → PhasePoint d) :
    Measure (Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence) :=
  (blockMeasure tree terminal d earlier).map (terminalPhaseEquiv tree d terminal)

theorem measurePreserving_terminalReader (earlier : EarlierClass tree terminal → PhasePoint d) :
    MeasurePreserving
      (fun input => terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input))
      (rootMeasure tree terminal d) (vectorMeasure tree terminal d earlier) := by
  have reindex : MeasurePreserving (terminalPhaseEquiv tree d terminal)
      (blockMeasure tree terminal d earlier) (vectorMeasure tree terminal d earlier) :=
    ⟨(terminalPhaseEquiv tree d terminal).measurable, rfl⟩
  exact reindex.comp (measurePreserving_blockRootReader tree terminal d earlier)

/-- Earlier roots are restrictions of the SAME original grouped root family. -/
def earlierRoots (grouped : GroupedRootBlocks tree d) : EarlierClass tree terminal → PhasePoint d :=
  fun edgeClass => grouped.2 (classOwner tree edgeClass.val) ⟨edgeClass.val, rfl⟩

theorem blockRootReader_grouped (grouped : GroupedRootBlocks tree d) :
    blockRootReader tree terminal d (earlierRoots tree terminal d grouped)
        (grouped.1 terminal, grouped.2 terminal) = groupedPhases tree d terminal grouped := by
  apply Prod.ext
  · rfl
  · funext edgeClass bond
    change classRootReader tree terminal d (earlierRoots tree terminal d grouped)
      (grouped.2 terminal) edgeClass bond =
        (groupedPhases tree d terminal grouped).2 edgeClass bond
    by_cases owned : classOwner tree edgeClass = terminal
    · rw [show classRootReader tree terminal d (earlierRoots tree terminal d grouped)
          (grouped.2 terminal) edgeClass bond = grouped.2 terminal ⟨edgeClass, owned⟩ from
        classRootReader_owned tree terminal d _ _ ⟨edgeClass, owned⟩ bond]
      exact (rootGrouping_symm_owned tree d grouped.2 terminal ⟨edgeClass, owned⟩).symm
    · exact classRootReader_nonowned tree terminal d _ _ ⟨edgeClass, owned⟩ bond

/-- SAME measurable terminal observable; native volume is not normalized to probability. -/
theorem lintegral_vectorMeasure (earlier : EarlierClass tree terminal → PhasePoint d)
    (Q : Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂vectorMeasure tree terminal d earlier) =
      ∫⁻ input, Q (terminalPhaseEquiv tree d terminal
        (blockRootReader tree terminal d earlier input)) ∂rootMeasure tree terminal d := by
  rw [← (measurePreserving_terminalReader tree terminal d earlier).map_eq]
  exact lintegral_map hQ (measurePreserving_terminalReader tree terminal d earlier).measurable

end

end Boltzmann.Molecule.ActualTerminalNativeVectorLaw
