module

public import Boltzmann.Molecule.ActualDeepCopiedClassRoot
public import Boltzmann.Molecule.ActualTerminalStarBlocks
public import Boltzmann.Molecule.Definition814ActualCutClassProduct

/-!
# Deep copied STAR factors at the actual inherited boundary

For a specified actual creation event, keep ALL terminal STAR coordinates
which originated as bonds of its original split class. They may now be FREE
ends, and need not be native terminal bonds or one terminal maximal class.
Prove the literal carrier equivalence, then map the independently defined
owner-complement Dirac product to these actual coordinates. The resulting
factor is exactly the native residual-Dirac product at THIS inherited fixed
value on the SAME grouped original source. Empty fibers retain unit mass.

This is the concrete vector-copy factor needed before inserting the retained
contact kernels in (9.64). Coverage of all earlier-owned STAR blocks by actual
events and identification of radial/clock/contact factors remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeepCopiedStarFiber

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open ActualCreatedEventOrigin ActualCreatedClassSplit ActualDeepCopiedClassRoot
open ActualTerminalAtomPartition ActualTerminalClassStarSource ActualTerminalRootGrouping
open ActualTerminalOwnedChain ActualTerminalStarBlocks
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open RawIncidence.OvSegment AffectedSegmentPorts SelectedBondConditionalMeasure
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)
  (edgeClass : OriginalSplitClass tree)

/-- Actual terminal STAR labels of this original bond class, including
original bonds which the cut has changed into free ends. -/
abbrev ClassStar :=
  {edge : Definition73StarEdge (terminalData tree terminal).incidence //
    ∃ bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val),
      terminalStarSigmaEquiv tree ⟨terminal, edge⟩ =
        starBlockEquiv tree (Sum.inr ⟨edgeClass, bond⟩)}

def bondStar (bond : BondAt tree terminal edgeClass) : ClassStar tree terminal edgeClass :=
  ⟨terminalStarBlocksEquiv tree terminal (Sum.inr ⟨edgeClass, bond⟩),
    bond.val, terminalStarBlocks_bond tree terminal edgeClass bond⟩

/-- Every coordinate is retained once, without asserting that it is still
a native bond. This is a literal finite-carrier bijection. -/
def bondStarEquiv : BondAt tree terminal edgeClass ≃ ClassStar tree terminal edgeClass :=
  Equiv.ofBijective (bondStar tree terminal edgeClass) (by
    constructor
    · intro left right same
      have sameVal : (bondStar tree terminal edgeClass left).val =
          (bondStar tree terminal edgeClass right).val :=
        congrArg (fun entry : ClassStar tree terminal edgeClass => entry.val) same
      change terminalStarBlocksEquiv tree terminal _ =
        terminalStarBlocksEquiv tree terminal _ at sameVal
      have blocks := (terminalStarBlocksEquiv tree terminal).injective sameVal
      exact (sigma_mk_injective (β := fun classIndex : OriginalSplitClass tree =>
        BondAt tree terminal classIndex)) (Sum.inr.inj blocks)
    · intro edge
      obtain ⟨bond, readback⟩ := edge.property
      have located : bondTerminal tree edgeClass.val bond = terminal := by
        change ((terminalStarSigmaEquiv tree).symm
          (starBlockEquiv tree (Sum.inr ⟨edgeClass, bond⟩))).1 = terminal
        rw [← readback, Equiv.symm_apply_apply]
      refine ⟨⟨bond, located⟩, Subtype.ext ?_⟩
      exact (sigma_mk_injective
        (β := fun loc : TerminalComponent tree =>
          Definition73StarEdge (terminalData tree loc).incidence))
        ((terminalStarSigmaEquiv tree).injective
          ((terminalStarBlocks_bond tree terminal edgeClass ⟨bond, located⟩).trans
            readback.symm)))

variable (event : CreatedEvent tree)

local notation "J" => Sigma.fst (createdFixedLocation tree event)
local notation "C" => createdOriginalClass tree event
local notation "H" => splitClass_bondCount_positive tree (createdOriginalClass tree event)


/-- Every retained bond in this later terminal belongs to the owner's
actual complement, not to a newly sampled root. -/
def eventOtherBond (bond : BondAt tree J (C)) :
    OtherBond tree (C).val H :=
  ⟨bond.val, by
    intro member
    have located := (mem_terminalBonds tree (C).val _ bond.val).mp member
    have same : classOwner tree (C) = J := located.symm.trans bond.property
    have before := createdOriginalClass_owner_before tree event
    rw [same] at before
    exact (lt_irrefl _ before)⟩

variable (d : ℕ)

/-- Restrict actual complement coordinates, then relabel by actual terminal
STAR labels. Empty carriers require no special nonemptiness assumption. -/
def copyStarReader (phases : OtherBond tree (C).val H → PhasePoint d) :
    ClassStar tree J (C) → PhasePoint d :=
  fun edge => phases (eventOtherBond tree event
    ((bondStarEquiv tree J (C)).symm edge))

theorem measurable_copyStarReader : Measurable (copyStarReader tree event d) :=
  measurable_pi_iff.mpr fun edge => measurable_pi_apply
    (eventOtherBond tree event ((bondStarEquiv tree J (C)).symm edge))

/-- Independent residual-copy product, now at the literal actual fixed
parameter. It is not defined as a pushforward of the source. -/
def nativeCopyFactor (fixed :
    Definition73FixedPhaseConfiguration d (terminalData tree J).incidence) :
    Measure (ClassStar tree J (C) → PhasePoint d) :=
  Measure.pi fun _ : ClassStar tree J (C) =>
    definition814SerialResidualDirac (fixed (createdFixedLocation tree event).2)

theorem nativeCopyFactor_eq_dirac (fixed :
    Definition73FixedPhaseConfiguration d (terminalData tree J).incidence) :
    nativeCopyFactor tree event d fixed = Measure.dirac
      (fun _ : ClassStar tree J (C) => fixed (createdFixedLocation tree event).2) := by
  unfold nativeCopyFactor
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  exact ActualCutClassProduct.finitePiDirac _

/-- Exact measure equality at the SAME actual inherited boundary, with
all original fixed parameters and signed clocks retained. No support-only
argument or supplied source/anchor equality is used. -/
theorem map_ownerCopyFiber_eq_nativeCopyFactor
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (grouped : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    (ownerCopyFiber tree (C).val H d
      (fun _ => grouped.2 (classOwner tree (C)) ⟨(C), rfl⟩)).map
        (copyStarReader tree event d) =
      nativeCopyFactor tree event d
        (terminalFixedParameters tree d fixed
          (terminalMeasurableEquiv tree d
            (starReader tree d (groupedBlockReader tree d grouped), times)) J) := by
  rw [ownerCopyFiber, complementCopyFiber_eq_dirac,
    Measure.map_dirac' (measurable_copyStarReader tree event d),
    nativeCopyFactor_eq_dirac, createdFixed_eq_originalClassRoot]
  rfl

/-- The same measurable observable sees the actual fixed-boundary factor.
No compact support, continuity or independently approximated indicator is
needed for this already proved equality of positive vector measures. -/
theorem lintegral_ownerCopyFiber_nativeCopyFactor
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (grouped : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ)
    (Q : (ClassStar tree J (C) → PhasePoint d) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ phases, Q (copyStarReader tree event d phases)
      ∂ownerCopyFiber tree (C).val H d
        (fun _ => grouped.2 (classOwner tree (C)) ⟨(C), rfl⟩)) =
      ∫⁻ phases, Q phases ∂nativeCopyFactor tree event d
        (terminalFixedParameters tree d fixed
          (terminalMeasurableEquiv tree d
            (starReader tree d (groupedBlockReader tree d grouped), times)) J) := by
  rw [← map_ownerCopyFiber_eq_nativeCopyFactor]
  exact (lintegral_map hQ (measurable_copyStarReader tree event d)).symm

end

end Boltzmann.Molecule.ActualDeepCopiedStarFiber
