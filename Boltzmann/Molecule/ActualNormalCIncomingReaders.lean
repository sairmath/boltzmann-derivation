module

public import Boltzmann.Molecule.ActualNormalCPhaseSplit

/-!
# The actual normal-C incoming anchor and missing phase

The first incoming line of the SAME chosen C presentation lies in the
literal actual-free line image. Its phase therefore reads the actual
free child's current live tuple, independently of the newly integrated
missing phase. The second incoming line reads exactly that missing phase.
This is the finite coordinate bridge needed by the actual last-C local
kernel and its fixed-first angular formula. No kernel or source equality,
alignment premise, or normalized conditional law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCIncomingReaders

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCPhaseSplit LiveLineRestriction

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

/-- The actual first C strand is in the free carrier, not the omitted
second strand. The witness is chosen before all analytic parameters. -/
theorem exists_first_free_line (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    ∃ line : (Free).Line,
      freeLineEmbedding source wf site full kind shape line =
        (M).lineOfEdge ((M).portEdge
          (sitePresentation source wf site full kind shape).bottomFirst) := by
  let p := sitePresentation source wf site full kind shape
  let pair : (M).BottomPortPair site :=
    ⟨p.bottomFirst, p.bottomSecond, p.bottomFirst_ne_second, p.bottomPortsAt_eq_pair⟩
  have different : (M).lineOfEdge ((M).portEdge p.bottomFirst) ≠
      (M).lineOfEdge ((M).portEdge p.bottomSecond) :=
    pair.lineOfPortEdge_ne wf.linePathWellFormed
  let e := lineSumEquiv source wf site full kind shape
  obtain ⟨label, read⟩ := e.surjective ((M).lineOfEdge ((M).portEdge p.bottomFirst))
  cases label with
  | inl line =>
      refine ⟨line, ?_⟩
      exact (lineSumEquiv_inl source wf site full kind shape line).symm.trans read
  | inr point =>
      cases point
      have missing := (lineSumEquiv_spec source wf site full kind shape).2.1
      exact False.elim (different (read.symm.trans missing))

/-- The literal free line underlying the connecting C strand. -/
def firstFreeLine (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) : (Free).Line :=
  Classical.choose (exists_first_free_line source wf site full kind shape)

theorem firstFreeLine_read (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) :
    freeLineEmbedding source wf site full kind shape
      (firstFreeLine source wf site full kind shape) =
        (M).lineOfEdge ((M).portEdge
          (sitePresentation source wf site full kind shape).bottomFirst) :=
  Classical.choose_spec (exists_first_free_line source wf site full kind shape)

/-- The first phase comes from the SAME actual free tuple. In particular
it does not change when the additional original phase is integrated. -/
theorem assembleLive_first (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (free : Definition73LinePhaseConfiguration d (Free)) (phase : PhasePoint d) :
    assembleLive source wf site full kind shape free phase
      ((M).lineOfEdge ((M).portEdge
        (sitePresentation source wf site full kind shape).bottomFirst)) =
      free (firstFreeLine source wf site full kind shape) := by
  rw [← firstFreeLine_read source wf site full kind shape]
  exact congrFun (lineRestrict_assembleLive source wf site full kind shape free phase)
    (firstFreeLine source wf site full kind shape)

/-- The second phase is precisely the genuine omitted original line. -/
theorem assembleLive_second (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (free : Definition73LinePhaseConfiguration d (Free)) (phase : PhasePoint d) :
    assembleLive source wf site full kind shape free phase
      ((M).lineOfEdge ((M).portEdge
        (sitePresentation source wf site full kind shape).bottomSecond)) = phase := by
  rw [← missingLine_eq_bottomSecond source wf site full kind shape]
  exact assembleLive_missing source wf site full kind shape free phase

/-- Actual original incoming ordered pair at the reconstructed prefix.
The current connecting anchor comes from the free child's OWN complete
forward history; the second input is exactly the single native phase. -/
theorem reconstructPrefix_incomingPair
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    let p := sitePresentation source wf site full kind shape
    let live := (reconstructPrefix source wf site full kind shape (d := d)
      schedule presentations phase history).1
    (live ((M).lineOfEdge ((M).portEdge p.bottomFirst)),
      live ((M).lineOfEdge ((M).portEdge p.bottomSecond))) =
      (((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
        freePath (freePresentations source wf site presentations) (Free).atomCount le_rfl history)
          (firstFreeLine source wf site full kind shape), phase) := by
  exact Prod.ext (assembleLive_first source wf site full kind shape _ phase)
    (assembleLive_second source wf site full kind shape _ phase)

end

end Boltzmann.Molecule.ActualNormalCIncomingReaders
