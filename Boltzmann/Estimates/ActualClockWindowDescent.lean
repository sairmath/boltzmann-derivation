module

public import Boltzmann.Molecule.ActualNativeKeptFreeReadback

/-!
# Literal clock-window filtering through one actual co-singleton cut

UNCOMPILED scratch draft.

The finite list contains only actual atom pairs and real exponents. A
surviving entry has neither endpoint at the removed site; both endpoints
are decoded through the SAME actual free-output atom equivalence. Mapping
back gives exactly the original filtered list, including order and repeats.

The first owned entry is the first DISTINCT-endpoint window incident to the
site. It returns the actual surviving other atom and unchanged exponent,
with no default atom. Its original inequality follows in either orientation.
No kernel estimate, desired gain, physical count or finite-tail field occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualClockWindowDescent

open Classical Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open GeneralCutRecoveredOutputCoordinates ActualNativeKeptFreeReadback

noncomputable section

/-- Literal endpoint/exponent data, not an analytic assumption package. -/
abbrev ClockWindow (data : MoleculeData) :=
  data.incidence.Atom × data.incidence.Atom × ℝ

/-- The finite conjunction at the supplied signed atom-clock tuple. -/
def clockWindowsHold {data : MoleculeData} (epsilon : ℝ)
    (time : data.incidence.Atom → ℝ) (windows : List (ClockWindow data)) : Prop :=
  ∀ window ∈ windows, |time window.1 - time window.2.1| ≤ epsilon ^ window.2.2

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "j" => (fun atom : (A).incidence.Atom =>
  Subtype.val (generalCutOutputAtomEquiv source wf S true atom))

private def decodeAtom (atom : source.incidence.Atom) (different : atom ≠ site) :
    (A).incidence.Atom :=
  (generalCutOutputAtomEquiv source wf S true).symm ⟨atom, by
    have member : atom ∈ S := Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩
    simp only [member, decide_true]⟩

private theorem original_decodeAtom (atom : source.incidence.Atom)
    (different : atom ≠ site) : j (decodeAtom source wf site atom different) = atom := by
  simp only [decodeAtom, Equiv.apply_symm_apply]

/-- Keep exactly the entries whose two endpoints survive, in original order,
decoding through the actual co-singleton free-output atom equivalence. -/
def survivingClockWindows : List (ClockWindow source) → List (ClockWindow (A))
  | [] => []
  | window :: rest =>
      if survives : window.1 ≠ site ∧ window.2.1 ≠ site then
        (decodeAtom source wf site window.1 survives.1,
          decodeAtom source wf site window.2.1 survives.2, window.2.2) ::
          survivingClockWindows rest
      else survivingClockWindows rest

/-- Return only the first incident DISTINCT-endpoint entry. The other endpoint
is a genuine free atom; equal-endpoint and nonincident entries are skipped. -/
def firstOwnedClockWindow : List (ClockWindow source) → Option ((A).incidence.Atom × ℝ)
  | [] => none
  | window :: rest =>
      if forward : window.1 = site ∧ window.2.1 ≠ site then
        some (decodeAtom source wf site window.2.1 forward.2, window.2.2)
      else if reverse : window.2.1 = site ∧ window.1 ≠ site then
        some (decodeAtom source wf site window.1 reverse.2, window.2.2)
      else firstOwnedClockWindow rest

/-- Mapping survivors back gives the literal original filter, certifying
both endpoint identity and preservation of list order, repeats and exponents. -/
theorem survivingClockWindows_map_original (windows : List (ClockWindow source)) :
    (survivingClockWindows source wf site windows).map
        (fun window => (j window.1, j window.2.1, window.2.2)) =
      windows.filter (fun window => decide (window.1 ≠ site ∧ window.2.1 ≠ site)) := by
  induction windows with
  | nil => rfl
  | cons window rest ih =>
      by_cases survives : window.1 ≠ site ∧ window.2.1 ≠ site
      · simp [survivingClockWindows, survives, original_decodeAtom, ih]
      · simp [survivingClockWindows, survives, ih]

/-- Every retained window holds on the SAME free clock tuple of any actual
cut-output pair when the original recovered clock tuple satisfies the list. -/
theorem clockWindowsHold_surviving_of_recovery
    (windows : List (ClockWindow source)) (epsilon : ℝ) {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
      Definition73AllEdgeRealAssociatedVariables d (B).incidence)
    (original : clockWindowsHold (data := source) epsilon
      (recoverOriginalCutPair source wf S d pair).2 windows) :
    clockWindowsHold (data := A) epsilon pair.1.2
      (survivingClockWindows source wf site windows) := by
  intro window member
  have mapped : (j window.1, j window.2.1, window.2.2) ∈
      (survivingClockWindows source wf site windows).map
        (fun entry => (j entry.1, j entry.2.1, entry.2.2)) :=
    List.mem_map.mpr ⟨window, member, rfl⟩
  rw [survivingClockWindows_map_original] at mapped
  have inOriginal : (j window.1, j window.2.1, window.2.2) ∈ windows :=
    (List.mem_filter.mp mapped).1
  have bound := original _ inOriginal
  change |(recoverOriginalCutPair source wf S d pair).2 (j window.1) -
      (recoverOriginalCutPair source wf S d pair).2 (j window.2.1)| ≤
        epsilon ^ window.2.2 at bound
  rw [recoverOriginalCutPair_free_time, recoverOriginalCutPair_free_time] at bound
  exact bound

/-- The same implication on the literal freeReader of an arbitrary original
state. No fullness, contact, AE, source or clock-matching premise is needed. -/
theorem clockWindowsHold_surviving_freeReader
    (windows : List (ClockWindow source)) (epsilon : ℝ) {d : ℕ}
    (output : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (original : clockWindowsHold (data := source) epsilon output.2 windows) :
    clockWindowsHold (data := A) epsilon (freeReader source wf S d output).2
      (survivingClockWindows source wf site windows) := by
  let pair := generalCutJointOutputState source wf S
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S output)
  have recovery := recoverOriginalCutPair_read source wf S d output
  change recoverOriginalCutPair source wf S d pair = output at recovery
  have recovered : clockWindowsHold (data := source) epsilon
      (recoverOriginalCutPair source wf S d pair).2 windows := by
    rw [recovery]
    exact original
  change clockWindowsHold (data := A) epsilon pair.1.2
    (survivingClockWindows source wf site windows)
  exact clockWindowsHold_surviving_of_recovery source wf site windows epsilon pair recovered

/-- The chosen entry occurs in the original list in one of the two literal
orientations, with the same exponent and an other atom different from site. -/
theorem firstOwnedClockWindow_spec
    (windows : List (ClockWindow source)) (other : (A).incidence.Atom) (upsilon : ℝ)
    (chosen : firstOwnedClockWindow source wf site windows = some (other, upsilon)) :
    ((site, j other, upsilon) ∈ windows ∨ (j other, site, upsilon) ∈ windows) ∧
      j other ≠ site := by
  revert chosen
  induction windows with
  | nil => intro chosen; simp [firstOwnedClockWindow] at chosen
  | cons window rest ih =>
      intro chosen
      rcases window with ⟨left, right, exponent⟩
      by_cases forward : left = site ∧ right ≠ site
      · have same : (decodeAtom source wf site right forward.2, exponent) =
            (other, upsilon) := by
          simpa [firstOwnedClockWindow, forward] using chosen
        have atomSame : decodeAtom source wf site right forward.2 = other :=
          congrArg Prod.fst same
        have exponentSame : exponent = upsilon := congrArg Prod.snd same
        have originalSame : j other = right := by
          rw [← atomSame]
          exact original_decodeAtom source wf site right forward.2
        refine ⟨Or.inl (List.mem_cons.mpr (Or.inl ?_)), ?_⟩
        · simp only [forward.1, originalSame, exponentSame]
        · rw [originalSame]
          exact forward.2
      · by_cases reverse : right = site ∧ left ≠ site
        · have same : (decodeAtom source wf site left reverse.2, exponent) =
              (other, upsilon) := by
            simpa [firstOwnedClockWindow, forward, reverse] using chosen
          have atomSame : decodeAtom source wf site left reverse.2 = other :=
            congrArg Prod.fst same
          have exponentSame : exponent = upsilon := congrArg Prod.snd same
          have originalSame : j other = left := by
            rw [← atomSame]
            exact original_decodeAtom source wf site left reverse.2
          refine ⟨Or.inr (List.mem_cons.mpr (Or.inl ?_)), ?_⟩
          · simp only [reverse.1, originalSame, exponentSame]
          · rw [originalSame]
            exact reverse.2
        · have tailChosen : firstOwnedClockWindow source wf site rest =
              some (other, upsilon) := by
            simpa [firstOwnedClockWindow, forward, reverse] using chosen
          obtain ⟨member, different⟩ := ih tailChosen
          refine ⟨?_, different⟩
          rcases member with member | member
          · exact Or.inl (List.mem_cons.mpr (Or.inr member))
          · exact Or.inr (List.mem_cons.mpr (Or.inr member))

/-- The original conjunction supplies precisely the chosen site-to-other
window, also when its original list entry has the opposite orientation. -/
theorem clockWindowsHold_firstOwned
    (windows : List (ClockWindow source)) (epsilon : ℝ)
    (time : source.incidence.Atom → ℝ) (other : (A).incidence.Atom) (upsilon : ℝ)
    (original : clockWindowsHold (data := source) epsilon time windows)
    (chosen : firstOwnedClockWindow source wf site windows = some (other, upsilon)) :
    |time site - time (j other)| ≤ epsilon ^ upsilon := by
  rcases (firstOwnedClockWindow_spec source wf site windows other upsilon chosen).1 with
    forward | reverse
  · exact original _ forward
  · have bound := original _ reverse
    change |time (j other) - time site| ≤ epsilon ^ upsilon at bound
    rw [abs_sub_comm] at bound
    exact bound

end

end Boltzmann.Estimates.ActualClockWindowDescent
