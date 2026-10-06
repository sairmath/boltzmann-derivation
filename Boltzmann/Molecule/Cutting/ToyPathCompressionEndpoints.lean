module

public import Boltzmann.Molecule.Cutting.ToyPathCandidate
public import Boltzmann.HardSphere.Equation588CompressionBondTraversal

/-!
# Literal source endpoints of native compression bonds

The original maximal-run selectors choose a lower top port and an upper
bottom port. Their source edge and side specifications give the exact
source end incidences, and the existing candidate port map gives the tagged
child and parent atoms. In the two-piece path sequence the strict source
index order forces these same occurrences to be in pieces 1 and 2.
No endpoint or port is reconstructed from an aggregate count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The actual selected ports lie on their original endpoint edges. The
candidate child comes from the lower top port and its parent from the upper
bottom port; the shared pushout owner gives equality of the original labels. -/
theorem toy_compression_selected_endpoints
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (bond : Equation588GlobalCompressionBond sequence) :
    let run := equation588GlobalCompressionBondRun bond
    let lower := (sequence.pieces run.lower.1.1).1
    let upper := (sequence.pieces run.upper.1.1).1
    let lowerPort := equation588MaximalEmptyRunCompressionLowerPort run
    let upperPort := equation588MaximalEmptyRunCompressionUpperPort run
    lower.data.incidence.EdgeAtAtomOnSide (lower.data.incidence.portAtom lowerPort) .top
        (lower.wellFormed.lineEndWellFormed.topEndOf run.lower.1.2).1 ∧
      upper.data.incidence.EdgeAtAtomOnSide (upper.data.incidence.portAtom upperPort) .bottom
        (upper.wellFormed.lineEndWellFormed.bottomEndOf run.upper.1.2).1 ∧
      equation588CandidateRawCompressionBondChildAtom bond =
        equation588CandidateRawAtom run.lower.1.1 (lower.data.incidence.portAtom lowerPort) ∧
      equation588CandidateRawCompressionBondParentAtom bond =
        equation588CandidateRawAtom run.upper.1.1 (upper.data.incidence.portAtom upperPort) ∧
      lower.labels run.lower.1.2 = upper.labels run.upper.1.2 := by
  let run := equation588GlobalCompressionBondRun bond
  have hl := equation588MaximalEmptyRunCompressionLowerPort_spec run
  have hu := equation588MaximalEmptyRunCompressionUpperPort_spec run
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · exact ((sequence.pieces run.lower.1.1).1.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨_, rfl, hl.2,
        ((sequence.pieces run.lower.1.1).1.data.incidence.mem_portsOfEdge _ _).mp hl.1⟩
  · exact ((sequence.pieces run.upper.1.1).1.data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨_, rfl, hu.2,
        ((sequence.pieces run.upper.1.1).1.data.incidence.mem_portsOfEdge _ _).mp hu.1⟩
  · exact congrArg (equation588PushoutLineLabel sequence) (run.lower.2.trans run.upper.2.symm)

end
end Boltzmann.HardSphere

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "seq" => sequence parameters hL m hcap₁ hcap₂
local notation "first" => equation588FirstPositiveLayer (terminalLayer parameters hL)
local notation "last" => equation587TerminalPositiveLayer (terminalLayer parameters hL)
local notation "lower" => ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))
local notation "upper" => ToyPathLocal.upper m 2 {1}

private theorem run_endpoints_at_two_pieces
    {owner : Equation588PushoutLine seq}
    (run : Equation588MaximalEmptyRunCompression seq owner) :
    ∃ (l : (lower).data.incidence.Line) (u : (upper).data.incidence.Line)
      (p : (lower).data.incidence.Port) (q : (upper).data.incidence.Port),
      run.lower.1 = ⟨first, l⟩ ∧ run.upper.1 = ⟨last, u⟩ ∧
      equation588MaximalEmptyRunCompressionPortByRole run .leftTop = ⟨first, p⟩ ∧
      equation588MaximalEmptyRunCompressionPortByRole run .rightBottom = ⟨last, q⟩ ∧
      (lower).labels l = (upper).labels u ∧
      (lower).data.incidence.EdgeAtAtomOnSide ((lower).data.incidence.portAtom p) .top
        ((lower).wellFormed.lineEndWellFormed.topEndOf l).1 ∧
      (upper).data.incidence.EdgeAtAtomOnSide ((upper).data.incidence.portAtom q) .bottom
        ((upper).wellFormed.lineEndWellFormed.bottomEndOf u).1 := by
  rcases run with ⟨⟨⟨kl, l⟩, hol⟩, ⟨⟨ku, u⟩, hou⟩, horder, hnl, hnu, hempty⟩
  have hkl := Finset.mem_Icc.mp kl.2
  have hku := Finset.mem_Icc.mp ku.2
  change 1 ≤ kl.1 ∧ kl.1 ≤ 2 at hkl
  change 1 ≤ ku.1 ∧ ku.1 ≤ 2 at hku
  have hklEq : kl = first := Subtype.ext (by change kl.1 = 1; change kl.1 < ku.1 at horder; omega)
  have hkuEq : ku = last := Subtype.ext (by change ku.1 = 2; change kl.1 < ku.1 at horder; omega)
  subst kl
  subst ku
  let run : Equation588MaximalEmptyRunCompression seq owner :=
    ⟨⟨⟨first, l⟩, hol⟩, ⟨⟨last, u⟩, hou⟩, horder, hnl, hnu, hempty⟩
  refine ⟨l, u, equation588MaximalEmptyRunCompressionLowerPort run,
    equation588MaximalEmptyRunCompressionUpperPort run, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact congrArg (equation588PushoutLineLabel seq) (hol.trans hou.symm)
  · have hp := equation588MaximalEmptyRunCompressionLowerPort_spec run
    exact ((lower).data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨_, rfl, hp.2, ((lower).data.incidence.mem_portsOfEdge _ _).mp hp.1⟩
  · have hq := equation588MaximalEmptyRunCompressionUpperPort_spec run
    exact ((upper).data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨_, rfl, hq.2, ((upper).data.incidence.mem_portsOfEdge _ _).mp hq.1⟩

/-- Every actual path-candidate compression bond retains its literal lower
piece-1 line/top port and upper piece-2 line/bottom port. The boundary-port
equalities identify the original selectors, not merely some incidence
witnesses. The original candidate child and parent atoms are their tagged
source port atoms in exactly that order. -/
theorem candidate_compression_endpoints
    (bond : Equation588GlobalCompressionBond seq) :
    ∃ (l : (lower).data.incidence.Line) (u : (upper).data.incidence.Line)
      (p : (lower).data.incidence.Port) (q : (upper).data.incidence.Port),
      (equation588GlobalCompressionBondRun bond).lower.1 = ⟨first, l⟩ ∧
      (equation588GlobalCompressionBondRun bond).upper.1 = ⟨last, u⟩ ∧
      equation588GlobalCompressionBoundaryPort (bond, .leftTop) = ⟨first, p⟩ ∧
      equation588GlobalCompressionBoundaryPort (bond, .rightBottom) = ⟨last, q⟩ ∧
      (lower).labels l = (upper).labels u ∧
      (lower).data.incidence.EdgeAtAtomOnSide ((lower).data.incidence.portAtom p) .top
        ((lower).wellFormed.lineEndWellFormed.topEndOf l).1 ∧
      (upper).data.incidence.EdgeAtAtomOnSide ((upper).data.incidence.portAtom q) .bottom
        ((upper).wellFormed.lineEndWellFormed.bottomEndOf u).1 ∧
      equation588CandidateRawCompressionBondChildAtom bond =
        equation588CandidateRawAtom (sequence := seq) first ((lower).data.incidence.portAtom p) ∧
      equation588CandidateRawCompressionBondParentAtom bond =
        equation588CandidateRawAtom (sequence := seq) last ((upper).data.incidence.portAtom q) := by
  obtain ⟨l, u, p, q, hl, hu, hp, hq, hlabels, hlinc, huinc⟩ :=
    run_endpoints_at_two_pieces parameters hL m hcap₁ hcap₂
      (equation588GlobalCompressionBondRun bond)
  refine ⟨l, u, p, q, hl, hu, hp, hq, hlabels, hlinc, huinc, ?_, ?_⟩
  · change equation588TaggedAtomEquivIdentity seq
      (equation588TaggedPortAtom seq (equation588GlobalCompressionBoundaryPort
        (bond, .leftTop))) = _
    change equation588GlobalCompressionBoundaryPort (bond, .leftTop) = _ at hp
    rw [hp]
    rfl
  · change equation588TaggedAtomEquivIdentity seq
      (equation588TaggedPortAtom seq (equation588GlobalCompressionBoundaryPort
        (bond, .rightBottom))) = _
    change equation588GlobalCompressionBoundaryPort (bond, .rightBottom) = _ at hq
    rw [hq]
    rfl

end
end Boltzmann.Molecule.ToyPathSequence
