module

public import Boltzmann.Molecule.Cutting.ToyPathCandidatePortParticles
public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonParticipation
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Original candidate line incidence and actual event participation

Two explicitly named original ports identify the two actual particle lines
at every native atom. The existing well-formed two-line arity excludes a
third line; no equivalence is selected from a cardinality equality. The
static incidence identity then composes with the actual separated-trajectory
participation theorem, retaining the original event-time formula.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "S" => sequence parameters hL m hcap₁ hcap₂
local notation "M" => candidate parameters hL m hcap₁ hcap₂
local notation "rankOf" => candidateLineEquivParticle parameters hL m hcap₁ hcap₂
local notation "indexOf" => candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂

private theorem port_rank_of_target (piece : PositiveCumulantLayerIndex 2)
    (port : ((S).pieces piece).1.data.incidence.Port) (rank : Fin ((2 * m + 2) + 2))
    (h : rankOf ((M).data.incidence.lineOfEdge
      (equation588CandidateRawPortTargetEdge (sequence := S) piece port)) = rank) :
    rankOf ((M).data.incidence.lineOfEdge ((M).data.incidence.portEdge
      (equation588CandidateRawPort (sequence := S) piece port))) = rank :=
  (congrArg (fun edge => rankOf ((M).data.incidence.lineOfEdge edge))
    (equation588CandidateRawPort_edge (sequence := S) piece port)).trans h

private theorem incidence_of_two_actual_ports
    (atom : (M).data.incidence.Atom) (line : (M).data.incidence.Line)
    (p q : (M).data.incidence.Port) (first second : Fin ((2 * m + 2) + 2))
    (hp : (M).data.incidence.portAtom p = atom) (hq : (M).data.incidence.portAtom q = atom)
    (hpRank : rankOf ((M).data.incidence.lineOfEdge ((M).data.incidence.portEdge p)) = first)
    (hqRank : rankOf ((M).data.incidence.lineOfEdge ((M).data.incidence.portEdge q)) = second)
    (hne : first ≠ second) :
    (M).data.incidence.AtomOnLine atom line ↔ rankOf line = first ∨ rankOf line = second := by
  classical
  let ranks := ((M).data.incidence.linesAtAtom atom).image rankOf
  have hfirst : first ∈ ranks := Finset.mem_image.mpr
    ⟨_, ((M).data.incidence.mem_linesAtAtom atom _).mpr ⟨p, hp, rfl⟩, hpRank⟩
  have hsecond : second ∈ ranks := Finset.mem_image.mpr
    ⟨_, ((M).data.incidence.mem_linesAtAtom atom _).mpr ⟨q, hq, rfl⟩, hqRank⟩
  have hcard : ranks.card ≤ 2 := by
    refine Finset.card_image_le.trans ?_
    exact ((M).data.incidence.card_linesAtAtom (M).wellFormed.linePathWellFormed
      (M).wellFormed.atomsHaveTwoTopPorts (M).wellFormed.atomsHaveTwoBottomPorts atom).le
  have heq : ({first, second} : Finset _) = ranks :=
    Finset.eq_of_subset_of_card_le (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hfirst, hsecond⟩) (by simpa [hne] using hcard)
  have hmem : (M).data.incidence.AtomOnLine atom line ↔ rankOf line ∈ ranks := by
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨line, ((M).data.incidence.mem_linesAtAtom atom line).mpr h, rfl⟩
    · intro h
      obtain ⟨source, hsource, hequal⟩ := Finset.mem_image.mp h
      have : source = line := (rankOf).injective hequal
      subst source
      exact ((M).data.incidence.mem_linesAtAtom atom line).mp hsource
  rw [hmem, ← heq]
  simp

private def isolatedPort (second : Bool) : ToyPathIsolated.piece.Port :=
  (ToyLayerChainFixture.raw 2).toyFreePortEquiv ToyPathIsolated.atoms |>.symm
    ⟨if second then ⟨17⟩ else ⟨16⟩, by
      rw [ToyPathIsolated.source_ports]; cases second <;> simp⟩

private theorem isolatedPort_owner (second : Bool) :
    ((ToyLayerChainFixture.raw 2).toyFreeLineEquiv ToyPathIsolated.atoms
      (ToyPathIsolated.piece.lineOfEdge (ToyPathIsolated.piece.portEdge (isolatedPort second)))).1 =
      (if second then ⟨4⟩ else ⟨3⟩) := by
  rw [RawIncidence.toyFreePiece_lineOfEdge, RawIncidence.toyFreePiece_portEdge]
  have hp : ((ToyLayerChainFixture.raw 2).toyFreePortEquiv ToyPathIsolated.atoms
      (isolatedPort second)).1 = (if second then ⟨17⟩ else ⟨16⟩) :=
    congrArg Subtype.val ((ToyLayerChainFixture.raw 2).toyFreePortEquiv ToyPathIsolated.atoms
      |>.apply_symm_apply _)
  rw [hp]
  cases second <;> rfl

private theorem lower_incidence (atom : Fin (2 * m + 1)) (line : (M).data.incidence.Line) :
    (M).data.incidence.AtomOnLine
      (equation588CandidateRawAtom (sequence := S)
        (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) (RawIncidence.inlAtom (ToyPathCore.raw m) ToyPathIsolated.piece (ToyPathCore.atom m atom))) line ↔
      rankOf line = Fin.castAdd 2 atom.castSucc ∨ rankOf line = Fin.castAdd 2 atom.succ := by
  let actualAtom := equation588CandidateRawAtom (sequence := S)
    (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) (RawIncidence.inlAtom (ToyPathCore.raw m) ToyPathIsolated.piece (ToyPathCore.atom m atom))
  let p := equation588CandidateRawPort (sequence := S)
    (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) (RawIncidence.inlPort (ToyPathCore.raw m) ToyPathIsolated.piece (ToyPathCore.port m atom 0))
  let q := equation588CandidateRawPort (sequence := S)
    (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) (RawIncidence.inlPort (ToyPathCore.raw m) ToyPathIsolated.piece (ToyPathCore.port m atom 1))
  have hi := candidateAtomEquivEventIndex_lower_core parameters hL m hcap₁ hcap₂ atom
  have hp : (M).data.incidence.portAtom p = actualAtom := (indexOf).injective
    ((candidatePortEvent_lower_core parameters hL m hcap₁ hcap₂ atom 0).1.trans hi.symm)
  have hq : (M).data.incidence.portAtom q = actualAtom := (indexOf).injective
    ((candidatePortEvent_lower_core parameters hL m hcap₁ hcap₂ atom 1).1.trans hi.symm)
  apply incidence_of_two_actual_ports parameters hL m hcap₁ hcap₂ actualAtom line p q
    (Fin.castAdd 2 atom.castSucc) (Fin.castAdd 2 atom.succ) hp hq
  · exact port_rank_of_target parameters hL m hcap₁ hcap₂ _ _ _
      (candidatePortParticle_lower_core parameters hL m hcap₁ hcap₂ atom 0)
  · exact port_rank_of_target parameters hL m hcap₁ hcap₂ _ _ _
      (candidatePortParticle_lower_core parameters hL m hcap₁ hcap₂ atom 1)
  · intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ] at hval
    omega

private theorem upper_incidence (atom : Fin (2 * m + 1)) (line : (M).data.incidence.Line) :
    (M).data.incidence.AtomOnLine
      (equation588CandidateRawAtom (sequence := S)
        (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) (RawIncidence.inlAtom (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence) RawIncidence.emptyLineIncidence (RawIncidence.inlAtom (ToyPathCore.raw m) RawIncidence.emptyLineIncidence (ToyPathCore.atom m atom)))) line ↔
      rankOf line = Fin.castAdd 2 atom.castSucc ∨ rankOf line = Fin.castAdd 2 atom.succ := by
  let actualAtom := equation588CandidateRawAtom (sequence := S)
    (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) (RawIncidence.inlAtom (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence) RawIncidence.emptyLineIncidence (RawIncidence.inlAtom (ToyPathCore.raw m) RawIncidence.emptyLineIncidence (ToyPathCore.atom m atom)))
  let p := equation588CandidateRawPort (sequence := S)
    (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) (RawIncidence.inlPort (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence) RawIncidence.emptyLineIncidence (RawIncidence.inlPort (ToyPathCore.raw m) RawIncidence.emptyLineIncidence (ToyPathCore.port m atom 0)))
  let q := equation588CandidateRawPort (sequence := S)
    (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) (RawIncidence.inlPort (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence) RawIncidence.emptyLineIncidence (RawIncidence.inlPort (ToyPathCore.raw m) RawIncidence.emptyLineIncidence (ToyPathCore.port m atom 1)))
  have hi := candidateAtomEquivEventIndex_upper_core parameters hL m hcap₁ hcap₂ atom
  have hp : (M).data.incidence.portAtom p = actualAtom := (indexOf).injective
    ((candidatePortEvent_upper_core parameters hL m hcap₁ hcap₂ atom 0).1.trans hi.symm)
  have hq : (M).data.incidence.portAtom q = actualAtom := (indexOf).injective
    ((candidatePortEvent_upper_core parameters hL m hcap₁ hcap₂ atom 1).1.trans hi.symm)
  apply incidence_of_two_actual_ports parameters hL m hcap₁ hcap₂ actualAtom line p q
    (Fin.castAdd 2 atom.castSucc) (Fin.castAdd 2 atom.succ) hp hq
  · exact port_rank_of_target parameters hL m hcap₁ hcap₂ _ _ _
      (candidatePortParticle_upper_core parameters hL m hcap₁ hcap₂ atom 0)
  · exact port_rank_of_target parameters hL m hcap₁ hcap₂ _ _ _
      (candidatePortParticle_upper_core parameters hL m hcap₁ hcap₂ atom 1)
  · intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ] at hval
    omega

private theorem isolated_incidence (atom : ToyPathIsolated.piece.Atom)
    (line : (M).data.incidence.Line) :
    (M).data.incidence.AtomOnLine
      (equation588CandidateRawAtom (sequence := S)
        (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
        (RawIncidence.inrAtom (ToyPathCore.raw m) ToyPathIsolated.piece atom)) line ↔
      rankOf line = Fin.natAdd (2 * m + 2) 0 ∨ rankOf line = Fin.natAdd (2 * m + 2) 1 := by
  let actualAtom := equation588CandidateRawAtom (sequence := S)
    (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
    (RawIncidence.inrAtom (ToyPathCore.raw m) ToyPathIsolated.piece atom)
  let port := fun second => equation588CandidateRawPort (sequence := S)
    (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2)
    (RawIncidence.inrPort (ToyPathCore.raw m) ToyPathIsolated.piece (isolatedPort second))
  have hi := candidateAtomEquivEventIndex_isolated parameters hL m hcap₁ hcap₂ atom
  have hp : ∀ second, (M).data.incidence.portAtom (port second) = actualAtom := fun second =>
    (indexOf).injective ((candidatePortEvent_isolated parameters hL m hcap₁ hcap₂
      (isolatedPort second)).1.trans hi.symm)
  have hrank : ∀ second, rankOf ((M).data.incidence.lineOfEdge
      ((M).data.incidence.portEdge (port second))) =
      Fin.natAdd (2 * m + 2) (if second then 1 else 0) := by
    intro second
    apply port_rank_of_target parameters hL m hcap₁ hcap₂
    have h := candidatePortParticle_isolated parameters hL m hcap₁ hcap₂ (isolatedPort second)
    dsimp only at h
    refine h.trans ?_
    apply congrArg (Fin.natAdd (2 * m + 2))
    apply Fin.ext
    have ho := isolatedPort_owner second
    cases second <;> simp only at ho ⊢ <;> rw [ho] <;> rfl
  apply incidence_of_two_actual_ports parameters hL m hcap₁ hcap₂ actualAtom line
    (port false) (port true) (Fin.natAdd (2 * m + 2) 0) (Fin.natAdd (2 * m + 2) 1)
    (hp false) (hp true) (hrank false) (hrank true)
  intro heq
  have hval := congrArg Fin.val heq
  simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_one] at hval
  omega

/-- Original atom/line incidence is exactly incidence of its actual two
physical event particles under the existing label and atom-index maps. -/
theorem candidate_atomOnLine_iff_event_ranks (atom : (M).data.incidence.Atom)
    (line : (M).data.incidence.Line) :
    (M).data.incidence.AtomOnLine atom line ↔
      match indexOf atom with
      | Sum.inl i => rankOf line = Fin.castAdd 2 (i.1.2).castSucc ∨
          rankOf line = Fin.castAdd 2 (i.1.2).succ
      | Sum.inr _ => rankOf line = Fin.natAdd (2 * m + 2) 0 ∨
          rankOf line = Fin.natAdd (2 * m + 2) 1 := by
  obtain ⟨⟨piece, source⟩, rfl⟩ := (equation588TaggedAtomEquivIdentity S).surjective atom
  have hpiece := Finset.mem_Icc.mp piece.2
  change 1 ≤ piece.1 ∧ piece.1 ≤ 2 at hpiece
  by_cases hone : piece.1 = 1
  · have heq : piece = (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) := Subtype.ext hone
    subst piece
    apply RawIncidence.disjointUnion_atom_cases (ToyPathCore.raw m) ToyPathIsolated.piece
      (fun source => (M).data.incidence.AtomOnLine
        (equation588CandidateRawAtom (sequence := S) (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) source) line ↔ _)
    · intro source
      have hi := candidateAtomEquivEventIndex_lower_core parameters hL m hcap₁ hcap₂ source.val
      exact (lower_incidence parameters hL m hcap₁ hcap₂ source.val line).trans
        (Iff.of_eq (congrArg (fun event :
            {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit =>
          match event with
          | Sum.inl i => rankOf line = Fin.castAdd 2 (i.1.2).castSucc ∨
              rankOf line = Fin.castAdd 2 (i.1.2).succ
          | Sum.inr _ => rankOf line = Fin.natAdd (2 * m + 2) 0 ∨
              rankOf line = Fin.natAdd (2 * m + 2) 1) hi).symm)
    · intro source
      have hi := candidateAtomEquivEventIndex_isolated parameters hL m hcap₁ hcap₂ source
      exact (isolated_incidence parameters hL m hcap₁ hcap₂ source line).trans
        (Iff.of_eq (congrArg (fun event :
            {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit =>
          match event with
          | Sum.inl i => rankOf line = Fin.castAdd 2 (i.1.2).castSucc ∨
              rankOf line = Fin.castAdd 2 (i.1.2).succ
          | Sum.inr _ => rankOf line = Fin.natAdd (2 * m + 2) 0 ∨
              rankOf line = Fin.natAdd (2 * m + 2) 1) hi).symm)
  · have heq : piece = (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) :=
      Subtype.ext (show piece.1 = 2 by omega)
    subst piece
    apply RawIncidence.disjointUnion_atom_cases
      (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
      RawIncidence.emptyLineIncidence
      (fun source => (M).data.incidence.AtomOnLine
        (equation588CandidateRawAtom (sequence := S) (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) source) line ↔ _)
    · intro source
      apply RawIncidence.disjointUnion_atom_cases (ToyPathCore.raw m) RawIncidence.emptyLineIncidence
        (fun source => (M).data.incidence.AtomOnLine
          (equation588CandidateRawAtom (sequence := S) (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2)
            (RawIncidence.inlAtom
              (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
              RawIncidence.emptyLineIncidence source)) line ↔ _)
      · intro source
        have hi := candidateAtomEquivEventIndex_upper_core parameters hL m hcap₁ hcap₂ source.val
        exact (upper_incidence parameters hL m hcap₁ hcap₂ source.val line).trans
          (Iff.of_eq (congrArg (fun event :
              {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit =>
            match event with
            | Sum.inl i => rankOf line = Fin.castAdd 2 (i.1.2).castSucc ∨
                rankOf line = Fin.castAdd 2 (i.1.2).succ
            | Sum.inr _ => rankOf line = Fin.natAdd (2 * m + 2) 0 ∨
                rankOf line = Fin.natAdd (2 * m + 2) 1) hi).symm)
      · intro source
        exact Fin.elim0 source.val
    · intro source
      exact Fin.elim0 source.val

/-- On the actual separated trajectory, an original candidate atom lies on
an original candidate line exactly when that line's original physical
particle participates at the atom's actual native event time. The uniform
perturbation bound precedes every diameter; no incidence certificate is
supplied. -/
theorem candidate_atomOnLine_iff_participates (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (atom : (M).data.incidence.Atom) (line : (M).data.incidence.Line) (time : ℝ≥0),
      (time : ℝ) = (match indexOf atom with
        | Sum.inl i => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
            (toyPolygonPairFirst m i.1.1 i.1.2) (toyPolygonPairSecond m i.1.1 i.1.2)
        | Sum.inr _ => tStar) →
      ((M).data.incidence.AtomOnLine atom line ↔
        ParticleParticipatesInCollisionAt epsilon
          (toySeparatedPolygonTrajectory m tau u epsilon) time (rankOf line)) := by
  obtain ⟨eta, heta, hparticipates⟩ :=
    toySeparatedPolygonTrajectory_participates_iff_event_ranks m hm tau htau
  refine ⟨eta, heta, ?_⟩
  intro u hu epsilon hepsilon atom line time htime
  have hphysical := (hparticipates u hu epsilon hepsilon (indexOf atom)
    time htime (rankOf line)).2
  have hnative := candidate_atomOnLine_iff_event_ranks parameters hL m hcap₁ hcap₂ atom line
  cases hindex : indexOf atom with
  | inl index =>
    simp only [hindex] at hphysical hnative
    exact hnative.trans hphysical.symm
  | inr isolated =>
    simp only [hindex] at hphysical hnative
    exact hnative.trans hphysical.symm

end

end Boltzmann.Molecule.ToyPathSequence
