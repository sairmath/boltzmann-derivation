module

public import Boltzmann.Molecule.Cutting.Prop132OriginalGain
public import Boltzmann.Molecule.Cutting.ToyDownTransport

/-!
# General C/O direction reversal for original 2CONNDN

The existing literal side reversal preserves every atom, line and edge
identity. At a broken O serial pair, the canonical fixed/free placement
exchanges sides. A proved port involution exchanges precisely those pairs,
so the actual whole-state degrees are unchanged without an all-C premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Regularity is invariant under literal direction reversal, including
O-atoms and their original simple pairs. -/
theorem p132_reverse_regular (regular : M.IsRegular) : M.toyReverse.IsRegular := by
  intro a kind e fixed
  obtain ⟨f, fixedForm, freeForm, serial⟩ := regular a kind e fixed
  refine ⟨f, fixedForm, freeForm, ?_⟩
  simpa only [SerialPairAt, M.toyReverse_serialAt, or_comm] using serial

/-- Literal reversal preserves cut forms through an atom-preserving
involution that exchanges only broken O serial pairs. -/
theorem p132_reverse_port_form_equiv
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (S : Finset M.Atom) :
    ∃ sigma : M.Port ≃ M.Port,
      (∀ p, sigma (sigma p) = p) ∧
      (∀ p, M.portAtom (sigma p) = M.portAtom p) ∧
      (∀ p, M.toyReverse.portForm S (sigma p) = M.portForm S p) ∧
      (∀ p, M.atomKind (M.portAtom p) = .C → sigma p = p) ∧
      (∀ p, M.SegmentIntact S (M.portEdge p) → sigma p = p) ∧
      (∀ p q, M.SerialPortsAt (sigma p) (sigma q) ↔ M.SerialPortsAt p q) := by
  classical
  let r := M.serialPartner path
  have serial (p : M.Port) : M.SerialPortsAt p (r p) := M.serialPortsAt_serialPartner path p
  have rr (p : M.Port) : r (r p) = p :=
    M.serialPartner_unique path acyclic (serial (r p)) (M.serialPortsAt_symm (serial p))
  have ownerR (p : M.Port) : M.portAtom (r p) = M.portAtom p := (serial p).1.symm
  let flip (p : M.Port) : Prop := M.atomKind (M.portAtom p) = .O ∧ ¬ M.SegmentIntact S (M.portEdge p)
  have flipForward (p : M.Port) (h : flip p) : flip (r p) := by
    have same := M.sameMaximalOvSegment_of_serialPortsAt h.1 (serial p)
    refine ⟨?_, fun intact => h.2 ((M.segmentIntact_congr S same).mpr intact)⟩
    rw [ownerR]
    exact h.1
  have flipPartner (p : M.Port) : flip (r p) ↔ flip p := by
    exact ⟨fun h => rr p ▸ flipForward (r p) h, flipForward p⟩
  let swap (p : M.Port) : M.Port := if flip p then r p else p
  have involutive : Function.Involutive swap := by
    intro p
    by_cases h : flip p
    · simp only [swap, ite_eq_left h, ite_eq_left ((flipPartner p).mpr h), rr p]
    · simp only [swap, ite_eq_right h]
  have owner (p : M.Port) : M.portAtom (swap p) = M.portAtom p := by
    by_cases h : flip p
    · simpa only [swap, ite_eq_left h] using ownerR p
    · simp only [swap, ite_eq_right h]
  have commute (p : M.Port) : swap (r p) = r (swap p) := by
    by_cases h : flip p
    · simp only [swap, ite_eq_left h, ite_eq_left ((flipPartner p).mpr h)]
    · simp only [swap, ite_eq_right h, ite_eq_right (fun hp => h ((flipPartner p).mp hp))]
  have serialPartner (p q : M.Port) : M.SerialPortsAt p q ↔ r p = q :=
    ⟨fun h => M.serialPartner_unique path acyclic (serial p) h,
      fun equal => equal ▸ serial p⟩
  have serialPreserved (p q : M.Port) :
      M.SerialPortsAt (swap p) (swap q) ↔ M.SerialPortsAt p q := by
    rw [serialPartner, serialPartner, ← commute]
    exact involutive.injective.eq_iff
  have matched (p : M.Port) : M.toyReverse.portForm S (swap p) = M.portForm S p := by
    by_cases intact : M.SegmentIntact S (M.portEdge p)
    · have notFlip : ¬ flip p := fun h => h.2 intact
      simp only [swap, ite_eq_right notFlip]
      rw [M.toyReverse.portForm_of_intact ((M.toyReverse_segmentIntact S _).mpr intact),
        M.portForm_of_intact intact]
    · by_cases kind : M.atomKind (M.portAtom p) = .O
      · have h : flip p := ⟨kind, intact⟩
        have brokenR := (flipForward p h).2
        have notC : M.atomKind (M.portAtom p) ≠ .C := by rw [kind]; simp
        have side : (M.portSide (r p)).toyReverse = M.portSide p := by
          have different := (serial p).2.1
          cases hp : M.portSide p <;> cases hq : M.portSide (r p) <;>
            simp_all [Molecule.Side.toyReverse]
        simp only [swap, ite_eq_left h, portForm, M.toyReverse_segmentIntact,
          ite_eq_right brokenR, ite_eq_right intact]
        change (if M.atomKind (M.portAtom (r p)) = .C then _ else
          if (M.portSide (r p)).toyReverse = .bottom then _ else _) = _
        rw [ownerR, ite_eq_right notC, ite_eq_right notC, side]
      · have notFlip : ¬ flip p := fun h => kind h.1
        have isC : M.atomKind (M.portAtom p) = .C := by
          cases h : M.atomKind (M.portAtom p) <;> simp_all
        simp only [swap, ite_eq_right notFlip, portForm, M.toyReverse_segmentIntact,
          ite_eq_right intact]
        change (if M.atomKind (M.portAtom p) = .C then _ else _) = _
        simp only [isC, ite_true]
  let sigma : M.Port ≃ M.Port := ⟨swap, swap, involutive, involutive⟩
  refine ⟨sigma, involutive, owner, matched, ?_, ?_, serialPreserved⟩
  · intro p kind
    have notFlip : ¬ flip p := by
      intro h
      have impossible : AtomKind.C = .O := kind.symm.trans h.1
      cases impossible
    exact ite_eq_right notFlip
  · intro p intact
    exact ite_eq_right (fun h : flip p => h.2 intact)

end Boltzmann.Molecule.RawIncidence
