module

public import Boltzmann.Molecule.Cutting.Section15TransSigmaState
public import Boltzmann.Molecule.Cutting.Section15TransInvariantCharge

/-!
# Proposition 15.6: restricted sigma conservation on the actual prefix

Locked source: arXiv:2408.07818v3, printed page 182. A central `{33A}`
pair has exactly one atom in the original transversal set `A`; its other
atom is in the original exterior set `X_0^+(A)`. Consequently its increment
in the sigma potential restricted to `A` is zero, not the full ambient
increment one. The identity below keeps that distinction explicit and
counts the source's actual recorded pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem singleton_sigma_indicator {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor : Finset M.Atom}
    (inv : Section15TransFixedInvariant w st anchor) {atom : M.Atom}
    (member : atom ∈ A ∩ st.remaining) :
    (3 : ℤ) - M.degreeIn st.remaining atom =
      (if M.PieceIsTwo st.remaining {atom} then 1 else 0 : ℤ) -
      (if M.PieceIsFour st.remaining {atom} then 1 else 0 : ℤ) := by
  have two_imp : M.PieceIsTwo st.remaining {atom} → M.degreeIn st.remaining atom = 2 := by
    rintro ⟨other, equal, degree, _⟩
    have eq := Finset.singleton_injective equal
    subst other
    simpa only [M.pieceDegree_singleton path (M.isRegular_of_isCMolecule hC)] using degree
  have four_iff : M.PieceIsFour st.remaining {atom} ↔ M.degreeIn st.remaining atom = 4 := by
    constructor
    · rintro ⟨other, equal, degree⟩
      have eq := Finset.singleton_injective equal
      subst other
      simpa only [M.pieceDegree_singleton path (M.isRegular_of_isCMolecule hC)] using degree
    · exact M.pieceIsFour_of_degreeIn_eq_four path (M.isRegular_of_isCMolecule hC)
  have two_iff : M.PieceIsTwo st.remaining {atom} ↔ M.degreeIn st.remaining atom = 2 := by
    refine ⟨two_imp, ?_⟩
    intro degree
    rcases inv.singleton_shape path acyclic hC htop hbottom member with shape | shape | shape
    · exact shape
    · obtain ⟨other, equal, three⟩ := shape
      have eq := Finset.singleton_injective equal
      subst other
      rw [M.pieceDegree_singleton path (M.isRegular_of_isCMolecule hC), degree] at three
      omega
    · have four := four_iff.mp shape
      omega
  have range := inv.degrees hC htop hbottom atom member
  rw [two_iff, four_iff]
  split_ifs <;> omega

private theorem empty_not_two_or_four (M : RawIncidence) (S : Finset M.Atom) :
    ¬ M.PieceIsTwo S ∅ ∧ ¬ M.PieceIsFour S ∅ := by
  constructor
  · intro shape
    have := M.card_eq_one_of_pieceIsTwo shape
    simp at this
  · intro shape
    have := M.card_eq_one_of_pieceIsFour shape
    simp at this

/-- Each central pair changes the restricted potential by zero because
only its degree-three base atom is removed from the measurement carrier. -/
theorem section15BaseSigma_pair (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {A S : Finset M.Atom} (noExterior : M.Section15NoExteriorCutNeighbor A S)
    {base exterior : M.Atom} (member : base ∈ A ∩ S) (outside : exterior ∉ A)
    (three : M.degreeIn S base = 3) :
    M.section15BaseSigma A (S \ {base, exterior}) = M.section15BaseSigma A S := by
  have carrier : M.section15RestoredBaseState A (S \ {base, exterior}) =
      M.section15RestoredBaseState A (S.erase base) := by
    ext atom
    simp only [mem_section15RestoredBaseState, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    by_cases equal : atom = exterior
    · subst atom; simp [outside]
    · tauto
  have sigma := M.section15BaseSigma_erase path acyclic hC noExterior member
  have equal : M.section15BaseSigma A (S \ {base, exterior}) =
      M.section15BaseSigma A (S.erase base) := by
    simp only [section15BaseSigma, carrier]
  rw [equal, sigma, three]
  omega

/-- Exact restricted sigma increment for every actual source transition.
External `{33A}` partners do not produce a spurious restricted pair term. -/
theorem Section15TransDnStep.baseSigma {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st st' : M.Section15TransState} {anchor C : Finset M.Atom}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    (inv : Section15TransFixedInvariant w st anchor)
    (noExterior : M.Section15NoExteriorCutNeighbor A st.remaining) :
    M.section15BaseSigma A st'.remaining - M.section15BaseSigma A st.remaining =
      (if M.PieceIsTwo st.remaining C then 1 else 0 : ℤ) -
      (if M.PieceIsFour st.remaining C then 1 else 0 : ℤ) := by
  cases step with
  | degTwo _ member _ =>
    have sigma := M.section15BaseSigma_erase path acyclic hC noExterior member
    have indicator := singleton_sigma_indicator path acyclic hC htop hbottom inv member
    dsimp only at ⊢
    omega
  | chooseThree =>
    have shapes := empty_not_two_or_four M st.remaining
    simp only [ite_eq_right shapes.1, ite_eq_right shapes.2, sub_self]
  | chooseFour =>
    have shapes := empty_not_two_or_four M st.remaining
    simp only [ite_eq_right shapes.1, ite_eq_right shapes.2, sub_self]
  | cutSingle lowest _ =>
    have member := inv.carrier lowest.1
    have sigma := M.section15BaseSigma_erase path acyclic hC noExterior member
    have indicator := singleton_sigma_indicator path acyclic hC htop hbottom inv member
    dsimp only at ⊢
    omega
  | @cutPair base exterior lowest three partner =>
    have outside : exterior ∉ A :=
      (Finset.mem_filter.mp partner.1).2.1
    have sigma := M.section15BaseSigma_pair path acyclic hC noExterior
      (inv.carrier lowest.1) outside three
    have card : ({base, exterior} : Finset M.Atom).card = 2 :=
      Finset.card_pair partner.2.2.1.symm
    have notTwo : ¬ M.PieceIsTwo st.remaining {base, exterior} := by
      intro shape
      have := M.card_eq_one_of_pieceIsTwo shape
      omega
    have notFour : ¬ M.PieceIsFour st.remaining {base, exterior} := by
      intro shape
      have := M.card_eq_one_of_pieceIsFour shape
      omega
    simp only [ite_eq_right notTwo, ite_eq_right notFour, sub_self]
    exact sub_eq_zero.mpr sigma

/-- The restricted conservation law telescopes along the original recorded
run while both required structural invariants are proved step by step. -/
theorem Section15TransDnRun.baseSigma_conservation {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st fin : M.Section15TransState} {anchor : Finset M.Atom}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin)
    (inv : Section15TransFixedInvariant w st anchor)
    (noExterior : M.Section15NoExteriorCutNeighbor A st.remaining) :
    M.section15BaseSigma A fin.remaining - M.section15BaseSigma A st.remaining =
      (M.section15TransCount M.PieceIsTwo steps : ℤ) - M.section15TransCount M.PieceIsFour steps := by
  induction run generalizing anchor with
  | nil => simp
  | cons step _ ih =>
    have sigma := step.baseSigma path acyclic hC htop hbottom orientation inv noExterior
    obtain ⟨anchor', next⟩ := step.fixedInvariant path acyclic hC htop hbottom orientation inv
    have outside := step.noExteriorCutNeighbor path acyclic hC htop orientation inv noExterior
    have rest := ih next outside
    simp only [section15TransCount_cons, Nat.cast_add] at ⊢
    push_cast
    split_ifs at * <;> simp_all <;> omega

/-- The exact restricted source identity for a complete central prefix.
The pair count inside `A` is zero here: every genuine pair partner belongs
to `X_0^+(A)`, which is disjoint from `A`. -/
theorem Section15TransDnRun.two_sub_four_eq_recollision_sub_one {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    (full : M.IsFull) {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (M.bondSimpleGraph A).Preconnected)
    {fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A M.section15InitialTransState steps fin)
    (finished : A ∩ fin.remaining = ∅) :
    (M.section15TransCount M.PieceIsTwo steps : ℤ) - M.section15TransCount M.PieceIsFour steps =
      M.recollisionNumber orientation A - 1 := by
  have sigma := run.baseSigma_conservation path acyclic hC htop hbottom orientation
    (M.section15Trans_initial_fixedInvariant w full) (M.section15NoExteriorCutNeighbor_initial A)
  rw [M.section15BaseSigma_terminal A fin.remaining finished] at sigma
  change 0 - M.section15BaseSigma A Finset.univ = _ at sigma
  rw [M.section15BaseSigma_initial path acyclic hC htop hbottom full A] at sigma
  have comp := M.toy_bondComponentNumber_eq_one nonempty connected
  unfold recollisionNumber
  rw [comp]
  omega

/-- No central pair is wholly internal to the base: its second atom is an
original exterior partner. Singleton and empty steps cannot be pairs. -/
theorem Section15TransDnStep.no_internal_base_pair {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {A C : Finset M.Atom}
    {st st' : M.Section15TransState}
    (step : M.Section15TransDnPrefixStep orientation A st C st') :
    ¬ (M.PieceIsThirtyThree st.remaining C ∧ C ⊆ A) := by
  rintro ⟨pair, inside⟩
  have card := M.card_eq_two_of_pieceIsThirtyThree pair
  cases step with
  | degTwo => simp at card
  | chooseThree => simp at card
  | chooseFour => simp at card
  | cutSingle => simp at card
  | cutPair _ _ partner =>
    exact (Finset.mem_filter.mp partner.1).2.1 (inside (by simp))

/-- The source's internal-base pair term is identically zero along this
actual implementation, even though its genuine ambient `{33A}` count may
be large. These two counts must not be conflated in restricted sigma. -/
theorem Section15TransDnRun.internal_base_pair_count_eq_zero {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {A : Finset M.Atom}
    {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A st steps fin) :
    M.section15TransCount (fun S C => M.PieceIsThirtyThree S C ∧ C ⊆ A) steps = 0 := by
  induction run with
  | nil => simp
  | cons step _ ih =>
    simp only [section15TransCount_cons, ite_eq_right step.no_internal_base_pair, zero_add, ih]

/-- The printed restricted conservation formula, with its internal-base
pair term made explicit and distinguished from the ambient pair outputs. -/
theorem Section15TransDnRun.restricted_source_sigma_identity {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    (full : M.IsFull) {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (M.bondSimpleGraph A).Preconnected)
    {fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnPrefixRun orientation A M.section15InitialTransState steps fin)
    (finished : A ∩ fin.remaining = ∅) :
    (M.section15TransCount M.PieceIsTwo steps : ℤ) +
        M.section15TransCount (fun S C => M.PieceIsThirtyThree S C ∧ C ⊆ A) steps -
        M.section15TransCount M.PieceIsFour steps = M.recollisionNumber orientation A - 1 := by
  rw [run.internal_base_pair_count_eq_zero, Nat.cast_zero, add_zero]
  exact run.two_sub_four_eq_recollision_sub_one path acyclic hC htop hbottom
    orientation full w nonempty connected finished

end
end Boltzmann.Molecule.RawIncidence
