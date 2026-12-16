module

public import Boltzmann.Estimates.Proposition72RealTruncationFiniteLayers
public import Boltzmann.HardSphere.Proposition72NumericalProfiles

/-!
# Zero rho in the original truncation family

Unlike regular F, an exceptional top with zero rho need not have zero
atoms. The original lower clause B forces all strictly lower layers empty;
all atoms are therefore at the exceptional top. The crossing, rank and
initial-support coordinates vanish, and the existing full fixed-profile
carrier has the required universal exponential bound even in this case.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section
namespace RealScaleTruncationFClauses

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
variable (zero : M.definition71Rho = 0)

private def zeroProfile : Proposition72NumericalProfile (PositiveCumulantLayerIndex ell.1)
    M.data.incidence.atomCount 0 :=
  ⟨⟨source.atomProfile, source.extraProfile, source.rootProfile, M.initialLinkParticleNumber⟩,
    source.atomProfile_sum, source.profile_rho.trans zero⟩

include source zero

/-- Zero original rho forces zero original initial-link support. -/
theorem initialSupport_eq_zero_of_rho_zero : M.initialLinkParticleNumber = 0 :=
  Nat.eq_zero_of_le_zero (source.zeroProfile zero).initial_le

/-- Every crossing coordinate vanishes, including at the exceptional top. -/
theorem rootProfile_eq_zero_of_rho_zero (k : PositiveCumulantLayerIndex ell.1) :
    source.rootProfile k = 0 := Nat.eq_zero_of_le_zero ((source.zeroProfile zero).roots_le k)

/-- Every original nonnegative rank coordinate vanishes. -/
theorem extraProfile_eq_zero_of_rho_zero (k : PositiveCumulantLayerIndex ell.1) :
    source.extraProfile k = 0 := Nat.eq_zero_of_le_zero ((source.zeroProfile zero).extras_le k)

/-- All strictly lower atom carriers vanish by THEIR original clause B;
no omitted exceptional-top clause is inserted. -/
theorem atomProfile_lower_eq_zero_of_rho_zero
    (k : PositiveCumulantLayerIndex ell.1) (before : k.1 < ell.1) : source.atomProfile k = 0 := by
  have noRoots : M.data.layers.linesCrossingAt (source.physicalLayer k) = ∅ :=
    Finset.card_eq_zero.mp (source.rootProfile_eq_zero_of_rho_zero zero k)
  have noLines : M.data.layers.linesOccurringAt (source.physicalLayer k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro line member
    rcases (source.roots (source.physicalLayer k) before).1 line member with
      ⟨root, rootMember, _⟩ | rootMember
    · simp only [noRoots, Finset.notMem_empty] at rootMember
    · simp only [noRoots, Finset.notMem_empty] at rootMember
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro atom member
  let pair := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom
  let line := M.data.exactLayerLineOfAtomOnLine M.wellFormed (source.physicalLayer k) atom
    ((M.data.layers.mem_atomsAt _ _).mp member)
    (M.data.incidence.lineOfEdge (M.data.incidence.portEdge pair.first))
    (M.data.atomOnLine_lineOfEdge_portEdge pair.first_mem)
  exact (Finset.eq_empty_iff_forall_notMem.mp noLines) line.1 line.2

/-- All original atoms lie at the exceptional top in the zero-rho case. -/
theorem atomProfile_terminal_eq_total_of_rho_zero :
    source.atomProfile (proposition72LastLayer ell) = M.data.incidence.atomCount := by
  have sum : (∑ k, source.atomProfile k) = source.atomProfile (proposition72LastLayer ell) := by
    apply Finset.sum_eq_single
    · intro k _ different
      apply source.atomProfile_lower_eq_zero_of_rho_zero zero k
      have bound := (Finset.mem_Icc.mp k.2).2
      have unequal : k.1 ≠ ell.1 := fun same => different (Subtype.ext same)
      omega
    · intro absent
      exact False.elim (absent (Finset.mem_univ _))
  exact sum.symm.trans source.atomProfile_sum

/-- The zero-rho atom profile is fixed by the original total count and
terminal index, not an extra arbitrary layer-distribution choice. -/
theorem atomProfile_eq_terminal_of_rho_zero :
    source.atomProfile = fun k => if k = proposition72LastLayer ell then M.data.incidence.atomCount else 0 := by
  funext k
  by_cases last : k = proposition72LastLayer ell
  · rw [ite_eq_left last, last]
    exact source.atomProfile_terminal_eq_total_of_rho_zero zero
  · rw [ite_eq_right last]
    apply source.atomProfile_lower_eq_zero_of_rho_zero zero k
    have bound := (Finset.mem_Icc.mp k.2).2
    have unequal : k.1 ≠ ell.1 := fun same => last (Subtype.ext same)
    omega

/-- The WHOLE existing carrier at the actual zero-rho profile has the
universal exponential atom bound, with no false zero-atom premise. -/
theorem zero_fullCodeChoices_card_le (P : ℕ) (H : Finset ℕ) :
    Nat.card (Proposition72FullCodeChoices
      (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      source.atomProfile source.extraProfile source.rootProfile P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell)
      M.initialLinkParticleNumber H) ≤ (3125 * 2 ^ 33) ^ M.data.incidence.atomCount := by
  have bound := proposition72FullCodeChoices_card_le
    (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    source.atomProfile source.extraProfile source.rootProfile P
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell) M.initialLinkParticleNumber H
  have extras : source.extraProfile = fun _ => 0 := funext (source.extraProfile_eq_zero_of_rho_zero zero)
  have roots : source.rootProfile = fun _ => 0 := funext (source.rootProfile_eq_zero_of_rho_zero zero)
  simp only [extras, roots, source.initialSupport_eq_zero_of_rho_zero zero,
    Nat.mul_zero, pow_zero, Nat.zero_add, mul_one, Finset.prod_const_one] at bound ⊢
  simpa only [Finset.prod_pow_eq_pow_sum, source.atomProfile_sum] using bound

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
