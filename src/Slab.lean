import WeightedArea
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set Function
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- The abscissa used for an ordered chain, in the original plane. -/
def abscissa (d p : Plane) : ℝ := (projected d p).re

theorem abscissa_eq_cross (d p : Plane) :
    abscissa d p = -cross (Complex.I * d) p := by
  simp only [abscissa, projected_re, cross_apply, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

theorem volume_abscissa_eq (d : Plane) (hd : d ≠ 0) (t : ℝ) :
    volume {p : Plane | abscissa d p = t} = 0 := by
  have h : {p : Plane | abscissa d p = t} = {p : Plane | cross (Complex.I * d) p = -t} := by
    ext p
    simp only [mem_ofPred_eq, abscissa_eq_cross, neg_eq_iff_eq_neg]
  rw [h]
  exact volume_setOf_cross_eq _ (mul_ne_zero Complex.I_ne_zero hd) _

def slab (d : Plane) (a b : ℝ) : Set Plane := {p | a ≤ abscissa d p ∧ abscissa d p ≤ b}

theorem abscissa_combo (d p q : Plane) (s t : ℝ) :
    abscissa d (s • p + t • q) = s * abscissa d p + t * abscissa d q := by
  simp only [abscissa, projected_re, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem convex_slab (d : Plane) (a b : ℝ) : Convex ℝ (slab d a b) := by
  intro x hx y hy s t hs ht hst
  change a ≤ abscissa d x ∧ abscissa d x ≤ b at hx
  change a ≤ abscissa d y ∧ abscissa d y ≤ b at hy
  change a ≤ abscissa d (s • x + t • y) ∧ abscissa d (s • x + t • y) ≤ b
  have ha : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  have hb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
  rw [abscissa_combo]
  exact ⟨ha ▸ add_le_add (mul_le_mul_of_nonneg_left hx.1 hs)
      (mul_le_mul_of_nonneg_left hy.1 ht),
    hb ▸ add_le_add (mul_le_mul_of_nonneg_left hx.2 hs)
      (mul_le_mul_of_nonneg_left hy.2 ht)⟩

theorem slab_aedisjoint (d : Plane) (hd : d ≠ 0) {a b c e : ℝ} (h : b ≤ c) :
    AEDisjoint (volume : Measure Plane) (slab d a b) (slab d c e) := by
  change volume (slab d a b ∩ slab d c e) = 0
  refine measure_mono_null ?_ (volume_abscissa_eq d hd b)
  intro p hp
  change (a ≤ abscissa d p ∧ abscissa d p ≤ b) ∧
    (c ≤ abscissa d p ∧ abscissa d p ≤ e) at hp
  exact le_antisymm hp.1.2 (h.trans hp.2.1)

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.slab_aedisjoint


