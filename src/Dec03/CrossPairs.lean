import Dec03.VerticalPairs
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate WormCoverage MeasureTheory
namespace FifthStrict.CrossPairs
abbrev Labels := Label × Label × Label × Label
def vertex (b : PlacementBox) (i : Label) :=
  (rotatedVertices b).getD i.val (.fixed (DIval.ofInt 0,DIval.ofInt 0))
def diff (b : PlacementBox) (a d : Label) := directDifference (liftedBox b) (vertex b d) (vertex b a)
def boxDet (b : PlacementBox) (k : Labels) : DIval :=
  determinant (diff b k.1 k.2.1) (diff b k.2.2.1 k.2.2.2)
def check (b : PlacementBox) (k : Labels) : Bool :=
  anglesValid b && decide (2*Historical.screenCutoff ≤ (boxDet b k).lo)
theorem bound_at (b : PlacementBox) (k : Labels) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (ok : check b k = true) (mem : b.Mem (placementCoordinates p)) :
    nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  obtain ⟨ang,num⟩ := Bool.and_eq_true_iff.mp ok
  have vars := liftedBox_mem ang mem
  let x := liftedParameters b p
  let v := fun j : Label => (realVertices b).getD j.val (.fixed (0,0))
  have enc (i : Label) : VertexEncloses (v i) (vertex b i) :=
    VertexEncloses.getD (realVertices_encloses ang) i.val
  have det := determinant_mem (directDifference_mem (enc k.2.1) (enc k.1) vars)
    (directDifference_mem (enc k.2.2.2) (enc k.2.2.1) vars)
  let u := VerticalPairs.actual b p
  have det' : cross (u k.2.1-u k.1) (u k.2.2.2-u k.2.2.1) ∈ boxDet b k := det
  have lower := (DIval.mem_iff_val.mp det').1
  have span : 2*Historical.screenCutoff ≤ (boxDet b k).lo := of_decide_eq_true num
  have hr : (2:ℝ)*(Historical.screenCutoff:ℝ) ≤ ((boxDet b k).lo:ℝ) := by exact_mod_cast span
  have h := GlobalStrict.Four.DomainArea.chord_cross_bound (placementHull_convex p)
    (VerticalPairs.actual_mem b p k.1) (VerticalPairs.actual_mem b p k.2.1)
    (VerticalPairs.actual_mem b p k.2.2.2) (VerticalPairs.actual_mem b p k.2.2.1)
  have sub : placementHull p ⊆ normHull5 p w := by rw [← hull_of_labels]; exact native4_subset5 p w
  have f := h.trans (measure_mono sub)
  rw [← normArea_volume] at f
  have absBound : |cross (u k.2.1-u k.1) (u k.2.2.2-u k.2.2.1)|/2 ≤ normArea5 p w :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp f
  have absVal := le_abs_self (cross (u k.2.1-u k.1) (u k.2.2.2-u k.2.2.1))
  have sc (m : Int) : DIval.val m = nativeReal m := by norm_num [nativeReal,nativeScale,DIval.val,dfxS]
  rw [sc] at lower
  unfold nativeReal at lower ⊢
  norm_num only [nativeScale,Nat.cast_ofNat] at lower ⊢
  linarith

def rawCheck (k : Labels) : Box → Bool
  | [a,b,c,d,e,f,g,h,i] => check (VerticalPairs.makeGrid a b c d e f g h i) k
  | _ => false

theorem raw_lower (b : Box) (k : Labels) (p : Placement) (w : ℂ ≃ᵢ ℂ) (ok : rawCheck k b = true)
    (inside : inBox nativeReal (nativeCoord p) 0 b) : nativeReal Historical.screenCutoff ≤ normArea5 p w := by
  unfold rawCheck at ok
  split at ok
  · rename_i a b c d e f g h i
    exact bound_at (VerticalPairs.makeGrid a b c d e f g h i) k p w ok (VerticalPairs.bridge _ p inside)
  · contradiction
#print axioms raw_lower
end FifthStrict.CrossPairs
