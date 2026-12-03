import CrownBandArchive
import TriangleBand
import Separation

open MoserWorm WormCoverage
namespace FifthStrict.ProjectionBands

def triangle : Box → Bool
  | (a,b) :: _ => decide (234*72057594037927936 ≤ 1000*a ∧ 1000*b ≤ 813*72057594037927936)
  | [] => false

def accepted (b : Box) := triangle b || CrownBand.insideBand b

theorem triangle_lower (b : Box) (ok : triangle b = true) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (mem : inBox nativeReal (nativeCoord p) 0 b) : (479/2000 : ℝ) ≤ normArea5 p w := by
  cases b with
  | nil => contradiction
  | cons ab rest =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨al,bu⟩ := of_decide_eq_true ok
    have ha : (234*72057594037927936 : ℝ) ≤ 1000*(a:ℝ) := by exact_mod_cast al
    have hb : 1000*(b:ℝ) ≤ (813*72057594037927936 : ℝ) := by exact_mod_cast bu
    have a' : (a:ℝ)/72057594037927936 ≤ p.angle 0 := mem.1
    have b' : p.angle 0 ≤ (b:ℝ)/72057594037927936 := mem.2.1
    apply TriangleBand.band_lower p w <;> linarith

theorem lower (b : Box) (ok : accepted b = true) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (mem : inBox nativeReal (nativeCoord p) 0 b) : (479/2000 : ℝ) ≤ normArea5 p w := by
  simp only [accepted,Bool.or_eq_true] at ok
  rcases ok with h | h
  · exact triangle_lower b h p w mem
  · exact CrownBand.box_lower b h p w mem

def RemainingHigh : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ) part i b,
    Historical.OnArchive part → part.at i b .highCut →
    accepted b = false → inBox nativeReal (nativeCoord p) 0 b →
    ∃ m : Int, Historical.screenCutoff ≤ m ∧ nativeReal m ≤ normArea5 p w

theorem recover_high (h : RemainingHigh) (p : Placement) (w : ℂ ≃ᵢ ℂ) part i b
    (hpart : Historical.OnArchive part) (found : part.at i b .highCut)
    (hm : inBox nativeReal (nativeCoord p) 0 b) :
    ∃ m : Int, Historical.screenCutoff ≤ m ∧ nativeReal m ≤ normArea5 p w := by
  cases ok : accepted b with
  | false => exact h p w part i b hpart found ok hm
  | true =>
    refine ⟨Historical.screenCutoff,le_rfl,le_trans ?_ (lower b ok p w hm)⟩
    norm_num [Historical.screenCutoff,nativeReal,nativeScale]
#print axioms lower
#print axioms recover_high
end FifthStrict.ProjectionBands

