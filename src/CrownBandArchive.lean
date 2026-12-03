import CrownBand

open MoserWorm WormCoverage
namespace FifthStrict.CrownBand

def insideBand : Box → Bool
  | _ :: _ :: (a,b) :: _ => decide (29*72057594037927936 ≤ 50*a ∧ 25*b ≤ 64*72057594037927936)
  | _ => false

theorem box_lower (b : Box) (ok : insideBand b = true) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (mem : inBox nativeReal (nativeCoord p) 0 b) : (479/2000 : ℝ) ≤ normArea5 p w := by
  cases b with
  | nil => contradiction
  | cons u rest =>
    cases rest with
    | nil => contradiction
    | cons v rest =>
      cases rest with
      | nil => contradiction
      | cons ab rest =>
        obtain ⟨a,b⟩ := ab
        obtain ⟨al,bu⟩ := of_decide_eq_true ok
        have ha : (29*72057594037927936 : ℝ) ≤ 50*(a:ℝ) := by exact_mod_cast al
        have hb : 25*(b:ℝ) ≤ (64*72057594037927936 : ℝ) := by exact_mod_cast bu
        have hm := mem.2.2.2.2
        have a' : (a:ℝ)/72057594037927936 ≤ p.angle 2 := hm.1
        have b' : p.angle 2 ≤ (b:ℝ)/72057594037927936 := hm.2.1
        apply band_lower p w <;> linarith

def fullRoots : List Box := (Partition.partGroups.flatMap fun r => r.cuts.toList).filter insideBand
theorem root_count : fullRoots.length = 128 := by decide +kernel
theorem entire_root (b : Box) (hr : b ∈ fullRoots) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hm : inBox nativeReal (nativeCoord p) 0 b) : U4 < normArea5 p w :=
  lt_of_lt_of_le (by norm_num [U4,U4Q]) (box_lower b (List.mem_filter.mp hr).2 p w hm)
#print axioms root_count
#print axioms entire_root
end FifthStrict.CrownBand

