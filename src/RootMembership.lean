import ActualDomain
import RootPi
import Coverage.Real
open MoserWorm Complex Set WormCoverage
namespace FifthStrict

noncomputable def nativeCoord (p : Placement) : Nat → ℝ
  | 0 => p.angle 0 | 1 => p.angle 1 | 2 => p.angle 2
  | 3 => (p.translation 0).re | 4 => (p.translation 0).im
  | 5 => (p.translation 1).re | 6 => (p.translation 1).im
  | 7 => (p.translation 2).re | 8 => (p.translation 2).im
  | _ => 0

def nativeRootBox : Box := [(0,75458536021636699),(0,452751216129820178),(0,226375608064910089),
  (-43515148693940453,43515148693940453),(-34443529950129554,34443529950129554),
  (-43515148693940453,43515148693940453),(-34443529950129554,34443529950129554),
  (-43515148693940453,43515148693940453),(-34443529950129554,34443529950129554)]

theorem small_in_archived_root (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (ang : AnglesNormalized p) (budget : normArea5 p w ≤ U4) :
    inBox nativeReal (nativeCoord p) 0 nativeRootBox := by
  obtain ⟨t,u,c⟩ := ang
  obtain ⟨tx,ty⟩ := normalized_small_in_root p w budget 0
  obtain ⟨ux,uy⟩ := normalized_small_in_root p w budget 1
  obtain ⟨cx,cy⟩ := normalized_small_in_root p w budget 2
  simp only [abs_lt] at tx ty ux uy cx cy
  have pi := Root.pi_le_native
  simp only [Set.mem_Icc] at t u c
  norm_num [inBox,nativeRootBox,nativeCoord,nativeReal,nativeScale] <;> (repeat' constructor) <;> linarith
#print axioms small_in_archived_root
end FifthStrict

