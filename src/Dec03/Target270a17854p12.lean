import Dec03.CornerGeometric
import Coverage.GlobalData.Equality_0040
import Coverage.GlobalData.FiveArea_0042

open MoserWorm MoserWorm.LowerBound.Certificate.Chord WormCoverage WormCoverage.GlobalData FifthStrict
open FifthStrict.CornerProof

namespace FifthStrict.Target270a17854p12
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1251319752145339,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def fans : AnnotatedLeaf := [⟨⟨61516706972510442,[9, 2, 8, 10, 1, 6, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10540887065417493,[9, 2, 8, 10, 1, 4, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩]
def corners : Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done))
theorem check : CornerGeometric.rawCheck fans corners box = true := by decide +kernel
theorem negativeCheck : CornerGeometric.rawCheck fans .done box = false := by decide +kernel

theorem above (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (inside : inBox nativeReal (nativeCoord p) 0 box) : U4 < normArea5 p w :=
  (Historical.screen_above_exact _ le_rfl).trans_le (CornerGeometric.raw_lower _ _ _ _ _ check inside)

def equalityRow : Row := (Equality_0040[17]?).getD ⟨[],#[],.retained 0⟩
def fiveAreaRow : Row := (FiveArea_0042[17]?).getD ⟨[],#[],.retained 0⟩
theorem equalityCuts : equalityRow.cuts = #[box] := by decide +kernel
theorem fiveAreaCuts : fiveAreaRow.cuts = #[box] := by decide +kernel

theorem excluded {row : Row} (equation : row.cuts = #[box])
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : holdsSome nativeReal (nativeCoord p) row.cuts) :
    U4 < normArea5 p w := by
  rw [equation] at hit
  obtain ⟨i,b,lookup,inside⟩ := hit
  have same : b = box := by
    cases i with
    | zero => simpa using lookup.symm
    | succ i => simp at lookup
  exact above p w (same ▸ inside)

theorem equalityExcluded (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : holdsSome nativeReal (nativeCoord p) equalityRow.cuts) : U4 < normArea5 p w :=
  excluded equalityCuts p w hit
theorem fiveAreaExcluded (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : holdsSome nativeReal (nativeCoord p) fiveAreaRow.cuts) : U4 < normArea5 p w :=
  excluded fiveAreaCuts p w hit
#print axioms equalityExcluded
#print axioms fiveAreaExcluded
end FifthStrict.Target270a17854p12
