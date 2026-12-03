import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0735B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,17221764975064777)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(4305441243766194,6458161865649291),(-5439393586742557,0),(2152720621883097,4305441243766194),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 1, 9, 4, 10, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (735,78,0,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.Native3P0735B000
