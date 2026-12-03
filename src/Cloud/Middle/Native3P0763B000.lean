import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0763B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(-17221764975064777,0),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR00L : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(-17221764975064777,0),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR00LL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(-17221764975064777,0),(21757574346970226,32636361520455339),(0,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(-17221764975064777,0),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR00LRL : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,8610882487532388),(10878787173485113,21757574346970226),(-17221764975064777,0),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR00LRL : native3View.lookup (763,19,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(763,19,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(-17221764975064777,0),(21757574346970226,32636361520455339),(0,8610882487532388)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 4]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,18864634005409174),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(-17221764975064777,0),(21757574346970226,32636361520455339),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (763,19,0,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.Native3P0763B000
