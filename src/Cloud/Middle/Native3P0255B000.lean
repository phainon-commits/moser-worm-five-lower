import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0255B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def boxR00L : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR00LL : Box := [(0,18864634005409174),(0,28296951008113761),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR00LLL : Box := [(0,18864634005409174),(0,28296951008113761),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

theorem exactR00LLL : native3View.lookup (255,3,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,3,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,18864634005409174),(0,28296951008113761),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 7, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 7, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (255,3,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,34443529950129554),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR01L : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR01LL : Box := [(0,18864634005409174),(0,28296951008113761),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 7, 8]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 7]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (255,3,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,34443529950129554),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR02L : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR02LL : Box := [(0,18864634005409174),(0,28296951008113761),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR02LLL : Box := [(0,18864634005409174),(0,28296951008113761),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

theorem exactR02LLL : native3View.lookup (255,3,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,3,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,18864634005409174),(0,28296951008113761),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 7, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,18864634005409174),(28296951008113761,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 7]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,18864634005409174),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(17221764975064777,34443529950129554),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (255,3,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(56593902016227522,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR03LL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR03LLL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

theorem exactR03LLL : native3View.lookup (255,365,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

theorem exactR03LLR : native3View.lookup (255,365,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR03RL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR03RLL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

theorem exactR03RLL : native3View.lookup (255,365,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

theorem exactR03RLR : native3View.lookup (255,365,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (255,365,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(56593902016227522,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR04LL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR04LLL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 7]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR04LLR : native3View.lookup (255,365,4,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,4,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR04LRL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 7]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR04LRR : native3View.lookup (255,365,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,5,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR04RL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR04RLL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 4]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR04RLR : native3View.lookup (255,365,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (255,365,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(56593902016227522,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR05L : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 7, 10]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 6, 10, 11]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (255,365,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(56593902016227522,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR06L : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR06LL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 7]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 6, 7, 4]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR06RL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR06RLL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR06RLL : native3View.lookup (255,365,7,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,7,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR06RLR : native3View.lookup (255,365,8,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,365,8,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 6, 7, 4]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (255,365,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def boxR07L : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def boxR07LL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(12916323731298582,17221764975064777)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨63399235096304128,[0, 12, 1, 10, 11]⟩,.terminal⟩,⟨⟨8658358941623808,[0, 12, 9, 10, 11]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(12916323731298582,17221764975064777)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 10, 11]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 6, 10]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (255,367,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def boxR08L : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def boxR08LL : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(12916323731298582,17221764975064777)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨63399235096304128,[0, 12, 1, 10, 11]⟩,.terminal⟩,⟨⟨8658358941623808,[0, 12, 9, 10, 11]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(12916323731298582,17221764975064777)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 10, 11]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 6, 10]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (255,367,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def boxR09L : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 10, 11]⟩,(.cut 0 2 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,18864634005409174),(84890853024341283,113187804032455044),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(12916323731298582,17221764975064777)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 6, 10]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (255,367,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR10L : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 9, 4, 10]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 3, 9, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (255,524,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(222838489188895868,226375608064910089),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(222838489188895868,226375608064910089),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(222838489188895868,226375608064910089),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (255,562,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(222838489188895868,226375608064910089),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(222838489188895868,226375608064910089),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(0,4305441243766194),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(222838489188895868,226375608064910089),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 4, 7, 10]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (255,565,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,34443529950129554),(0,21757574346970226),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def boxR13LL : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR13LLL : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

theorem exactR13LLL : native3View.lookup (255,735,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,735,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

theorem exactR13LLR : native3View.lookup (255,735,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,735,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def boxR13LRL : Box := [(66026219018932111,75458536021636699),(0,28296951008113761),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(66026219018932111,75458536021636699),(28296951008113761,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

theorem exactR13LRR : native3View.lookup (255,735,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(255,735,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(17221764975064777,34443529950129554),(0,21757574346970226),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (255,735,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,34443529950129554),(0,21757574346970226),(0,34443529950129554),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,34443529950129554),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR14LL : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 3]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(17221764975064777,34443529950129554),(0,21757574346970226),(0,34443529950129554),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (255,735,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,34443529950129554),(21757574346970226,43515148693940453),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def boxR15L : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 7, 10]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,75458536021636699),(0,56593902016227522),(191004419304767886,198078657056796327),(0,21757574346970226),(17221764975064777,34443529950129554),(21757574346970226,43515148693940453),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (255,735,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0255B000
