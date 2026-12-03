import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0767B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR00L : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR00LL : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR00LLL : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5, 4, 10, 11]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]

theorem exactR00LLR : native3View.lookup (767,3,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 10]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (767,3,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR01L : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR01LL : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR01LLL : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5, 4, 10, 11]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 5]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 10]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (767,3,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR02L : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR02LL : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR02LLL : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR02LLL : native3View.lookup (767,3,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR02LLR : native3View.lookup (767,3,2,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,2,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR02LRL : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR02LRL : native3View.lookup (767,3,3,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,3,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR02LRR : native3View.lookup (767,3,4,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,4,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR02RL : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR02RLL : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR02RLL : native3View.lookup (767,3,5,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,5,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR02RRL : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR02RRL : native3View.lookup (767,3,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,9432317002704587),(226375608064910089,254672559073023850),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR02RRR : native3View.lookup (767,3,7,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,7,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (767,3,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR03L : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR03LL : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR03LLL : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) (.branch (2,1) .done .done) .done) .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR03LLR : native3View.lookup (767,3,8,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,3,8,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(254672559073023850,282969510081137611),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (767,3,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR04L : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR04LL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR04LLL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]

theorem exactR04LLR : native3View.lookup (767,260,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR04LRL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5, 4, 10, 11]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]

theorem exactR04LRR : native3View.lookup (767,260,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (767,260,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR05LL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR05LLL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]

theorem exactR05LLR : native3View.lookup (767,260,2,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,2,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR05LRL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,8610882487532388)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,8610882487532388)]

theorem exactR05LRR : native3View.lookup (767,260,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 10]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (767,260,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR06L : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR06LL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 5]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR06RL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 5]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 5]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (767,260,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR07L : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR07LL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR07LLL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR07LLL : native3View.lookup (767,260,4,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,4,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR07LLR : native3View.lookup (767,260,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR07LRL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR07LRL : native3View.lookup (767,260,6,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,6,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR07LRR : native3View.lookup (767,260,7,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,7,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR07RL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR07RLL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 10, 4]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR07RLR : native3View.lookup (767,260,8,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,8,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR07RRL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 4, 5]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) (.branch (2,1) .done .done) .done) .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR07RRR : native3View.lookup (767,260,9,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,9,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (767,260,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR08L : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR08LL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR08LLL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR08LLL : native3View.lookup (767,260,10,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,10,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR08LLR : native3View.lookup (767,260,11,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,11,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR08LRL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR08LRR : native3View.lookup (767,260,12,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,12,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 8, 5, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (767,260,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR09L : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def boxR09LL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

def boxR09LLL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR09LLL : native3View.lookup (767,260,13,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,13,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(21757574346970226,32636361520455339),(0,8610882487532388)]

theorem exactR09LLR : native3View.lookup (767,260,14,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,14,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

def boxR09LRL : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR09LRL : native3View.lookup (767,260,15,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,15,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(21757574346970226,32636361520455339),(0,17221764975064777),(32636361520455339,43515148693940453),(0,8610882487532388)]

theorem exactR09LRR : native3View.lookup (767,260,16,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,260,16,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(32636361520455339,43515148693940453),(0,17221764975064777),(21757574346970226,43515148693940453),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 8, 5, 4]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (767,260,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR10LLL : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 10]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR10LRL : Box := [(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,10878787173485113),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

theorem exactR10LRL : native3View.lookup (767,372,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(767,372,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 10]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(0,21757574346970226),(17221764975064777,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done) .done)) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (767,372,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 5, 10]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(0,17221764975064777),(0,21757574346970226),(0,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 8, 10]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(282969510081137611,339563412097365133),(191004419304767886,198078657056796327),(0,21757574346970226),(0,17221764975064777),(21757574346970226,43515148693940453),(17221764975064777,34443529950129554),(0,21757574346970226),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (767,372,1,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.Native3P0767B000
