import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B080
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (113,1889,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1889,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 1, 7, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 0 4 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,1889,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR01LLL : native3View.lookup (113,1889,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1889,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR01LRL : native3View.lookup (113,1889,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1889,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (113,1889,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1889,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (113,1889,4,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1889,4,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR01RRL : native3View.lookup (113,1889,5,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1889,5,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,67205258644270184),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (113,1889,6,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1889,6,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,1889,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 3, 1, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (0,0) (.branch (2,0) .done (.branch (0,1) .done .done)) .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 3, 1, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR02RRL : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (113,1890,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1890,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,1890,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 3, 1, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (113,1891,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1891,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR03RRL : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(67205258644270184,68384298269608258),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-11301783264886261),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (113,1891,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1891,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,1891,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 1, 7, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 0 4 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,1893,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR05LLL : native3View.lookup (113,1893,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1893,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR05LRL : native3View.lookup (113,1893,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1893,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (113,1893,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1893,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (113,1893,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1893,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR05RRL : native3View.lookup (113,1893,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1893,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (113,1893,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1893,5,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,1893,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR06LRL : native3View.lookup (113,1895,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1895,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,1895,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 3, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 3, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR07LRL : native3View.lookup (113,1895,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1895,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (113,1895,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1895,2,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 11, 3, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (113,1895,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1895,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR07RRL : native3View.lookup (113,1895,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1895,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(68384298269608258,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (113,1895,5,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1895,5,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,1895,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨27322626473667584,[7, 0, 9, 8, 2, 5, 10, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨25166854221512192,[1, 11, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10613163286430720,[0, 8, 5, 3, 7]⟩,.terminal⟩,⟨⟨7433215974531072,[10, 11, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1521734081786368,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,1910,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (113,1911,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1911,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (113,1911,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1911,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨22768745798784512,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3931356205341440,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10878454032029952,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11618618958221824,[7, 0, 9, 2, 5, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16957140635296000,[0, 8, 5, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5903278408254208,[8, 5, 1, 11, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,3) .done .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (113,1911,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1911,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨22768745798784512,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3931356205341440,[5, 1, 11, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10878454032029952,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11618618958221824,[7, 0, 9, 2, 5, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16957140635296000,[0, 8, 5, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5903278408254208,[8, 5, 1, 11, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done .done) .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,1911,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨41213667340293120,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27458454218716416,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨3385472478918400,[1, 11, 7, 0, 9, 8, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨41213667340293120,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27458454218716416,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨3385472478918400,[1, 11, 7, 0, 9, 8, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,1912,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨41213667340293120,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27458454218716416,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨3385472478918400,[1, 11, 7, 0, 9, 8, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨41213667340293120,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27458454218716416,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨3385472478918400,[1, 11, 7, 0, 9, 8, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (113,1912,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1912,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨41213667340293120,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27458454218716416,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨3385472478918400,[1, 11, 7, 0, 9, 8, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,1912,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (113,1973,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1973,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done .done)))) .done) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,1973,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 12]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,1973,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (113,1973,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1973,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (113,1973,2,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1973,2,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (113,1973,3,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1973,3,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (113,1973,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1973,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,1973,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 12]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 12]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (113,1973,5,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1973,5,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,1973,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B080
