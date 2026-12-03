import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0784B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-13633965486448638,-12916323731298583),(-2719696793371279,-1306853098718489),(-14409129377767290,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (784,2207,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def boxR01LLLL : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def boxR01LLLLL : Box := [(64847179393594037,65436699206263074),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def ruleR01LLLLL : FullHigh.Rule := .corner [⟨⟨10788186952425728,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨61269407085502208,[2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLLL : EfficientHigh.check ruleR01LLLLL boxR01LLLLL = true := by decide +kernel

theorem areaR01LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLL boxR01LLLLL).symm.trans geometryR01LLLLL) hit

def boxR01LLLLR : Box := [(65436699206263074,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def boxR01LLLLRL : Box := [(65436699206263074,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def boxR01LLLLRLL : Box := [(65436699206263074,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def ruleR01LLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01LLLLRLL : EfficientHigh.check ruleR01LLLLRLL boxR01LLLLRLL = true := by decide +kernel

theorem areaR01LLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLRLL boxR01LLLLRLL).symm.trans geometryR01LLLLRLL) hit

def boxR01LLLLRLR : Box := [(65436699206263074,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def ruleR01LLLLRLR : FullHigh.Rule := .corner [⟨⟨10788186952425728,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨61269407085502208,[2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLLRLR : EfficientHigh.check ruleR01LLLLRLR boxR01LLLLRLR = true := by decide +kernel

theorem areaR01LLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLRLR boxR01LLLLRLR).symm.trans geometryR01LLLLRLR) hit

theorem areaR01LLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLLRL 4 hit with left | right
  · exact areaR01LLLLRLL p w left
  · exact areaR01LLLLRLR p w right

def boxR01LLLLRR : Box := [(65436699206263074,66026219018932111),(339563412097365133,346637649849393573),(7958517471031995,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def ruleR01LLLLRR : FullHigh.Rule := .corner [⟨⟨10788186952425728,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨61269407085502208,[2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLLRR : EfficientHigh.check ruleR01LLLLRR boxR01LLLLRR = true := by decide +kernel

theorem areaR01LLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLRR boxR01LLLLRR).symm.trans geometryR01LLLLRR) hit

theorem areaR01LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLLR 2 hit with left | right
  · exact areaR01LLLLRL p w left
  · exact areaR01LLLLRR p w right

theorem areaR01LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLL 0 hit with left | right
  · exact areaR01LLLLL p w left
  · exact areaR01LLLLR p w right

def boxR01LLLR : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(1359848396685639,1699810495857048),(-4305441243766195,-2152720621883098)]

def ruleR01LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LLLR : EfficientHigh.check ruleR01LLLR boxR01LLLR = true := by decide +kernel

theorem areaR01LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLR boxR01LLLR).symm.trans geometryR01LLLR) hit

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLL 6 hit with left | right
  · exact areaR01LLLL p w left
  · exact areaR01LLLR p w right

def boxR01LLR : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1699810495857048,2039772595028458),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨10788186952425728,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨61269407085502208,[2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨10788186952425728,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨61269407085502208,[2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨10788186952425728,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨61269407085502208,[2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (784,2231,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def boxR02LLL : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,9727076909039105),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def boxR02LLLL : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,9727076909039105),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := by decide +kernel

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit

def boxR02LLLR : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,9727076909039105),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def boxR02LLLRL : Box := [(63668139768255964,64847179393594037),(350174768725407793,353711887601422013),(8842797190035550,9727076909039105),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def ruleR02LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LLLRL : EfficientHigh.check ruleR02LLLRL boxR02LLLRL = true := by decide +kernel

theorem areaR02LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRL boxR02LLLRL).symm.trans geometryR02LLLRL) hit

def boxR02LLLRR : Box := [(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,9727076909039105),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def boxR02LLLRRL : Box := [(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,9284937049537327),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def boxR02LLLRRLL : Box := [(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,9284937049537327),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def ruleR02LLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LLLRRLL : EfficientHigh.check ruleR02LLLRRLL boxR02LLLRRLL = true := by decide +kernel

theorem areaR02LLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRRLL boxR02LLLRRLL).symm.trans geometryR02LLLRRLL) hit

def boxR02LLLRRLR : Box := [(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,9284937049537327),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def ruleR02LLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02LLLRRLR : EfficientHigh.check ruleR02LLLRRLR boxR02LLLRRLR = true := by decide +kernel

theorem areaR02LLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRRLR boxR02LLLRRLR).symm.trans geometryR02LLLRRLR) hit

theorem areaR02LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRRL 4 hit with left | right
  · exact areaR02LLLRRLL p w left
  · exact areaR02LLLRRLR p w right

def boxR02LLLRRR : Box := [(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(9284937049537327,9727076909039105),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def ruleR02LLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LLLRRR : EfficientHigh.check ruleR02LLLRRR boxR02LLLRRR = true := by decide +kernel

theorem areaR02LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRRR boxR02LLLRRR).symm.trans geometryR02LLLRRR) hit

theorem areaR02LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRR 2 hit with left | right
  · exact areaR02LLLRRL p w left
  · exact areaR02LLLRRR p w right

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLR 0 hit with left | right
  · exact areaR02LLLRL p w left
  · exact areaR02LLLRR p w right

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 5 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(9727076909039105,10611356628042660),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-1883630544147711,-1614540466412324)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(8842797190035550,10611356628042660),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (784,2319,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-12322745697531450,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5650891632443131,-5381801554707744)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (784,4142,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-11697682818625384,-10763603109415486),(-17942499442150940,-16318180760227671),(-15069044353181680,-12916323731298583),(0,1359848396685639),(-6423188712382983,-5381801554707744)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (784,4142,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-12378143575827809),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨41122936223888640,[2, 10, 1, 11, 0]⟩,.terminal⟩,⟨⟨16145972048199168,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨14788685765840128,[4, 2, 10, 1, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (784,4361,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10132266175796538,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-7423026020184073),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (784,4455,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(69563337894946331,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-6479425341073943),(-10878787173485114,-8159090380113836),(-11284714982586496,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]

def boxR07L : Box := [(69563337894946331,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(-8610882487532389,-6479425341073943),(-10878787173485114,-8159090380113836),(-11284714982586496,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(69563337894946331,70742377520284405),(353711887601422013,360786125353450453),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-6479425341073943),(-10878787173485114,-8159090380113836),(-11284714982586496,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (784,4545,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-8159090380113836,-5489591068477198),(-12409017372569299,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3042334310388130)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (784,4848,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-7365939111883466,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (784,5422,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (784,5430,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-11793539594822159,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-6458161865649292)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (784,5867,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,0)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19717801751941769),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,0)]

def boxR12RLRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,0)]

def ruleR12RLRL : FullHigh.Rule := .corner [⟨⟨27437056590818304,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨26116301519313920,[4, 0, 2, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨18504235927795712,[10, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR12RLRL : EfficientHigh.check ruleR12RLRL boxR12RLRL = true := by decide +kernel

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRL boxR12RLRL).symm.trans geometryR12RLRL) hit

def boxR12RLRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,0)]

def boxR12RLRRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-19717801751941769,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,0)]

def ruleR12RLRRL : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRL : EfficientHigh.check ruleR12RLRRL boxR12RLRRL = true := by decide +kernel

theorem areaR12RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRL boxR12RLRRL).symm.trans geometryR12RLRRL) hit

def boxR12RLRRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(2719696793371278,3399620991714097),(-4305441243766195,0)]

def ruleR12RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRR : EfficientHigh.check ruleR12RLRRR boxR12RLRRR = true := by decide +kernel

theorem areaR12RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRR boxR12RLRRR).symm.trans geometryR12RLRRR) hit

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRR 2 hit with left | right
  · exact areaR12RLRRL p w left
  · exact areaR12RLRRR p w right

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 1 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(3399620991714097,4079545190056917),(-4305441243766195,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨12240583447911168,[4, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26963532665466112,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨1089850484705792,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨31763627439844864,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (784,7705,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-7689649926763513,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4713174095598226),(2719696793371278,4079545190056917),(-4305441243766195,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨47631846806731264,[10, 1, 11, 3, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16923551077869824,[10, 1, 11, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7502196153326848,[10, 1, 11, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (784,7770,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(-14958332363542032,-13598483966856393),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-7628209298631133,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (784,9800,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(360786125353450453,367860363105478894),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(-11451673869124256,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9035195071176607),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (784,10049,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0784B002
