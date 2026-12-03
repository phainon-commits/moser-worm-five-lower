import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0864B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00RRL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (864,672,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01RLL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (864,674,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,674,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (864,674,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (864,677,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,677,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (864,677,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,677,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (864,677,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (864,678,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,678,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (1,0) (.branch (0,3) .done .done) .done) .done))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (864,678,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (864,684,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,684,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done .done)) .done))

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨60737426449586688,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨10291077091775744,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1029090496565504,[2, 1, 3, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (864,684,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨60737426449586688,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨10291077091775744,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1029090496565504,[2, 1, 3, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (864,684,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨60737426449586688,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨10291077091775744,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1029090496565504,[2, 1, 3, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (864,684,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (864,684,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,684,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (864,684,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,684,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨60737426449586688,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨10291077091775744,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1029090496565504,[2, 1, 3, 4, 0, 9]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (864,684,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR08LRL : native3View.lookup (864,700,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,700,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (864,700,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,700,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (864,700,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (864,700,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (864,703,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (864,710,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,710,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11RRL : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11RRL : native3View.lookup (864,710,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,710,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (864,710,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (864,710,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (864,710,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,710,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (864,710,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,710,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (864,710,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (864,710,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (864,725,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(864,725,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨53579789369877504,[9, 2, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨9054048897277952,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨3736277170385664,[9, 2, 7, 1, 8, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5687478600386816,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨53579789369877504,[9, 2, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨9054048897277952,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨3736277170385664,[9, 2, 7, 1, 8, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5687478600386816,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (864,725,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0864B003
