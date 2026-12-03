import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B096
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR00LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR00LLL : native3View.lookup (880,11684,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11684,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨3942041862871808,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22969376199064064,[7, 10, 11, 8, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22444923350775808,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3393649229778432,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19307603395437824,[7, 10, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (880,11684,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11684,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨3942041862871808,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22969376199064064,[7, 10, 11, 8, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22444923350775808,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3393649229778432,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19307603395437824,[7, 10, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR00RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR00RLL : native3View.lookup (880,11684,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11684,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨3942041862871808,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22969376199064064,[7, 10, 11, 8, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22444923350775808,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3393649229778432,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19307603395437824,[7, 10, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR00RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (880,11684,4,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11684,4,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨3942041862871808,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22969376199064064,[7, 10, 11, 8, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22444923350775808,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3393649229778432,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19307603395437824,[7, 10, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,11684,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR01LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR01LLL : native3View.lookup (880,11684,5,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11684,5,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨3942041862871808,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22969376199064064,[7, 10, 11, 8, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22444923350775808,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3393649229778432,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19307603395437824,[7, 10, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR01RLL : native3View.lookup (880,11684,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11684,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨3942041862871808,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22969376199064064,[7, 10, 11, 8, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22444923350775808,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3393649229778432,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19307603395437824,[7, 10, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,11684,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (880,11691,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11691,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) .done (.branch (0,0) .done .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,11691,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (880,11691,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11691,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (880,11691,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11691,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,11691,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (880,11691,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11691,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,11691,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (880,11691,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11691,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,11691,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨55858115279456512,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨16199478758471424,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,11691,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR07LLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR07LLL : native3View.lookup (880,11693,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR07LLR : native3View.lookup (880,11693,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,11693,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR08LLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR08LLL : native3View.lookup (880,11693,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR08LLR : native3View.lookup (880,11693,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (880,11693,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (880,11693,5,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,5,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR08RLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR08RLL : native3View.lookup (880,11693,6,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,6,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR08RLR : native3View.lookup (880,11693,7,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,7,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR08RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (880,11693,8,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,8,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (880,11693,9,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11693,9,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,11693,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR09LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨21009028017432320,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨39042164354406912,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3273892497756928,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8732509168331776,[5, 0, 9, 2, 7, 10, 11]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR09LLR : native3View.lookup (880,11694,6,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11694,6,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨21009028017432320,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨39042164354406912,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3273892497756928,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8732509168331776,[5, 0, 9, 2, 7, 10, 11]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (880,11694,7,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11694,7,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨21009028017432320,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨39042164354406912,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3273892497756928,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8732509168331776,[5, 0, 9, 2, 7, 10, 11]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨21009028017432320,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨39042164354406912,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3273892497756928,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8732509168331776,[5, 0, 9, 2, 7, 10, 11]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (880,11694,8,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11694,8,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,11694,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR10LLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR10LLL : native3View.lookup (880,11695,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11695,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨40838633570775296,[7, 1, 3, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨26788405469945088,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,.terminal⟩,⟨⟨4430554997207552,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (880,11695,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11695,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨40838633570775296,[7, 1, 3, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨26788405469945088,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,.terminal⟩,⟨⟨4430554997207552,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨40838633570775296,[7, 1, 3, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨26788405469945088,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,.terminal⟩,⟨⟨4430554997207552,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR10RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (880,11695,3,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11695,3,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨40838633570775296,[7, 1, 3, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨26788405469945088,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,.terminal⟩,⟨⟨4430554997207552,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,11695,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR11RLL : native3View.lookup (880,11696,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11696,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (880,11696,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11696,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 8, 5]⟩,(.rotate 8 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done) .done))

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(11558711371827932,12238635570170752),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (880,11696,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11696,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,11696,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR12LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨39572939842255872,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨32484654195672064,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR12LLR : native3View.lookup (880,11697,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11697,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,11697,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR13LLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨39572939842255872,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨32484654195672064,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR13LLR : native3View.lookup (880,11697,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11697,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨39572939842255872,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨32484654195672064,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (880,11697,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11697,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR13RLL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨39572939842255872,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨32484654195672064,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨39572939842255872,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨32484654195672064,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (880,11697,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11697,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,11697,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR14LLL : native3View.lookup (880,11699,4,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11699,4,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR14RLL : native3View.lookup (880,11699,5,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11699,5,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (880,11699,6,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11699,6,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR14RRL : native3View.lookup (880,11699,7,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11699,7,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11898673470999342,12238635570170752),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (880,11699,8,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11699,8,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,11699,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨18201850668994304,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26543928461751552,[10, 11, 8, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 4 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8692579389735168,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8803860739783168,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9815374777663744,[7, 10, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR15RRL : native3View.lookup (880,11701,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11701,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (880,11701,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11701,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,11701,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B096
