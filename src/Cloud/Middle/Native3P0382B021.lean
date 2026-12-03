import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR00LLL : native3View.lookup (382,3695,4,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3695,4,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR00LRL : native3View.lookup (382,3695,5,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3695,5,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR00RLL : native3View.lookup (382,3695,6,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3695,6,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR00RRL : native3View.lookup (382,3695,7,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3695,7,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,3695,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR01LLL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR01RLL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(0,1076360310941548)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,3695,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR02LLL : native3View.lookup (382,3695,10,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3695,10,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

theorem exactR02RLL : native3View.lookup (382,3695,11,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3695,11,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,3695,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR03L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR03LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR03LRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (382,3696,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3696,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR03RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR03RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (382,3696,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3696,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR03RRR : native3View.lookup (382,3696,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3696,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,3696,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (382,3696,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3696,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (382,3696,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3696,4,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,3696,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05LRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (382,3696,5,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3696,5,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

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

def boxR05R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (382,3696,6,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3696,6,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,3696,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (382,3696,7,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3696,7,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,3696,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR07L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR07LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR07LRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (382,3697,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3697,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR07RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR07RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (382,3697,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3697,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR07RRR : native3View.lookup (382,3697,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3697,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,3697,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (382,3697,3,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3697,3,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (382,3697,4,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3697,4,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,3697,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09LL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09LRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (382,3697,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3697,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (382,3697,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3697,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,3697,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (382,3697,7,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3697,7,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,3697,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR11LL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨30050727346712832,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42006866691215104,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR11LRL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (382,3698,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3698,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨30050727346712832,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42006866691215104,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR11RL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨30050727346712832,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42006866691215104,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR11RRL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11RRL : native3View.lookup (382,3698,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3698,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨30050727346712832,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42006866691215104,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,3698,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨30050727346712832,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42006866691215104,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (382,3698,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3698,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨30050727346712832,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42006866691215104,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,3698,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨30050727346712832,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42006866691215104,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (382,3698,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3698,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨30050727346712832,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42006866691215104,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,3698,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR14LL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

def boxR14LRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (382,3701,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3701,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (382,3701,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3701,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (382,3701,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3701,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (382,3701,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3701,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,3701,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15LL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR15LRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (382,3701,4,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3701,4,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (382,3701,5,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3701,5,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (382,3701,6,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3701,6,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,3701,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B021
