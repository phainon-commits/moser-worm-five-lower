import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B091
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14278408165199210),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(13598483966856391,14278408165199210),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14278408165199210),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,11555,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨30837689932675840,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨680777776357376,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8098483696317184,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2165464136032000,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7558545122320128,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨21429882886660096,[7, 1, 8, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨1286750487565312,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (880,11556,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11556,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨30837689932675840,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨680777776357376,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8098483696317184,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2165464136032000,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7558545122320128,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨21429882886660096,[7, 1, 8, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨1286750487565312,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done)))

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨30837689932675840,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨680777776357376,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8098483696317184,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2165464136032000,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7558545122320128,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨21429882886660096,[7, 1, 8, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨1286750487565312,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done .done))) .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,11556,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨30837689932675840,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨680777776357376,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8098483696317184,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2165464136032000,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7558545122320128,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨21429882886660096,[7, 1, 8, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨1286750487565312,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (880,11556,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11556,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨30837689932675840,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨680777776357376,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8098483696317184,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2165464136032000,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7558545122320128,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨21429882886660096,[7, 1, 8, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨1286750487565312,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (0,0) .done .done))))))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,11556,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03LL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03LLL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (880,11556,6,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11556,6,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR03LRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR03LRL : native3View.lookup (880,11556,7,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11556,7,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 12]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-10763603109415486,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨30837689932675840,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨680777776357376,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8098483696317184,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2165464136032000,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7558545122320128,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨21429882886660096,[7, 1, 8, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨1286750487565312,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,11556,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨59064180532713728,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨12993413505214208,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (880,11558,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11558,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (880,11558,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11558,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (880,11558,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11558,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,11558,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨59064180532713728,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨12993413505214208,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (880,11558,10,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11558,10,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (880,11558,11,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11558,11,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,11558,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨59064180532713728,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨12993413505214208,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,11558,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR07LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 0, 2]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 0, 2]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (880,11561,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11561,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 0, 2]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (880,11561,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11561,1,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,11561,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR08LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨29122993947279872,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨40292975951952384,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨2641624138695680,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR08LLR : native3View.lookup (880,11563,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11563,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨29122993947279872,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨40292975951952384,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨2641624138695680,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (880,11563,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11563,1,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR08RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨29122993947279872,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨40292975951952384,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨2641624138695680,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR08RLR : native3View.lookup (880,11563,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11563,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR08RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨29122993947279872,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨40292975951952384,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨2641624138695680,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (880,11563,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11563,3,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (880,11563,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR09LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR09LLL : native3View.lookup (880,11564,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11564,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨40580941771165184,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨12782135902433024,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨18694516364329728,[4, 0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (880,11564,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11564,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨40580941771165184,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨12782135902433024,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨18694516364329728,[4, 0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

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

def boxR09R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨40580941771165184,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨12782135902433024,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨18694516364329728,[4, 0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (880,11564,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11564,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,68384298269608258),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨40580941771165184,[7, 1, 8, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨12782135902433024,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨18694516364329728,[4, 0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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

theorem source_R09 : hybridView.lookup (880,11564,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (880,11568,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (880,11568,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (880,11568,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (880,11568,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,3,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (880,11568,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,11568,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (880,11568,9,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,9,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (880,11568,10,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,10,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (880,11568,11,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,11,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (880,11568,12,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,12,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (880,11568,13,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,13,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (880,11568,14,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,14,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (880,11568,15,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,15,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,11568,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (880,11568,16,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,16,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (880,11568,17,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,17,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (880,11568,18,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,18,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR12LRR : native3View.lookup (880,11568,19,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,19,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,11568,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,11568,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (880,11568,20,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,20,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (880,11568,21,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,21,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (880,11568,22,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,22,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (880,11568,23,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,23,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,11568,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR15LLL : native3View.lookup (880,11568,24,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,24,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (880,11568,25,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11568,25,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,11568,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B091
