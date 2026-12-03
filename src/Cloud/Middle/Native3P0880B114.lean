import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B114
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00LLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR00LLL : native3View.lookup (880,12007,15,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12007,15,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (880,12007,16,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12007,16,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RL : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,12007,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨29261393650549760,[2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13848578803896576,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨19473716209698560,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨705801081353728,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8768104292429312,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,12010,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨29261393650549760,[2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13848578803896576,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨19473716209698560,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨705801081353728,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8768104292429312,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,12010,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨29261393650549760,[2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13848578803896576,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨19473716209698560,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨705801081353728,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8768104292429312,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR03RLL : native3View.lookup (880,12010,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12010,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (880,12010,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12010,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (880,12010,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12010,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,12010,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨29261393650549760,[2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13848578803896576,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨19473716209698560,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨705801081353728,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8768104292429312,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR04RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (880,12010,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12010,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,12010,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨29261393650549760,[2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13848578803896576,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨19473716209698560,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨705801081353728,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8768104292429312,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR05RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨29261393650549760,[2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13848578803896576,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨19473716209698560,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨705801081353728,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8768104292429312,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨29261393650549760,[2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13848578803896576,[7, 1, 3, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨19473716209698560,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨705801081353728,[7, 1, 3, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8768104292429312,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done))

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,12010,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR06LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨46557596737134080,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25499997300793856,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR06LLR : native3View.lookup (880,12012,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12012,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR06LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨46557596737134080,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25499997300793856,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (880,12012,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12012,2,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR06RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨46557596737134080,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25499997300793856,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR06RLR : native3View.lookup (880,12012,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12012,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR06RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨46557596737134080,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25499997300793856,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (880,12012,4,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12012,4,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,12012,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR07LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨46557596737134080,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25499997300793856,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR07LLR : native3View.lookup (880,12012,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12012,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨46557596737134080,[2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25499997300793856,[2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (880,12012,6,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12012,6,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (880,12012,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR08LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR08LLL : native3View.lookup (880,12013,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,12013,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR09LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR09LLL : native3View.lookup (880,12013,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (880,12013,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (880,12013,4,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,4,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR09RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR09RLL : native3View.lookup (880,12013,5,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,5,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (880,12013,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (880,12013,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,7,0),boxR09RRR,exactR09RRR,hit⟩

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

theorem source_R09 : hybridView.lookup (880,12013,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR10LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (880,12013,8,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,8,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (880,12013,9,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12013,9,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (880,12013,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (880,12018,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12018,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,12018,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (880,12018,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12018,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (880,12018,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12018,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (880,12018,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12018,3,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (880,12018,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12018,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,12018,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,12018,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR14RLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR14RLL : native3View.lookup (880,12019,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12019,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨21257838055368448,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15541826547653376,[7, 10, 11, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12131232090720000,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10659568203972352,[2, 7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9700877540451072,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2766251599762688,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨21257838055368448,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15541826547653376,[7, 10, 11, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12131232090720000,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10659568203972352,[2, 7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9700877540451072,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2766251599762688,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done)))) .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,12019,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR15LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) .done (.branch (2,0) .done .done))

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨21257838055368448,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15541826547653376,[7, 10, 11, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12131232090720000,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10659568203972352,[2, 7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9700877540451072,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2766251599762688,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨21257838055368448,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15541826547653376,[7, 10, 11, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12131232090720000,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨10659568203972352,[2, 7, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9700877540451072,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2766251599762688,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (0,0) .done .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,12019,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B114
