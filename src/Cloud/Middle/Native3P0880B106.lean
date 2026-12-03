import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B106
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)) .done))

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,11806,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (880,11806,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11806,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,11806,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (880,11806,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11806,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,11806,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (880,11809,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11809,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (880,11809,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11809,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (880,11809,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11809,2,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,11809,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (880,11809,3,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11809,3,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (880,11809,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11809,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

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

def boxR04R : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,11809,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,11809,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (880,11809,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11809,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (880,11809,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11809,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,11809,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨42329787631100160,[7, 11, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨19642262373195264,[7, 11, 4, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3374804794288384,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨2762947972474624,[7, 11, 8, 4, 12, 0, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2283563260250624,[7, 3, 8, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1664228006618880,[7, 3, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done)))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,11810,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (880,11811,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11811,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (880,11811,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11811,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,11811,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (880,11811,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11811,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,1) (.branch (0,0) .done .done) .done) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,11811,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨37902644602088704,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨28233936486335488,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5921012949503744,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨37902644602088704,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨28233936486335488,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5921012949503744,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (880,11814,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11814,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨37902644602088704,[7, 1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨28233936486335488,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5921012949503744,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,11814,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨8950662929839104,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨6220575459182336,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨26874419919648000,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2488135376752896,[7, 1, 4, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8402849620370176,[7, 11, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨19120950732135424,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (880,11815,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11815,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (880,11815,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11815,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (880,11815,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨8950662929839104,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨6220575459182336,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨26874419919648000,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2488135376752896,[7, 1, 4, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8402849620370176,[7, 11, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨19120950732135424,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (880,11815,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11815,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (880,11815,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (880,11817,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11817,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)) .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (880,11817,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11817,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (880,11817,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11817,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (880,11817,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11817,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,11817,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨22509407157576192,[7, 3, 1, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9138091887427328,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨2722737938710528,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨20361715878149888,[0, 2, 7, 11, 1, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3300612806091520,[7, 3, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3827473061035776,[7, 11, 1, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10197555308936704,[7, 11, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (880,11825,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,11825,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨22509407157576192,[7, 3, 1, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9138091887427328,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨2722737938710528,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨20361715878149888,[0, 2, 7, 11, 1, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3300612806091520,[7, 3, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3827473061035776,[7, 11, 1, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10197555308936704,[7, 11, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨22509407157576192,[7, 3, 1, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9138091887427328,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨2722737938710528,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨20361715878149888,[0, 2, 7, 11, 1, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3300612806091520,[7, 3, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3827473061035776,[7, 11, 1, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10197555308936704,[7, 11, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨22509407157576192,[7, 3, 1, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9138091887427328,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨2722737938710528,[7, 3, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨20361715878149888,[0, 2, 7, 11, 1, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3300612806091520,[7, 3, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3827473061035776,[7, 11, 1, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10197555308936704,[7, 11, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,11825,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 11, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,11829,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B106
