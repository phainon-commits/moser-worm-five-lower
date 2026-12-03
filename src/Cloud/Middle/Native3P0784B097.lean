import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B097
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done))) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,11704,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,11704,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,11704,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (784,11705,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11705,0,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (784,11705,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11705,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,11705,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,11705,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (784,11705,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11705,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,11705,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,11705,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,11705,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,11709,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,11709,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (784,11710,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11710,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,11710,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,11710,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,11710,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR13LL : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (784,11713,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,11713,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (784,11713,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR14LL : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (784,11713,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,0)]

def boxR15LL : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,11713,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B097
