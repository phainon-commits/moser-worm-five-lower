import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B073
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLR : native3View.lookup (593,2125,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2125,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 3, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,2125,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR01LLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01LLR : native3View.lookup (593,2125,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2125,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 9, 2, 10, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (593,2125,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR02LLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,2125,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR03LRL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (1,1) .done .done) .done))))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,2125,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR04LL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def boxR04LLL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR04LLR : native3View.lookup (593,2125,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2125,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR04LRL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR04LRR : native3View.lookup (593,2125,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2125,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR04RL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,2125,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR05LRL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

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

def boxR05R : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (593,2125,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (593,2141,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2141,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (593,2141,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2141,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (593,2141,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2141,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,2141,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,2144,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,2144,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09LRL : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09LRL : native3View.lookup (593,2146,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (593,2146,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLR : native3View.lookup (593,2146,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,2146,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR10RLL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR10RLL : native3View.lookup (593,2146,3,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,3,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR10RLR : native3View.lookup (593,2146,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,2146,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (593,2146,5,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,5,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11RLR : native3View.lookup (593,2146,6,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,6,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,2146,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12LLL : native3View.lookup (593,2146,7,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,7,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12LLR : native3View.lookup (593,2146,8,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,8,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12RLL : native3View.lookup (593,2146,9,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,9,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (593,2146,10,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2146,10,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(63668139768255964,66026219018932111),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,2146,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (593,2147,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (593,2147,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,2147,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (593,2147,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,2147,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (593,2147,3,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,3,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (593,2147,4,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,4,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR15LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15LRL : native3View.lookup (593,2147,5,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,5,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15LRR : native3View.lookup (593,2147,6,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,6,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (593,2147,7,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,7,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (593,2147,8,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,8,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RRL : native3View.lookup (593,2147,9,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,9,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR15RRR : native3View.lookup (593,2147,10,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2147,10,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,2147,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B073
