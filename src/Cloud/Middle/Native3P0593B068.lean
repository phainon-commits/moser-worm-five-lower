import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B068
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LL : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LLL : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (593,2012,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2012,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RLL : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (593,2012,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR01LL : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,0)]

def boxR01LLL : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01LLR : native3View.lookup (593,2012,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2012,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-2152720621883098,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-2152720621883098,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (593,2012,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR02LLL : native3View.lookup (593,2013,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2013,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR02RLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR02RLL : native3View.lookup (593,2013,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2013,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-2152720621883098,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR02RRL : native3View.lookup (593,2013,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2013,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-2152720621883098,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (593,2013,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR03LLL : native3View.lookup (593,2013,3,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2013,3,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR03LRL : native3View.lookup (593,2013,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2013,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR03RLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR03RLL : native3View.lookup (593,2013,5,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2013,5,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-2152720621883098,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR03RRL : native3View.lookup (593,2013,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2013,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-2152720621883098,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,2013,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR04RLR : native3View.lookup (593,2017,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2017,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,2017,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,2017,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR06RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR06RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (593,2026,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2026,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done)))) .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,2026,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR07RRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,2026,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR08LLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (593,2026,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2026,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done)

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR08LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (593,2026,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2026,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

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

def boxR08R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR08RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR08RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (593,2026,3,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2026,3,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,2026,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR09LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR09LLL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR09LRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR09RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR09RLL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR09RRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨27129543895410176,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3293459999716352,[10, 1, 11, 3, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨15636080896303104,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3239044633372160,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3470949803437568,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨19288514809688576,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,2026,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR10RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨12046026416902400,[2, 7, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20621185617497856,[5, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3650899094578176,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18716988368438528,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal))⟩,⟨⟨8730888947559680,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨8291605592951296,[10, 1, 11, 8, 4, 5, 0, 9, 6, 2, 7]⟩,(.cut 2 8 true (.side 8 true) (.cut 1 6 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,2028,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR11L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR11RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR11RRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨4518062234845184,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24004965514899200,[7, 10, 1, 11, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7574474085247488,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11177179567714304,[11, 5, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24782912635221760,[0, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,2030,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR12L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR12LL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR12LLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (593,2032,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2032,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨11798310712618240,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9996019130372096,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9967571419390976,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13888567362723072,[6, 2, 7, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26407125412823552,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨11798310712618240,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9996019130372096,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9967571419390976,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13888567362723072,[6, 2, 7, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26407125412823552,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal))⟩] (.branch (2,0) (.branch (0,1) (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done (.branch (0,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done))) .done)) .done) .done)

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR12RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR12RLL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (593,2032,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2032,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨11798310712618240,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9996019130372096,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9967571419390976,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13888567362723072,[6, 2, 7, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26407125412823552,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨11798310712618240,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9996019130372096,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9967571419390976,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13888567362723072,[6, 2, 7, 10, 1, 11, 3, 4, 5, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26407125412823552,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,2032,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (593,2036,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2036,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨22811318719546112,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22044073232168960,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19830037862129152,[2, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7372164224083712,[11, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13RLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (593,2036,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,2036,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨22811318719546112,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22044073232168960,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19830037862129152,[2, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7372164224083712,[11, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR13RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨22811318719546112,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22044073232168960,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19830037862129152,[2, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7372164224083712,[11, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,2036,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨22811318719546112,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22044073232168960,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19830037862129152,[2, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7372164224083712,[11, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR14RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR14RLL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨22811318719546112,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22044073232168960,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19830037862129152,[2, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7372164224083712,[11, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR14RRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨22811318719546112,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22044073232168960,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19830037862129152,[2, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7372164224083712,[11, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (593,2036,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR15L : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR15RL : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(62489100142917890,63668139768255964),(332489174345336692,336026293221350912),(5305678314021330,6189958033024885),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def boxR15RRL : Box := [(62489100142917890,63668139768255964),(332489174345336692,334257733783343802),(5305678314021330,6189958033024885),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,6189958033024885),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨27206536677206784,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨437953922028032,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21495638359144192,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7231844984889088,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15685620094659840,[11, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (593,2038,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B068
