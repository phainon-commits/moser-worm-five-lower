import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,7360,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (366,7360,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7360,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (366,7360,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7360,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.rotate 2 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,7360,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (366,7364,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7364,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,7364,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR03LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR03LRL : native3View.lookup (366,7366,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7366,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR03LRR : native3View.lookup (366,7366,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7366,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,7366,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,7368,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR05LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR05LLR : native3View.lookup (366,7368,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7368,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,7368,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,0) .done (.branch (0,3) (.branch (0,1) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done)) .done) .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (366,7383,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7383,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (366,7383,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (366,7413,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7413,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (366,7413,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7413,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR07RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (366,7413,2,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7413,2,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (366,7413,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7413,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,7413,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,7445,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR09LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR09LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR09LLR : native3View.lookup (366,7445,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7445,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,7445,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,7489,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (366,7489,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7489,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (366,7489,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR12LLR : native3View.lookup (366,7511,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7511,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,7511,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR13RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR13RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR13RLL : native3View.lookup (366,7515,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7515,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,7515,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (1,0) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,7518,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RLL : native3View.lookup (366,7518,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7518,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (366,7518,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7518,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (366,7518,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7518,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,7518,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B037
