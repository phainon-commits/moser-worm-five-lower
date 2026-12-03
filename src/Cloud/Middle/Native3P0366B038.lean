import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,7518,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,7524,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LLL : native3View.lookup (366,7524,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7524,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,7524,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR03LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(6458161865649291,7534522176590839),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR03LLR : native3View.lookup (366,7529,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7529,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨49092775198929664,[4, 12, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨10385993061326592,[12, 0, 9, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨6068448313929984,[12, 0, 9, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6510377463741696,[12, 0, 9, 2, 5, 1, 6, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,7529,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨40692753439165696,[4, 12, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨10821542056360960,[12, 0, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨422453114316032,[12, 0, 9, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨20120845428085248,[12, 0, 9, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,129104838974519034),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR04RLL : native3View.lookup (366,7531,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7531,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR04RLR : native3View.lookup (366,7531,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7531,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(8842797190035550,10611356628042660),(4079545190056917,4759469388399736),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR04RRL : native3View.lookup (366,7531,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7531,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(129104838974519034,130873398412526144),(8842797190035550,10611356628042660),(4759469388399736,5439393586742556),(7534522176590839,8610882487532388),(0,1359848396685639),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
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

theorem source_R04 : hybridView.lookup (366,7531,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨48323168010512128,[4, 12, 0, 9, 2, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12885387359783680,[0, 9, 2, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6410444545939456,[4, 12, 9, 2, 5, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4438594121692672,[12, 9, 8, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,7575,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR06LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,3) .done .done))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR06LRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (366,7576,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7576,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (366,7576,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7576,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (366,7576,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR07LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done) .done)

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,1) .done .done) .done))

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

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

theorem source_R07 : hybridView.lookup (366,7576,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,14148475504056880),(0,2719696793371278),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,14148475504056880),(0,2719696793371278),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,14148475504056880),(0,2719696793371278),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(0,2719696793371278),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨38056468648741888,[1, 4, 12, 0]⟩,.terminal⟩,⟨⟨29931237703323904,[9, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨4069887685862144,[10, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,7600,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR09LL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR09LRL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(0,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,7659,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,7659,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨44712402585754368,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2570252439010304,[4, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨22875423218555136,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1899515794608128,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (366,7711,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7711,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨44712402585754368,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2570252439010304,[4, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨22875423218555136,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1899515794608128,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,7711,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR12RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,7729,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR13LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR13LLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,1359848396685639),(4305441243766194,6458161865649291),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

theorem exactR13LLL : native3View.lookup (366,7733,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7733,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,3) .done .done))) .done)) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,7733,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def boxR14RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-3399620991714099,-2719696793371279),(0,1076360310941548)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,0) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)) .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,7733,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR15LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR15LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR15LLL : native3View.lookup (366,7737,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7737,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR15LLR : native3View.lookup (366,7737,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7737,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR15RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,7737,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B038
