import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0878B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR00LL : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR00LLL : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

theorem exactR00LLL : native3View.lookup (878,1319,8,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1319,8,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (878,1319,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR01RL : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR01RLL : Box := [(11790396253380733,14148475504056880),(367860363105478894,371397481981493114),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(11790396253380733,14148475504056880),(371397481981493114,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR01RLR : native3View.lookup (878,1322,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1322,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (878,1322,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(0,2719696793371278),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR02RL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (878,1322,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR03RL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR03RRL : Box := [(11790396253380733,14148475504056880),(374934600857507334,378471719733521554),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(11790396253380733,14148475504056880),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (878,1322,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (878,1322,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR05RL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 8, 4, 12]⟩,(.cut 4 7 true (.side 8 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (878,1322,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR06LL : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR06LLL : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR06LLR : native3View.lookup (878,1327,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1327,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR06LRL : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (0,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done) .done))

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

def boxR06R : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (878,1327,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,1359848396685639),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR07LRL : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR07LRR : native3View.lookup (878,1330,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1330,0,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (878,1330,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR08LL : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,1359848396685639),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR08LRL : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR08LRR : native3View.lookup (878,1330,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1330,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (878,1330,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR09LL : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR09LLL : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR09LLR : native3View.lookup (878,1330,2,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1330,2,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR09LRL : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR09LRR : native3View.lookup (878,1330,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1330,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (878,1330,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR10LL : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR10LLL : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR10LLR : native3View.lookup (878,1330,4,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1330,4,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def boxR10LRL : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

theorem exactR10LRR : native3View.lookup (878,1330,5,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1330,5,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(11790396253380733,14148475504056880),(385545957485549994,389083076361564214),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,3229080932824645)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (878,1330,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR11LRL : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (878,1335,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1335,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR11RL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR11RRL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR11RRL : native3View.lookup (878,1335,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1335,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (878,1335,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(11790396253380733,14148475504056880),(367860363105478894,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR12L : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR12LL : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR12LRL : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR12LRL : native3View.lookup (878,1335,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1335,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR12RL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR12RRL : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR12RRL : native3View.lookup (878,1335,3,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1335,3,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (878,1335,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR13LL : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR13LRL : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (878,1335,4,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1335,4,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR13RL : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR13RRL : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (878,1335,5,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1335,5,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (878,1335,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(11790396253380733,14148475504056880),(382008838609535774,396157314113592655),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR14L : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR14LL : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR14LRL : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (878,1335,6,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1335,6,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR14RL : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR14RRL : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR14RRL : native3View.lookup (878,1335,7,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1335,7,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨56467132016945664,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7641448010314752,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3446183822448384,[12, 0, 9, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4502830188219136,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (878,1335,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(367860363105478894,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RLL : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RLL : native3View.lookup (878,1337,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1337,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(16506554754733027,18864634005409174),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (878,1337,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1337,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RRL : native3View.lookup (878,1337,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1337,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(16506554754733027,18864634005409174),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RRR : native3View.lookup (878,1337,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(878,1337,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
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

theorem source_R15 : hybridView.lookup (878,1337,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0878B007
