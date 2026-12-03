import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B199
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (270,17677,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17677,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,17677,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR01LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR01LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR01LLR : native3View.lookup (270,17681,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17681,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,17681,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR02LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,17681,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,17695,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (270,17695,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17695,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (270,17695,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17695,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (270,17695,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17695,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (270,17695,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17695,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (270,17695,4,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17695,4,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (270,17695,5,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17695,5,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (270,17695,6,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17695,6,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR04RRR : native3View.lookup (270,17695,7,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17695,7,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,17695,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done)) .done)) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,17695,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR06LLR : native3View.lookup (270,17708,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17708,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR06LRL : native3View.lookup (270,17708,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17708,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR06LRR : native3View.lookup (270,17708,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17708,2,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (270,17708,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(5381801554707742,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,17708,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (270,17736,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (270,17736,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17736,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (270,17736,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17736,1,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,17736,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR10RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR10RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR10RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,17739,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR11LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR11LLR : native3View.lookup (270,17739,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17739,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR11LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR11LRR : native3View.lookup (270,17739,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17739,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR11RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,17739,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR12LLL : native3View.lookup (270,17767,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17767,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (270,17767,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR13LLL : native3View.lookup (270,17777,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17777,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR13LLR : native3View.lookup (270,17777,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17777,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR13LRR : native3View.lookup (270,17777,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17777,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (270,17777,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,17810,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR15LLR : native3View.lookup (270,17810,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17810,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR15LRR : native3View.lookup (270,17810,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17810,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (270,17810,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B199
