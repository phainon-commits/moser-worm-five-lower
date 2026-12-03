import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B198
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,17301,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,17392,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,1) .done .done))) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,17457,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR03LLR : native3View.lookup (270,17480,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17480,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR03RLR : native3View.lookup (270,17480,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17480,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,17480,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR04LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

theorem exactR04LLR : native3View.lookup (270,17505,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17505,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

theorem exactR04RLR : native3View.lookup (270,17505,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17505,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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

theorem source_R04 : hybridView.lookup (270,17505,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR05LLR : native3View.lookup (270,17506,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17506,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR05RLR : native3View.lookup (270,17506,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17506,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,17506,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (270,17511,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17511,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR06RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (270,17511,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17511,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (270,17511,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,17514,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR08LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR08LRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

theorem exactR08LRL : native3View.lookup (270,17514,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17514,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR08R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,17514,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR09LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR09LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

theorem exactR09LLR : native3View.lookup (270,17514,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17514,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR09RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (270,17514,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR10LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,3) .done .done))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,17514,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR11LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (270,17522,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,17522,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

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

def boxR13R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (270,17524,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17524,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13RRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (270,17524,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(11790396253380733,12969435878718806),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR14L : Box := [(11790396253380733,12969435878718806),(134410517288540364,137947636164554584),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR14LL : Box := [(11790396253380733,12969435878718806),(134410517288540364,137947636164554584),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-9518938776799475),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(11790396253380733,12969435878718806),(134410517288540364,137947636164554584),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR14LRL : Box := [(11790396253380733,12969435878718806),(134410517288540364,137947636164554584),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-9518938776799475,-8159090380113836),(2152720621883097,3229080932824645),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(11790396253380733,12969435878718806),(134410517288540364,137947636164554584),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(11790396253380733,12969435878718806),(137947636164554584,141484755040568805),(10611356628042660,12379916066049770),(-9518938776799475,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,17527,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR15L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR15LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨45344561997940736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5003144411287040,[12, 9, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨21709887628700160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR15LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

theorem exactR15LRL : native3View.lookup (270,17575,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,17575,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨45344561997940736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5003144411287040,[12, 9, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨21709887628700160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨45344561997940736,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5003144411287040,[12, 9, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨21709887628700160,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,17575,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B198
