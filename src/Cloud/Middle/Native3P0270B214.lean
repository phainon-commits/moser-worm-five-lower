import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B214
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,18864634005409174),(141484755040568805,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR00RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,20211,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8839014578456656,-8159090380113836),(0,1076360310941548)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8839014578456656,-8159090380113836),(0,1076360310941548)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8839014578456656,-8159090380113836),(0,1076360310941548)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,20285,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8839014578456656,-8159090380113836),(0,1076360310941548)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8839014578456656,-8159090380113836),(0,1076360310941548)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-8839014578456656,-8159090380113836),(0,1076360310941548)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,20285,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR03LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR03LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,20300,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR04LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

theorem exactR04LLL : native3View.lookup (270,20304,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20304,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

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

def boxR04R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (270,20304,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR05RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR05RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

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

theorem source_R05 : hybridView.lookup (270,20347,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (270,20367,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20367,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR06RRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (270,20367,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20367,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

theorem exactR06RRR : native3View.lookup (270,20367,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20367,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,20367,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,0) (.branch (1,3) .done .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,20367,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR08RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR08RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (270,20367,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20367,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

theorem exactR08RLR : native3View.lookup (270,20367,4,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20367,4,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,20367,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,20367,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (270,20367,5,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20367,5,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (270,20367,6,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20367,6,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,20367,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR11RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

theorem exactR11RRR : native3View.lookup (270,20378,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20378,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (270,20378,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,1076360310941548)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (270,20378,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR13RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR13RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (270,20406,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20406,0,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (270,20406,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR14L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR14LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR14LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR14LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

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

def boxR14R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR14RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR14RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (270,20406,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

theorem exactR15RRR : native3View.lookup (270,20458,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,20458,0,0),boxR15RRR,exactR15RRR,hit⟩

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

theorem source_R15 : hybridView.lookup (270,20458,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B214
