import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B218
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR00LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR00LLL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR00LRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR00R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,21239,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR01RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (270,21244,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21244,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,21244,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (270,21244,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21244,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (270,21244,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21244,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR02RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (270,21244,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21244,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (270,21244,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR03LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR03LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done))

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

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

def boxR03R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,21244,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR04LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR04LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR04LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

def boxR04R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,21244,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,12969435878718806),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def boxR05L : Box := [(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 4, 7, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def boxR05RL : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 10, 1, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def boxR05RRL : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 10, 1, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(11790396253380733,12969435878718806),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 10, 1, 6, 4, 7, 0]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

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

theorem source_R05 : hybridView.lookup (270,21263,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,12969435878718806),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def boxR06L : Box := [(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def boxR06LL : Box := [(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-14958332363542032),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def boxR06LRL : Box := [(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(11790396253380733,12969435878718806),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(7534522176590839,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

def boxR06R : Box := [(11790396253380733,12969435878718806),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,21269,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR07LLL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR07LLL : native3View.lookup (270,21283,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21283,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR07LRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,21283,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR08LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR08LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR08LLL : native3View.lookup (270,21296,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21296,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR08LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,21296,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7, 8]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (270,21328,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21328,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (2,1) .done .done) .done) .done)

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

def boxR09R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR09RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (270,21328,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21328,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (270,21328,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (270,21328,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21328,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (270,21328,3,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21328,3,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR10RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (270,21328,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21328,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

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

theorem source_R10 : hybridView.lookup (270,21328,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR11LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (270,21328,5,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21328,5,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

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

def boxR11R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,21328,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR12L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR12LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR12LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (270,21328,6,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21328,6,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,21328,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR13RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR13RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR13RRR : native3View.lookup (270,21331,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21331,0,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (270,21331,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR14L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR14RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR14RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR14RLR : native3View.lookup (270,21331,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21331,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR14RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (270,21331,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR15L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR15LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR15LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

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

def boxR15R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,21331,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B218
