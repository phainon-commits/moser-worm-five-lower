import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B204
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00LLL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 9, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(1076360310941548,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00LRL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 9, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(1076360310941548,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00RL : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,18149,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR01LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR01LLL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR01LLL : native3View.lookup (270,18192,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18192,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR01LRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR01RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR01RLL : native3View.lookup (270,18192,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18192,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR01RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR01RRL : native3View.lookup (270,18192,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18192,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (270,18192,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR02LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR02LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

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

def boxR02R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,18200,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR03LLL : native3View.lookup (270,18200,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18200,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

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

def boxR03R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR03RLL : native3View.lookup (270,18200,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18200,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR03RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

theorem exactR03RRL : native3View.lookup (270,18200,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18200,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,18200,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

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

def boxR04R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,18251,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR05LLL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) .done (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR05RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (270,18251,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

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

def boxR06R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,18253,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (270,18253,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18253,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (270,18253,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR08LLL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR08LLR : native3View.lookup (270,18296,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR08LRL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR08LRR : native3View.lookup (270,18296,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,18296,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR09LLL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR09LLL : native3View.lookup (270,18296,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR09LLR : native3View.lookup (270,18296,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR09LRL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR09LRL : native3View.lookup (270,18296,4,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,4,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR09LRR : native3View.lookup (270,18296,5,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,5,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,18296,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR10LLL : native3View.lookup (270,18296,6,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,6,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR10LLR : native3View.lookup (270,18296,7,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,7,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR10LRL : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR10LRL : native3View.lookup (270,18296,8,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,8,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR10LRR : native3View.lookup (270,18296,9,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18296,9,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,18296,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR11LL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR11LLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

theorem exactR11LLL : native3View.lookup (270,18321,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18321,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨1233592418452224,[9, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6557828435633152,[9, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨2542988817385472,[9, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨60927601679058688,[9, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨795582687398400,[9, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR11RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

theorem exactR11RLL : native3View.lookup (270,18321,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18321,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨1233592418452224,[9, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6557828435633152,[9, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨2542988817385472,[9, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨60927601679058688,[9, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨795582687398400,[9, 5, 1, 4, 7]⟩,.terminal⟩] .done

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

theorem source_R11 : hybridView.lookup (270,18321,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨6685029468117760,[9, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨58687535101692672,[9, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨5290677311476992,[9, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨1394352156640512,[12, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨6685029468117760,[9, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨58687535101692672,[9, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨5290677311476992,[9, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨1394352156640512,[12, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

theorem exactR12RLR : native3View.lookup (270,18342,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18342,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (270,18342,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR13RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR13RLL : native3View.lookup (270,18394,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18394,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (270,18394,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR14LLR : native3View.lookup (270,18404,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18404,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,3) (.branch (0,1) (.branch (1,1) (.branch (0,3) .done .done) .done) .done) .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,18404,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15LLL : native3View.lookup (270,18404,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18404,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (270,18404,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18404,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (270,18404,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18404,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,18404,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B204
