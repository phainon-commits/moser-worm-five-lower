import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B675
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨59780106763764736,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12277487274163200,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (768,34892,11,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34892,11,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨59780106763764736,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12277487274163200,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,34892,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (768,34893,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))) .done)

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (768,34893,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨24805454737767168,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19433729312106240,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨27818409988054528,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (768,34893,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,34893,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02LLL : native3View.lookup (768,34893,3,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,3,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02LLR : native3View.lookup (768,34893,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02LRL : native3View.lookup (768,34893,5,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,5,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (768,34893,6,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,6,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨24805454737767168,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19433729312106240,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨27818409988054528,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (768,34893,7,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,7,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (768,34893,8,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,8,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,34893,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (768,34893,9,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,9,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (768,34893,10,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,10,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (768,34893,11,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,11,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨24805454737767168,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19433729312106240,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨27818409988054528,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done))

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,34893,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04LLL : native3View.lookup (768,34893,12,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,12,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04LLR : native3View.lookup (768,34893,13,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,13,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (768,34893,14,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,14,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (768,34893,15,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,15,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨24805454737767168,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19433729312106240,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨27818409988054528,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (768,34893,16,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,16,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (768,34893,17,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,17,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,34893,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (768,34893,18,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,18,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (768,34893,19,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,19,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,34893,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR06LRL : native3View.lookup (768,34893,20,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,20,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨24805454737767168,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19433729312106240,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨27818409988054528,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,34893,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (768,34893,21,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,21,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (768,34893,22,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,22,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (768,34893,23,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,23,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (768,34893,24,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,24,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨24805454737767168,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19433729312106240,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨27818409988054528,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (768,34893,25,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,25,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,34893,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08LLL : native3View.lookup (768,34893,26,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,26,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08LRL : native3View.lookup (768,34893,27,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,27,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨24805454737767168,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19433729312106240,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨27818409988054528,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (768,34893,28,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34893,28,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,34893,7,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (768,34895,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) .done .done)))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,34895,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10LLL : native3View.lookup (768,34895,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10LLR : native3View.lookup (768,34895,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR10RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (768,34895,3,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,3,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (768,34895,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,34895,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (768,34895,5,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,5,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (768,34895,6,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,6,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (768,34895,7,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,7,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,34895,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (768,34895,8,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,8,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12LLR : native3View.lookup (768,34895,9,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,9,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (768,34895,10,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,10,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (768,34895,11,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,11,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,34895,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (768,34895,12,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,12,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (768,34895,13,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,13,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,34895,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR14LLL : native3View.lookup (768,34895,14,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,14,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,1) .done .done))

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,34895,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (768,34895,15,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,15,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (768,34895,16,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34895,16,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨46853048389321472,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨16560034417633536,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8644511230972928,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,34895,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B675
