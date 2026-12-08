import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0017B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-4305441243766195,-230548992700290),(0,2719696793371278),(-3142554173903902,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]
def boxR01L : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]
def boxR01LL : Box := [(57772941641565597,58362461454234633),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LR : Box := [(58362461454234633,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]
def boxR01LRL : Box := [(58362461454234633,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3498171010560034),(-10878787173485114,-8159090380113836),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done))) .done)
def boxR01LRR : Box := [(58362461454234633,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3498171010560034,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]
def boxR01LRRL : Box := [(58362461454234633,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3498171010560034,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2527153858070353),(0,2719696793371278),(-3236025843738022,0)]
def ruleR01LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR01LRRR : Box := [(58362461454234633,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3498171010560034,-3229080932824647),(-10878787173485114,-8159090380113836),(-2527153858070353,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]
def ruleR01LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-748866472374510),(0,2719696793371278),(-3236025843738022,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-4305441243766195,-1267183231472789),(0,2719696793371278),(-3329497513572141,0)]
def boxR02L : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-4305441243766195,-1267183231472789),(0,2719696793371278),(-3329497513572141,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def boxR02R : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-4305441243766195,-1267183231472789),(0,2719696793371278),(-3329497513572141,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR03L : Box := [(56593902016227524,57772941641565597),(106113566280426603,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR03RL : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR03RRL : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)
def boxR03RRR : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-5439393586742557,0),(-2690900777353873,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR03RRRL : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03RRRR : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR03RRRRL : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def boxR03RRRRLL : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR03RRRRLR : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done
def boxR03RRRRR : Box := [(57772941641565597,58951981266903670),(106113566280426603,113187804032455044),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRRL,boxR01LRRL),(ruleR01LRRR,boxR01LRRR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RRL,boxR03RRL),(ruleR03RRRL,boxR03RRRL),(ruleR03RRRRLL,boxR03RRRRLL),(ruleR03RRRRLR,boxR03RRRRLR),(ruleR03RRRRR,boxR03RRRRR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((17,154,0,0),boxR00),((17,154,1,0),boxR01),((17,154,2,0),boxR02),((17,154,5,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 17 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 17 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (17,154,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit
theorem geometryR01LRRL : EfficientHigh.check ruleR01LRRL boxR01LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRL boxR01LRRL).symm.trans geometryR01LRRL) hit
theorem geometryR01LRRR : EfficientHigh.check ruleR01LRRR boxR01LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRR boxR01LRRR).symm.trans geometryR01LRRR) hit
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRR 6 hit with left | right
  · exact areaR01LRRL p w left
  · exact areaR01LRRR p w right
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (17,154,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (17,154,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit
theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit
theorem geometryR03RRRRLL : EfficientHigh.check ruleR03RRRRLL boxR03RRRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLL boxR03RRRRLL).symm.trans geometryR03RRRRLL) hit
theorem geometryR03RRRRLR : EfficientHigh.check ruleR03RRRRLR boxR03RRRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRLR boxR03RRRRLR).symm.trans geometryR03RRRRLR) hit
theorem areaR03RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRL 6 hit with left | right
  · exact areaR03RRRRLL p w left
  · exact areaR03RRRRLR p w right
theorem geometryR03RRRRR : EfficientHigh.check ruleR03RRRRR boxR03RRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRR boxR03RRRRR).symm.trans geometryR03RRRRR) hit
theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRR 5 hit with left | right
  · exact areaR03RRRRL p w left
  · exact areaR03RRRRR p w right
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 3 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (17,154,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
end FifthStrict.CloudMiddle.LateFirstP0017B000
