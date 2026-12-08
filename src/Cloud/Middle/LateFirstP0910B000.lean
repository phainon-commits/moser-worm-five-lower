import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0910B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4739995373251024,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 9, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))
def boxR01 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4839426206112080,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 12, 1, 9, 8, 4, 10, 11, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(0,4716158501352293),(353711887601422013,367860363105478894),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5192912660000479,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 12, 1, 9, 8, 4, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-10878787173485114,-6338756667720921),(6458161865649291,7866224178649694),(-16318180760227671,-10878787173485114),(6492903714038737,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 9, 4, 10, 5, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(57772941641565597,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-10878787173485114),(0,2856164148703919),(-5439393586742557,0),(0,4305441243766194)]
def boxR04L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-10878787173485114),(0,2856164148703919),(-5439393586742557,0),(0,4305441243766194)]
def boxR04LL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,0),(0,4305441243766194)]
def boxR04LLL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04LLLL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR04LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done
def boxR04LLLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04LLLRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def ruleR04LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 4, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR04LLLRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR04LLLRRL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR04LLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR04LLLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR04LLLRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR04LLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 4, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04LLLRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR04LLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04LLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(0,4305441243766194)]
def boxR04LLRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(0,4305441243766194)]
def ruleR04LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done
def boxR04LLRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(0,4305441243766194)]
def boxR04LLRRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(0,2152720621883097)]
def ruleR04LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 4]⟩,.terminal⟩] .done
def boxR04LLRRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04LLRRRL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR04LLRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR04LLRRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 4]⟩,.terminal⟩] .done
def boxR04LLRRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-13598483966856393),(0,2856164148703919),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR04LLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 8, 4]⟩,.terminal⟩] .done
def boxR04LR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-13598483966856393,-10878787173485114),(0,2856164148703919),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-16318180760227671,-10878787173485114),(0,2856164148703919),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04LLLL,boxR04LLLL),(ruleR04LLLRL,boxR04LLLRL),(ruleR04LLLRRL,boxR04LLLRRL),(ruleR04LLLRRRL,boxR04LLLRRRL),(ruleR04LLLRRRR,boxR04LLLRRRR),(ruleR04LLRL,boxR04LLRL),(ruleR04LLRRL,boxR04LLRRL),(ruleR04LLRRRL,boxR04LLRRRL),(ruleR04LLRRRRL,boxR04LLRRRRL),(ruleR04LLRRRRR,boxR04LLRRRRR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((910,1202,1,0),boxR00),((910,1202,4,0),boxR01),((910,1202,5,0),boxR02),((910,1202,8,0),boxR03),((910,1362,0,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 910 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 910 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (910,1202,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (910,1202,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (910,1202,5,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (910,1202,8,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LLLL : EfficientHigh.check ruleR04LLLL boxR04LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLL boxR04LLLL).symm.trans geometryR04LLLL) hit
theorem geometryR04LLLRL : EfficientHigh.check ruleR04LLLRL boxR04LLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRL boxR04LLLRL).symm.trans geometryR04LLLRL) hit
theorem geometryR04LLLRRL : EfficientHigh.check ruleR04LLLRRL boxR04LLLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRRL boxR04LLLRRL).symm.trans geometryR04LLLRRL) hit
theorem geometryR04LLLRRRL : EfficientHigh.check ruleR04LLLRRRL boxR04LLLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04LLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRRRL boxR04LLLRRRL).symm.trans geometryR04LLLRRRL) hit
theorem geometryR04LLLRRRR : EfficientHigh.check ruleR04LLLRRRR boxR04LLLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04LLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRRRR boxR04LLLRRRR).symm.trans geometryR04LLLRRRR) hit
theorem areaR04LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLRRR 2 hit with left | right
  · exact areaR04LLLRRRL p w left
  · exact areaR04LLLRRRR p w right
theorem areaR04LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLRR 0 hit with left | right
  · exact areaR04LLLRRL p w left
  · exact areaR04LLLRRR p w right
theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLR 8 hit with left | right
  · exact areaR04LLLRL p w left
  · exact areaR04LLLRR p w right
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 3 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right
theorem geometryR04LLRL : EfficientHigh.check ruleR04LLRL boxR04LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRL boxR04LLRL).symm.trans geometryR04LLRL) hit
theorem geometryR04LLRRL : EfficientHigh.check ruleR04LLRRL boxR04LLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRRL boxR04LLRRL).symm.trans geometryR04LLRRL) hit
theorem geometryR04LLRRRL : EfficientHigh.check ruleR04LLRRRL boxR04LLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRRRL boxR04LLRRRL).symm.trans geometryR04LLRRRL) hit
theorem geometryR04LLRRRRL : EfficientHigh.check ruleR04LLRRRRL boxR04LLRRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRRRRL boxR04LLRRRRL).symm.trans geometryR04LLRRRRL) hit
theorem geometryR04LLRRRRR : EfficientHigh.check ruleR04LLRRRRR boxR04LLRRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRRRRR boxR04LLRRRRR).symm.trans geometryR04LLRRRRR) hit
theorem areaR04LLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLRRRR 2 hit with left | right
  · exact areaR04LLRRRRL p w left
  · exact areaR04LLRRRRR p w right
theorem areaR04LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLRRR 0 hit with left | right
  · exact areaR04LLRRRL p w left
  · exact areaR04LLRRRR p w right
theorem areaR04LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLRR 8 hit with left | right
  · exact areaR04LLRRL p w left
  · exact areaR04LLRRR p w right
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLR 3 hit with left | right
  · exact areaR04LLRL p w left
  · exact areaR04LLRR p w right
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (910,1362,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0910B000
