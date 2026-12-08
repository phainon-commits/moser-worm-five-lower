import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0651B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR00L : Box := [(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 3, 5, 4, 11]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done
def boxR00R : Box := [(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8225011909731464)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8225011909731464)]
def boxR01LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8225011909731464)]
def boxR01LLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8225011909731464)]
def boxR01LLLL : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(4305441243766194,8225011909731464)]
def boxR01LLLLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(4305441243766194,8225011909731464)]
def ruleR01LLLLL : FullHigh.Rule := .corner [⟨⟨42234886507102720,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29822707530825216,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR01LLLLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(4305441243766194,8225011909731464)]
def ruleR01LLLLR : FullHigh.Rule := .corner [⟨⟨37034821512171520,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨35022772525756416,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR01LLLR : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,8225011909731464)]
def boxR01LLLRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,8225011909731464)]
def ruleR01LLLRL : FullHigh.Rule := .corner [⟨⟨42234886507102720,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨29822707530825216,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR01LLLRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,8225011909731464)]
def ruleR01LLLRR : FullHigh.Rule := .corner [⟨⟨37034821512171520,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨35022772525756416,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-12238635570170754),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8225011909731464)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 10, 11]⟩,(.rotate 2 .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-12238635570170754,-10878787173485114),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8225011909731464)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨37034821512171520,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨35022772525756416,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8225011909731464)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨37034821512171520,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨35022772525756416,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3994402477373658,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR02L : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3994402477373658,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3994402477373658,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LLLLL,boxR01LLLLL),(ruleR01LLLLR,boxR01LLLLR),(ruleR01LLLRL,boxR01LLLRL),(ruleR01LLLRR,boxR01LLLRR),(ruleR01LLR,boxR01LLR),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((651,309,2,0),boxR00),((651,310,6,0),boxR01),((651,319,2,0),boxR02)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 651 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 651 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (651,309,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LLLLL : EfficientHigh.check ruleR01LLLLL boxR01LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLL boxR01LLLLL).symm.trans geometryR01LLLLL) hit
theorem geometryR01LLLLR : EfficientHigh.check ruleR01LLLLR boxR01LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLR boxR01LLLLR).symm.trans geometryR01LLLLR) hit
theorem areaR01LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLL 0 hit with left | right
  · exact areaR01LLLLL p w left
  · exact areaR01LLLLR p w right
theorem geometryR01LLLRL : EfficientHigh.check ruleR01LLLRL boxR01LLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLRL boxR01LLLRL).symm.trans geometryR01LLLRL) hit
theorem geometryR01LLLRR : EfficientHigh.check ruleR01LLLRR boxR01LLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLRR boxR01LLLRR).symm.trans geometryR01LLLRR) hit
theorem areaR01LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLR 0 hit with left | right
  · exact areaR01LLLRL p w left
  · exact areaR01LLLRR p w right
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLL 7 hit with left | right
  · exact areaR01LLLL p w left
  · exact areaR01LLLR p w right
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (651,310,6,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (651,319,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
end FifthStrict.CloudMiddle.LateFirstP0651B000
