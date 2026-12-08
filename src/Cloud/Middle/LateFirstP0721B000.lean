import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0721B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def boxR00LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 1 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)
def boxR00LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def boxR00LRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def boxR00LRLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR00LRLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def boxR00LRLRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,308613621932240706),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done
def boxR00LRLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done))) .done)
def boxR00LRR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 4 9 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def boxR00RL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def boxR00RLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def boxR00RLLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR00RLLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def boxR00RLLRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,308613621932240706),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done
def boxR00RLLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def boxR00RLLRRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def boxR00RLLRRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done
def boxR00RLLRRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def boxR00RLLRRLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)]
def boxR00RLLRRLRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)]
def ruleR00RLLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00RLLRRLRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-2152720621883098,0),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)]
def ruleR00RLLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 3, 4, 10]⟩,(.rotate 4 .terminal)⟩] .done
def boxR00RLLRRLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR00RLLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)
def boxR00RLLRRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00RLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 3, 4, 5, 10]⟩,(.cut 0 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done .done)
def boxR00RLR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 4 9 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR00RR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done))
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRLL,boxR00LRLL),(ruleR00LRLRL,boxR00LRLRL),(ruleR00LRLRR,boxR00LRLRR),(ruleR00LRR,boxR00LRR),(ruleR00RLLL,boxR00RLLL),(ruleR00RLLRL,boxR00RLLRL),(ruleR00RLLRRLL,boxR00RLLRRLL),(ruleR00RLLRRLRLL,boxR00RLLRRLRLL),(ruleR00RLLRRLRLR,boxR00RLLRRLRLR),(ruleR00RLLRRLRR,boxR00RLLRRLRR),(ruleR00RLLRRR,boxR00RLLRRR),(ruleR00RLR,boxR00RLR),(ruleR00RR,boxR00RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((721,550,2,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 721 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 721 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LRLL : EfficientHigh.check ruleR00LRLL boxR00LRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLL boxR00LRLL).symm.trans geometryR00LRLL) hit
theorem geometryR00LRLRL : EfficientHigh.check ruleR00LRLRL boxR00LRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRL boxR00LRLRL).symm.trans geometryR00LRLRL) hit
theorem geometryR00LRLRR : EfficientHigh.check ruleR00LRLRR boxR00LRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLRR boxR00LRLRR).symm.trans geometryR00LRLRR) hit
theorem areaR00LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRLR 1 hit with left | right
  · exact areaR00LRLRL p w left
  · exact areaR00LRLRR p w right
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRL 2 hit with left | right
  · exact areaR00LRLL p w left
  · exact areaR00LRLR p w right
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 0 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLLL : EfficientHigh.check ruleR00RLLL boxR00RLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLL boxR00RLLL).symm.trans geometryR00RLLL) hit
theorem geometryR00RLLRL : EfficientHigh.check ruleR00RLLRL boxR00RLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLRL boxR00RLLRL).symm.trans geometryR00RLLRL) hit
theorem geometryR00RLLRRLL : EfficientHigh.check ruleR00RLLRRLL boxR00RLLRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR00RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLRRLL boxR00RLLRRLL).symm.trans geometryR00RLLRRLL) hit
theorem geometryR00RLLRRLRLL : EfficientHigh.check ruleR00RLLRRLRLL boxR00RLLRRLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR00RLLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLRRLRLL boxR00RLLRRLRLL).symm.trans geometryR00RLLRRLRLL) hit
theorem geometryR00RLLRRLRLR : EfficientHigh.check ruleR00RLLRRLRLR boxR00RLLRRLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR00RLLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLRRLRLR boxR00RLLRRLRLR).symm.trans geometryR00RLLRRLRLR) hit
theorem areaR00RLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLLRRLRL 4 hit with left | right
  · exact areaR00RLLRRLRLL p w left
  · exact areaR00RLLRRLRLR p w right
theorem geometryR00RLLRRLRR : EfficientHigh.check ruleR00RLLRRLRR boxR00RLLRRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR00RLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLRRLRR boxR00RLLRRLRR).symm.trans geometryR00RLLRRLRR) hit
theorem areaR00RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLLRRLR 7 hit with left | right
  · exact areaR00RLLRRLRL p w left
  · exact areaR00RLLRRLRR p w right
theorem areaR00RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLLRRL 5 hit with left | right
  · exact areaR00RLLRRLL p w left
  · exact areaR00RLLRRLR p w right
theorem geometryR00RLLRRR : EfficientHigh.check ruleR00RLLRRR boxR00RLLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR00RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLRRR boxR00RLLRRR).symm.trans geometryR00RLLRRR) hit
theorem areaR00RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLLRR 3 hit with left | right
  · exact areaR00RLLRRL p w left
  · exact areaR00RLLRRR p w right
theorem areaR00RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLLR 1 hit with left | right
  · exact areaR00RLLRL p w left
  · exact areaR00RLLRR p w right
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLL 2 hit with left | right
  · exact areaR00RLLL p w left
  · exact areaR00RLLR p w right
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 0 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (721,550,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
end FifthStrict.CloudMiddle.LateFirstP0721B000
