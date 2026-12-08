import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0243B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,-591761461821437),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-5381801554707744),(0,10878787173485113),(-8610882487532389,-591761461821437),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-591761461821437),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 12, 9, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(81353734148327062,82238013867330617),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR01R : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]
def boxR01RL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-10225422953944712),(0,5439393586742556),(0,4305441243766194)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10]⟩,.terminal⟩] .done
def boxR01RLR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLRL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLRLL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLRLLL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,2719696793371278),(0,4305441243766194)]
def boxR01RLRLLLL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,2719696793371278),(0,4305441243766194)]
def boxR01RLRLLLLL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,2719696793371278),(0,2152720621883097)]
def ruleR01RLRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done
def boxR01RLRLLLLR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR01RLRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done
def boxR01RLRLLLR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,2719696793371278),(0,4305441243766194)]
def ruleR01RLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 10]⟩,.terminal⟩] .done
def boxR01RLRLLR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR01RLRLLRL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR01RLRLLRLL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(0,2152720621883097)]
def ruleR01RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 12, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR01RLRLLRLR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]
def ruleR01RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done
def boxR01RLRLLRR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR01RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 10]⟩,.terminal⟩] .done
def boxR01RLRLR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLRLRL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(0,2719696793371278),(0,4305441243766194)]
def boxR01RLRLRLL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(0,2719696793371278),(0,4305441243766194)]
def ruleR01RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RLRLRLR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(0,2719696793371278),(0,4305441243766194)]
def ruleR01RLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 10]⟩,.terminal⟩] .done
def boxR01RLRLRR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(0,4305441243766194)]
def boxR01RLRLRRL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR01RLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 10]⟩,.terminal⟩] .done
def boxR01RLRLRRR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR01RLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 1, 9, 3, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01RLRR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLRRL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10225422953944712,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]
def ruleR01RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)
def boxR01RLRRR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLRRRL : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(0,2719696793371278),(0,4305441243766194)]
def ruleR01RLRRRL : FullHigh.Rule := .corner [⟨⟨61880980189545728,[0, 2, 1, 3, 10]⟩,.terminal⟩,⟨⟨10176613848382208,[0, 5, 1, 3, 10]⟩,.terminal⟩] (.branch (2,1) .done .done)
def boxR01RLRRRR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR01RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 3, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (0,3) (.branch (2,0) .done .done) .done) .done))
def boxR01RR : Box := [(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(0,4305441243766194)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RLRLLLLL,boxR01RLRLLLLL),(ruleR01RLRLLLLR,boxR01RLRLLLLR),(ruleR01RLRLLLR,boxR01RLRLLLR),(ruleR01RLRLLRLL,boxR01RLRLLRLL),(ruleR01RLRLLRLR,boxR01RLRLLRLR),(ruleR01RLRLLRR,boxR01RLRLLRR),(ruleR01RLRLRLL,boxR01RLRLRLL),(ruleR01RLRLRLR,boxR01RLRLRLR),(ruleR01RLRLRRL,boxR01RLRLRRL),(ruleR01RLRLRRR,boxR01RLRLRRR),(ruleR01RLRRL,boxR01RLRRL),(ruleR01RLRRRL,boxR01RLRRRL),(ruleR01RLRRRR,boxR01RLRRRR),(ruleR01RR,boxR01RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((243,103,2,0),boxR00),((243,192,3,0),boxR01)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 243 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 243 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (243,103,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit
theorem geometryR01RLRLLLLL : EfficientHigh.check ruleR01RLRLLLLL boxR01RLRLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RLRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLLLL boxR01RLRLLLLL).symm.trans geometryR01RLRLLLLL) hit
theorem geometryR01RLRLLLLR : EfficientHigh.check ruleR01RLRLLLLR boxR01RLRLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLLLR boxR01RLRLLLLR).symm.trans geometryR01RLRLLLLR) hit
theorem areaR01RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLLLL 8 hit with left | right
  · exact areaR01RLRLLLLL p w left
  · exact areaR01RLRLLLLR p w right
theorem geometryR01RLRLLLR : EfficientHigh.check ruleR01RLRLLLR boxR01RLRLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLLR boxR01RLRLLLR).symm.trans geometryR01RLRLLLR) hit
theorem areaR01RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLLL 4 hit with left | right
  · exact areaR01RLRLLLL p w left
  · exact areaR01RLRLLLR p w right
theorem geometryR01RLRLLRLL : EfficientHigh.check ruleR01RLRLLRLL boxR01RLRLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLRLL boxR01RLRLLRLL).symm.trans geometryR01RLRLLRLL) hit
theorem geometryR01RLRLLRLR : EfficientHigh.check ruleR01RLRLLRLR boxR01RLRLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLRLR boxR01RLRLLRLR).symm.trans geometryR01RLRLLRLR) hit
theorem areaR01RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLLRL 8 hit with left | right
  · exact areaR01RLRLLRLL p w left
  · exact areaR01RLRLLRLR p w right
theorem geometryR01RLRLLRR : EfficientHigh.check ruleR01RLRLLRR boxR01RLRLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLRR boxR01RLRLLRR).symm.trans geometryR01RLRLLRR) hit
theorem areaR01RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLLR 4 hit with left | right
  · exact areaR01RLRLLRL p w left
  · exact areaR01RLRLLRR p w right
theorem areaR01RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLL 7 hit with left | right
  · exact areaR01RLRLLL p w left
  · exact areaR01RLRLLR p w right
theorem geometryR01RLRLRLL : EfficientHigh.check ruleR01RLRLRLL boxR01RLRLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLRLL boxR01RLRLRLL).symm.trans geometryR01RLRLRLL) hit
theorem geometryR01RLRLRLR : EfficientHigh.check ruleR01RLRLRLR boxR01RLRLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR01RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLRLR boxR01RLRLRLR).symm.trans geometryR01RLRLRLR) hit
theorem areaR01RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLRL 4 hit with left | right
  · exact areaR01RLRLRLL p w left
  · exact areaR01RLRLRLR p w right
theorem geometryR01RLRLRRL : EfficientHigh.check ruleR01RLRLRRL boxR01RLRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR01RLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLRRL boxR01RLRLRRL).symm.trans geometryR01RLRLRRL) hit
theorem geometryR01RLRLRRR : EfficientHigh.check ruleR01RLRLRRR boxR01RLRLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR01RLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLRRR boxR01RLRLRRR).symm.trans geometryR01RLRLRRR) hit
theorem areaR01RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLRR 4 hit with left | right
  · exact areaR01RLRLRRL p w left
  · exact areaR01RLRLRRR p w right
theorem areaR01RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLR 7 hit with left | right
  · exact areaR01RLRLRL p w left
  · exact areaR01RLRLRR p w right
theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRL 5 hit with left | right
  · exact areaR01RLRLL p w left
  · exact areaR01RLRLR p w right
theorem geometryR01RLRRL : EfficientHigh.check ruleR01RLRRL boxR01RLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR01RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRL boxR01RLRRL).symm.trans geometryR01RLRRL) hit
theorem geometryR01RLRRRL : EfficientHigh.check ruleR01RLRRRL boxR01RLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR01RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRRL boxR01RLRRRL).symm.trans geometryR01RLRRRL) hit
theorem geometryR01RLRRRR : EfficientHigh.check ruleR01RLRRRR boxR01RLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR01RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRRR boxR01RLRRRR).symm.trans geometryR01RLRRRR) hit
theorem areaR01RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRRR 7 hit with left | right
  · exact areaR01RLRRRL p w left
  · exact areaR01RLRRRR p w right
theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRR 5 hit with left | right
  · exact areaR01RLRRL p w left
  · exact areaR01RLRRR p w right
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 3 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (243,192,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
end FifthStrict.CloudMiddle.LateFirstP0243B000
