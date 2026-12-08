import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0147B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def boxR00L : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def boxR00LL : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-23117422743655867),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def boxR00LLL : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-23797346941998687),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def boxR00LLLL : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,219301370312881648),(-24477271140341506,-23797346941998687),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def ruleR00LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 12, 1, 10]⟩,.terminal⟩] .done
def boxR00LLLR : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(219301370312881648,226375608064910089),(-24477271140341506,-23797346941998687),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def ruleR00LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 12, 1, 9, 3, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR00LLR : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,226375608064910089),(-23797346941998687,-23117422743655867),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def boxR00LLRL : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,219301370312881648),(-23797346941998687,-23117422743655867),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def ruleR00LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 12, 1, 10]⟩,.terminal⟩] .done
def boxR00LLRR : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(219301370312881648,226375608064910089),(-23797346941998687,-23117422743655867),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def ruleR00LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 12, 1, 9, 3, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR00LR : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,226375608064910089),(-23117422743655867,-21757574346970227),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def boxR00LRL : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,226375608064910089),(-23117422743655867,-22437498545313047),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def boxR00LRLL : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,219301370312881648),(-23117422743655867,-22437498545313047),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def ruleR00LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 12, 1, 10]⟩,.terminal⟩] .done
def boxR00LRLR : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(219301370312881648,226375608064910089),(-23117422743655867,-22437498545313047),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def ruleR00LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 6, 12, 1, 9, 3, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR00LRR : Box := [(70742377520284405,71921417145622478),(0,14148475504056880),(212227132560853208,226375608064910089),(-22437498545313047,-21757574346970227),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
def boxR00R : Box := [(71921417145622478,73100456770960552),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-21220078738642813,-16318180760227671),(-7243807254596701,-4305441243766195),(0,2719696793371278),(882234990875549,4550886702881946)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLLL,boxR00LLLL),(ruleR00LLLR,boxR00LLLR),(ruleR00LLRL,boxR00LLRL),(ruleR00LLRR,boxR00LLRR),(ruleR00LRLL,boxR00LRLL),(ruleR00LRLR,boxR00LRLR),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((147,508,1,0),boxR00)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 147 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 147 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLLL : EfficientHigh.check ruleR00LLLL boxR00LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLL boxR00LLLL).symm.trans geometryR00LLLL) hit
theorem geometryR00LLLR : EfficientHigh.check ruleR00LLLR boxR00LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLR boxR00LLLR).symm.trans geometryR00LLLR) hit
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLL 2 hit with left | right
  · exact areaR00LLLL p w left
  · exact areaR00LLLR p w right
theorem geometryR00LLRL : EfficientHigh.check ruleR00LLRL boxR00LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRL boxR00LLRL).symm.trans geometryR00LLRL) hit
theorem geometryR00LLRR : EfficientHigh.check ruleR00LLRR boxR00LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRR boxR00LLRR).symm.trans geometryR00LLRR) hit
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLR 2 hit with left | right
  · exact areaR00LLRL p w left
  · exact areaR00LLRR p w right
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LRLL : EfficientHigh.check ruleR00LRLL boxR00LRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLL boxR00LRLL).symm.trans geometryR00LRLL) hit
theorem geometryR00LRLR : EfficientHigh.check ruleR00LRLR boxR00LRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLR boxR00LRLR).symm.trans geometryR00LRLR) hit
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRL 2 hit with left | right
  · exact areaR00LRLL p w left
  · exact areaR00LRLR p w right
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (147,508,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
end FifthStrict.CloudMiddle.LateFirstP0147B000
