import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0371B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,538180155470774)]
def boxR00L : Box := [(68384298269608258,69563337894946331),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,538180155470774)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR00R : Box := [(69563337894946331,70742377520284405),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(0,538180155470774)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(68384298269608258,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-5814570097012312),(0,5439393586742556),(0,538180155470774)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-10123769864883526,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def boxR03 : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]
def boxR03L : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(0,1076360310941548)]
def boxR03LL : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(0,538180155470774)]
def boxR03LLL : Box := [(66026219018932111,68384298269608258),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(0,538180155470774)]
def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨52385476990092800,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18336221719318272,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1335895328516864,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done
def boxR03LLR : Box := [(68384298269608258,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(0,538180155470774)]
def boxR03LLRL : Box := [(68384298269608258,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(0,538180155470774)]
def ruleR03LLRL : FullHigh.Rule := .corner [⟨⟨52385476990092800,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18336221719318272,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1335895328516864,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done
def boxR03LLRR : Box := [(68384298269608258,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(0,538180155470774)]
def ruleR03LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(538180155470774,1076360310941548)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨52385476990092800,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18336221719318272,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1335895328516864,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done
def boxR03R : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12676193240319069,-8610882487532389),(0,5439393586742556),(1076360310941548,2152720621883097)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨52385476990092800,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨18336221719318272,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1335895328516864,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done
def boxR04 : Box := [(68384298269608258,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-7552846422754685,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 5, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR05 : Box := [(68384298269608258,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5988601436404896,-4305441243766195),(8159090380113834,10878787173485113),(-8027658409452565,-6518767346266771),(5439393586742556,6799241983428195),(0,538180155470774)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩] .done
def boxR06 : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(5305678314021330,7074237752028440),(8159090380113834,10878787173485113),(-8100669325459615,-4305441243766195),(2719696793371278,5439393586742556),(-11512769341381194,-8610882487532389),(5439393586742556,6119317785085375),(0,1076360310941548)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal (.cut 0 5 true (.side 6 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)))⟩] .done
def boxR07 : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6795926073094556,-4305441243766195),(0,5439393586742556),(-8610882487532389,-5258581627751005),(5439393586742556,6799241983428195),(0,2152720621883097)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(73100456770960552,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8409882872995172,-4305441243766195),(10878787173485113,16318180760227669),(-11799285467370743,-8610882487532389),(8159090380113834,8839014578456653),(0,1076360310941548)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR09L : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,9518938776799473),(0,1076360310941548)]
def boxR09LL : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,9518938776799473),(0,1076360310941548)]
def ruleR09LL : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done
def boxR09LR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,9518938776799473),(0,1076360310941548)]
def boxR09LRL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,8839014578456653),(0,1076360310941548)]
def boxR09LRLL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,8839014578456653),(0,1076360310941548)]
def ruleR09LRLL : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done
def boxR09LRLR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,8839014578456653),(0,1076360310941548)]
def ruleR09LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 11, 4, 12]⟩,(.cut 1 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR09LRR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8839014578456653,9518938776799473),(0,1076360310941548)]
def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done
def boxR09R : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8468795720728701,-4305441243766195),(16318180760227669,21757574346970226),(-12846747800799321,-8610882487532389),(8159090380113834,9518938776799473),(1076360310941548,2152720621883097)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03LLL,boxR03LLL),(ruleR03LLRL,boxR03LLRL),(ruleR03LLRR,boxR03LLRR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09LL,boxR09LL),(ruleR09LRLL,boxR09LRLL),(ruleR09LRLR,boxR09LRLR),(ruleR09LRR,boxR09LRR),(ruleR09R,boxR09R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((371,72,0,0),boxR00),((371,311,0,0),boxR01),((371,313,4,0),boxR02),((371,313,6,0),boxR03),((371,417,1,0),boxR04),((371,508,0,0),boxR05),((371,542,0,0),boxR06),((371,542,2,0),boxR07),((371,1011,0,0),boxR08),((371,1011,3,0),boxR09)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 371 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 371 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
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
theorem source_R00 : stationaryView.lookup (371,72,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (371,311,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (371,313,4,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit
theorem geometryR03LLRL : EfficientHigh.check ruleR03LLRL boxR03LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRL boxR03LLRL).symm.trans geometryR03LLRL) hit
theorem geometryR03LLRR : EfficientHigh.check ruleR03LLRR boxR03LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRR boxR03LLRR).symm.trans geometryR03LLRR) hit
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLR 3 hit with left | right
  · exact areaR03LLRL p w left
  · exact areaR03LLRR p w right
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (371,313,6,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (371,417,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (371,508,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (371,542,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (371,542,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (371,1011,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit
theorem geometryR09LRLL : EfficientHigh.check ruleR09LRLL boxR09LRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLL boxR09LRLL).symm.trans geometryR09LRLL) hit
theorem geometryR09LRLR : EfficientHigh.check ruleR09LRLR boxR09LRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLR boxR09LRLR).symm.trans geometryR09LRLR) hit
theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 3 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right
theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit
theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (371,1011,3,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
end FifthStrict.CloudMiddle.LateFirstP0371B000
