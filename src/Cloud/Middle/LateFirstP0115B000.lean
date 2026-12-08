import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0115B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16566189307963350,21757574346970226),(-11152069201753657,-8610882487532389),(16318180760227669,21403631047935627),(-12916323731298583,-10763603109415486),(0,5439393586742556),(0,2985994639337696)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨24960585827216384,[0, 5, 1, 7]⟩,.terminal⟩,⟨⟨6685081166098944,[0, 2, 5, 11, 12]⟩,.terminal⟩,⟨⟨20546489711251712,[0, 2, 5, 3, 12]⟩,.terminal⟩,⟨⟨19865437333360896,[0, 2, 5, 3, 11]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-1822632709930693),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-1822632709930693),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-1822632709930693),(0,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)]
def boxR01RL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-1822632709930693),(0,2719696793371278),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)]
def boxR01RLL : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-1822632709930693),(0,2719696793371278),(-6996342021120067,-6458161865649292),(0,2719696793371278),(0,2152720621883097)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done))
def boxR01RLR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-1822632709930693),(0,2719696793371278),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(0,2152720621883097)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-1822632709930693),(2719696793371278,5439393586742556),(-6996342021120067,-6458161865649292),(0,5439393586742556),(0,2152720621883097)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (0,3) .done .done)
def boxR02 : Box := [(71921417145622478,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,16998104958570488),(-4305441243766195,-3767261088295421),(5655974935414535,8159090380113834),(-8610882487532389,-7672596776558496),(2719696793371278,5439393586742556),(0,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03 : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6206038829294045,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6734094892802490),(5439393586742556,6799241983428195),(0,538180155470774)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6424193195243871),(5439393586742556,6799241983428195),(0,2152720621883097)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,2152720621883097)]
def boxR05L : Box := [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,1076360310941548)]
def boxR05LL : Box := [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,538180155470774)]
def boxR05LLL : Box := [(66026219018932111,68384298269608258),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,538180155470774)]
def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨70542752018110208,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1514842019817728,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR05LLR : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,538180155470774)]
def boxR05LLRL : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,538180155470774)]
def ruleR05LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR05LLRR : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,538180155470774)]
def boxR05LLRRL : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,269090077735387)]
def boxR05LLRRLL : Box := [(68384298269608258,69563337894946331),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,269090077735387)]
def ruleR05LLRRLL : FullHigh.Rule := .corner [⟨⟨70542752018110208,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1514842019817728,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR05LLRRLR : Box := [(69563337894946331,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,269090077735387)]
def boxR05LLRRLRL : Box := [(69563337894946331,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,269090077735387)]
def ruleR05LLRRLRL : FullHigh.Rule := .corner [⟨⟨70542752018110208,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1514842019817728,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR05LLRRLRR : Box := [(69563337894946331,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(0,269090077735387)]
def ruleR05LLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR05LLRRR : Box := [(68384298269608258,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(269090077735387,538180155470774)]
def ruleR05LLRRR : FullHigh.Rule := .corner [⟨⟨70542752018110208,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1514842019817728,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR05LR : Box := [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(538180155470774,1076360310941548)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨70542752018110208,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1514842019817728,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4905526798850892),(5439393586742556,6799241983428195),(1076360310941548,2152720621883097)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨70542752018110208,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1514842019817728,[0, 2, 3, 4]⟩,.terminal⟩] .done
def boxR06 : Box := [(71921417145622478,73100456770960552),(91965090776369723,95502209652383943),(9727076909039105,10611356628042660),(19037877553598947,20397725950284586),(-5381801554707744,-4305441243766195),(10878787173485113,12238635570170752),(-10011456575360369,-8610882487532389),(6799241983428195,7479166181771014),(0,269090077735387)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 3, 7, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05LLL,boxR05LLL),(ruleR05LLRL,boxR05LLRL),(ruleR05LLRRLL,boxR05LLRRLL),(ruleR05LLRRLRL,boxR05LLRRLRL),(ruleR05LLRRLRR,boxR05LLRRLRR),(ruleR05LLRRR,boxR05LLRRR),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R),(ruleR06,boxR06)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((115,62,3,0),boxR00),((115,96,0,0),boxR01),((115,395,0,0),boxR02),((115,471,0,0),boxR03),((115,471,1,0),boxR04),((115,472,9,0),boxR05),((115,652,0,0),boxR06)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 115 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 115 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (115,62,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (115,96,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (115,395,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (115,471,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (115,471,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit
theorem geometryR05LLRL : EfficientHigh.check ruleR05LLRL boxR05LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRL boxR05LLRL).symm.trans geometryR05LLRL) hit
theorem geometryR05LLRRLL : EfficientHigh.check ruleR05LLRRLL boxR05LLRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLL boxR05LLRRLL).symm.trans geometryR05LLRRLL) hit
theorem geometryR05LLRRLRL : EfficientHigh.check ruleR05LLRRLRL boxR05LLRRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05LLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLRL boxR05LLRRLRL).symm.trans geometryR05LLRRLRL) hit
theorem geometryR05LLRRLRR : EfficientHigh.check ruleR05LLRRLRR boxR05LLRRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05LLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLRR boxR05LLRRLRR).symm.trans geometryR05LLRRLRR) hit
theorem areaR05LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRLR 4 hit with left | right
  · exact areaR05LLRRLRL p w left
  · exact areaR05LLRRLRR p w right
theorem areaR05LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRL 0 hit with left | right
  · exact areaR05LLRRLL p w left
  · exact areaR05LLRRLR p w right
theorem geometryR05LLRRR : EfficientHigh.check ruleR05LLRRR boxR05LLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRR boxR05LLRRR).symm.trans geometryR05LLRRR) hit
theorem areaR05LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRR 8 hit with left | right
  · exact areaR05LLRRL p w left
  · exact areaR05LLRRR p w right
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLR 5 hit with left | right
  · exact areaR05LLRL p w left
  · exact areaR05LLRR p w right
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (115,472,9,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (115,652,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
end FifthStrict.CloudMiddle.LateFirstP0115B000
