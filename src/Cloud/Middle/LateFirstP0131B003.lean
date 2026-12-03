import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0131B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(212227132560853208,215764251436867428),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨34902149922105856,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨13565751901183488,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6753981444570880,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨16835710770067712,[10, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(215764251436867428,217532810874874538),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨34902149922105856,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨13565751901183488,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6753981444570880,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨16835710770067712,[10, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(217532810874874538,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RLRL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(217532810874874538,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00RLRLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(217532810874874538,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RLRLL : FullHigh.Rule := .corner [⟨⟨19280063073598720,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨27062677921620992,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨3526443855015936,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨22188409187692288,[10, 11, 0, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR00RLRLL : EfficientHigh.check ruleR00RLRLL boxR00RLRLL = true := by decide +kernel

theorem areaR00RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLL boxR00RLRLL).symm.trans geometryR00RLRLL) hit

def boxR00RLRLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(217532810874874538,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00RLRLR : FullHigh.Rule := .corner [⟨⟨34902149922105856,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨13565751901183488,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6753981444570880,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨16835710770067712,[10, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLR : EfficientHigh.check ruleR00RLRLR boxR00RLRLR = true := by decide +kernel

theorem areaR00RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLR boxR00RLRLR).symm.trans geometryR00RLRLR) hit

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRL 7 hit with left | right
  · exact areaR00RLRLL p w left
  · exact areaR00RLRLR p w right

def boxR00RLRR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(217532810874874538,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨46787687120129280,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨10880131267779584,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨14389775650019072,[0, 2, 6, 12, 1, 7, 8, 10]⟩,.terminal⟩] .done

theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := by decide +kernel

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 5 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨34902149922105856,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨13565751901183488,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨6753981444570880,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨16835710770067712,[10, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (131,3153,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1732072166895707,0),(-16318180760227671,-10878787173485114),(-5095415132387462,-56393714245963),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 6, 1, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (131,3331,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-5832894343176159,-56393714245963),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 6, 1, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (131,3331,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-17849816082395596,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5854638442753044)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,215764251436867428),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-17849816082395596,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5854638442753044)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-17849816082395596,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5854638442753044)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-17849816082395596,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5854638442753044)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-17849816082395596,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5854638442753044)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-17849816082395596,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5080039843259619)]

def boxR03RRLL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-17849816082395596,-14364301627940355),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5080039843259619)]

def ruleR03RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLL : EfficientHigh.check ruleR03RRLL boxR03RRLL = true := by decide +kernel

theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLL boxR03RRLL).symm.trans geometryR03RRLL) hit

def boxR03RRLR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-14364301627940355,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(4305441243766194,5080039843259619)]

def ruleR03RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 6, 1, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RRLR : EfficientHigh.check ruleR03RRLR boxR03RRLR = true := by decide +kernel

theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLR boxR03RRLR).symm.trans geometryR03RRLR) hit

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 5 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-17849816082395596,-10878787173485114),(-6838391774988928,-2126007430621356),(-8159090380113836,-5439393586742557),(5080039843259619,5854638442753044)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (131,3340,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 3, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨42917684098305536,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨9516683448164352,[2, 1, 9, 3, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19623226491458048,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (131,3608,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR05LL : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR05LLLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR05LLLLL : Box := [(66026219018932111,68384298269608258),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def boxR05LLLLLL : Box := [(66026219018932111,68384298269608258),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def ruleR05LLLLLL : FullHigh.Rule := .corner [⟨⟨28678485618996992,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨25075425497049600,[2, 1, 9, 3, 10, 11, 0]⟩,.terminal⟩,⟨⟨5540573222222848,[2, 1, 9, 10, 11, 0]⟩,.terminal⟩,⟨⟨12763109699658496,[0, 2, 6, 1, 9, 8, 4]⟩,.terminal⟩] .done

theorem geometryR05LLLLLL : EfficientHigh.check ruleR05LLLLLL boxR05LLLLLL = true := by decide +kernel

theorem areaR05LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLLL boxR05LLLLLL).symm.trans geometryR05LLLLLL) hit

def boxR05LLLLLR : Box := [(66026219018932111,68384298269608258),(0,14148475504056880),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def ruleR05LLLLLR : FullHigh.Rule := .corner [⟨⟨42917684098305536,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨9516683448164352,[2, 1, 9, 3, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19623226491458048,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLLLR : EfficientHigh.check ruleR05LLLLLR boxR05LLLLLR = true := by decide +kernel

theorem areaR05LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLLR boxR05LLLLLR).symm.trans geometryR05LLLLLR) hit

theorem areaR05LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLLL 3 hit with left | right
  · exact areaR05LLLLLL p w left
  · exact areaR05LLLLLR p w right

def boxR05LLLLR : Box := [(68384298269608258,70742377520284405),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def ruleR05LLLLR : FullHigh.Rule := .corner [⟨⟨42917684098305536,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨9516683448164352,[2, 1, 9, 3, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19623226491458048,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLLR : EfficientHigh.check ruleR05LLLLR boxR05LLLLR = true := by decide +kernel

theorem areaR05LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLR boxR05LLLLR).symm.trans geometryR05LLLLR) hit

theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLL 0 hit with left | right
  · exact areaR05LLLLL p w left
  · exact areaR05LLLLR p w right

def boxR05LLLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def ruleR05LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 7, 10, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLR : EfficientHigh.check ruleR05LLLR boxR05LLLR = true := by decide +kernel

theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLR boxR05LLLR).symm.trans geometryR05LLLR) hit

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 5 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨42917684098305536,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨9516683448164352,[2, 1, 9, 3, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19623226491458048,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨42917684098305536,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨9516683448164352,[2, 1, 9, 3, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19623226491458048,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨42917684098305536,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨9516683448164352,[2, 1, 9, 3, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19623226491458048,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (131,3608,2,0) = some boxR05 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0131B003
