import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0848B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-7764213683922080,-6458161865649292),(-3739583090885509,-3399620991714099),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-4029547127713776,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (848,3966,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(339563412097365133,341331971535372243),(10611356628042660,14148475504056880),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨39301480934688512,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12879445748727552,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨19876667354511872,[4, 0, 9, 2, 7, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (848,3980,26,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR02L : Box := [(70742377520284405,71921417145622478),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨1650469823625984,[6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨7204438756578816,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨42744653750743552,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨20458031706979584,[6, 2, 1, 11, 5, 0]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(70742377520284405,71921417145622478),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨2409921660970496,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4600465749848064,[6, 2, 7, 1, 3, 8, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30073211237233920,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5283069469798912,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9849259881464064,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17243616571322624,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2598049467289856,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (848,4018,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨21274025952069376,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨15315062427705088,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨35468505658153472,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (848,4028,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-510448790405277)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-4759469388399738),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-510448790405277)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨39310904762737408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32746689275190528,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-510448790405277)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-510448790405277)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4419507289228328),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-510448790405277)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨39310904762737408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32746689275190528,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-510448790405277)]

def boxR04RLRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2407945017085736)]

def boxR04RLRLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2407945017085736)]

def ruleR04RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04RLRLL : EfficientHigh.check ruleR04RLRLL boxR04RLRLL = true := by decide +kernel

theorem areaR04RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLL boxR04RLRLL).symm.trans geometryR04RLRLL) hit

def boxR04RLRLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2407945017085736)]

def ruleR04RLRLR : FullHigh.Rule := .corner [⟨⟨39310904762737408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32746689275190528,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLR : EfficientHigh.check ruleR04RLRLR boxR04RLRLR = true := by decide +kernel

theorem areaR04RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLR boxR04RLRLR).symm.trans geometryR04RLRLR) hit

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRL 6 hit with left | right
  · exact areaR04RLRLL p w left
  · exact areaR04RLRLR p w right

def boxR04RLRR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2407945017085736,-510448790405277)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 8 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(679924198342819,1359848396685639),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-510448790405277)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨39310904762737408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32746689275190528,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (848,4029,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-810224234273746)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-4759469388399738),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-810224234273746)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨39310904762737408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32746689275190528,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-810224234273746)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-810224234273746)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4419507289228328),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-810224234273746)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨39310904762737408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32746689275190528,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-810224234273746)]

def boxR05RLRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2557832739019971)]

def ruleR05RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RLRL : EfficientHigh.check ruleR05RLRL boxR05RLRL = true := by decide +kernel

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRL boxR05RLRL).symm.trans geometryR05RLRL) hit

def boxR05RLRR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2557832739019971,-810224234273746)]

def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := by decide +kernel

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 8 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(679924198342819,1359848396685639),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-810224234273746)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨39310904762737408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32746689275190528,[6, 2, 1, 4, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (848,4029,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(339563412097365133,341331971535372243),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(61310060517579817,66026219018932111),(341331971535372243,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨58718314050113536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11687108549539840,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1652171438274560,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (848,4030,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-38631517315613)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(339563412097365133,341331971535372243),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-38631517315613)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(339563412097365133,341331971535372243),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-38631517315613)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨58718314050113536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11687108549539840,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1652171438274560,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,341331971535372243),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-38631517315613)]

def boxR07LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,340447691816368688),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-38631517315613)]

def boxR07LRLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,340447691816368688),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2172036380540904)]

def ruleR07LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LRLL : EfficientHigh.check ruleR07LRLL boxR07LRLL = true := by decide +kernel

theorem areaR07LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLL boxR07LRLL).symm.trans geometryR07LRLL) hit

def boxR07LRLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,340447691816368688),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2172036380540904,-38631517315613)]

def ruleR07LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LRLR : EfficientHigh.check ruleR07LRLR boxR07LRLR = true := by decide +kernel

theorem areaR07LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLR boxR07LRLR).symm.trans geometryR07LRLR) hit

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRL 8 hit with left | right
  · exact areaR07LRLL p w left
  · exact areaR07LRLR p w right

def boxR07LRR : Box := [(63668139768255964,66026219018932111),(340447691816368688,341331971535372243),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-38631517315613)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨58718314050113536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11687108549539840,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1652171438274560,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(341331971535372243,343100530973379353),(14148475504056880,21222713256085320),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-38631517315613)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨58718314050113536,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11687108549539840,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1652171438274560,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (848,4030,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-320033715856291)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(339563412097365133,341331971535372243),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-320033715856291)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(339563412097365133,341331971535372243),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-320033715856291)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨58938523137756928,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11233572119055104,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨1885498781115904,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,341331971535372243),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-320033715856291)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(341331971535372243,343100530973379353),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-320033715856291)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨58938523137756928,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11233572119055104,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨1885498781115904,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (848,4031,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR09L : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1076360310941549,0)]

def boxR09LL : Box := [(66026219018932111,66615738831601147),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1076360310941549,0)]

def boxR09LLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-6189071787913905),(0,679924198342819),(-1076360310941549,0)]

def boxR09LLLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-6189071787913905),(0,679924198342819),(-1076360310941549,0)]

def boxR09LLLLL : Box := [(66026219018932111,66615738831601147),(339563412097365133,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-6189071787913905),(0,339962099171409),(-1076360310941549,0)]

def ruleR09LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LLLLL : EfficientHigh.check ruleR09LLLLL boxR09LLLLL = true := by decide +kernel

theorem areaR09LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLL boxR09LLLLL).symm.trans geometryR09LLLLL) hit

def boxR09LLLLR : Box := [(66026219018932111,66615738831601147),(339563412097365133,341331971535372243),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-6189071787913905),(339962099171409,679924198342819),(-1076360310941549,0)]

def ruleR09LLLLR : FullHigh.Rule := .corner [⟨⟨24861155031666176,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20480435954986496,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11886389256887552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8686505457774080,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6143108336613632,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR09LLLLR : EfficientHigh.check ruleR09LLLLR boxR09LLLLR = true := by decide +kernel

theorem areaR09LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLLR boxR09LLLLR).symm.trans geometryR09LLLLR) hit

theorem areaR09LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLLL 7 hit with left | right
  · exact areaR09LLLLL p w left
  · exact areaR09LLLLR p w right

def boxR09LLLR : Box := [(66026219018932111,66615738831601147),(341331971535372243,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-6189071787913905),(0,679924198342819),(-1076360310941549,0)]

def ruleR09LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR09LLLR : EfficientHigh.check ruleR09LLLR boxR09LLLR = true := by decide +kernel

theorem areaR09LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLLR boxR09LLLR).symm.trans geometryR09LLLR) hit

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLL 1 hit with left | right
  · exact areaR09LLLL p w left
  · exact areaR09LLLR p w right

def boxR09LLR : Box := [(66026219018932111,66615738831601147),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6189071787913905,-5919981710178518),(0,679924198342819),(-1076360310941549,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66615738831601147,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,679924198342819),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨24861155031666176,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20480435954986496,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11886389256887552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8686505457774080,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6143108336613632,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(679924198342819,1359848396685639),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨24861155031666176,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20480435954986496,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11886389256887552,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8686505457774080,[7, 1, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6143108336613632,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (848,4055,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(0,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLLLL : Box := [(70742377520284405,71331897332953441),(346637649849393573,350174768725407793),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLLLLL : Box := [(70742377520284405,71331897332953441),(346637649849393573,350174768725407793),(0,3537118876014220),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10LLLLLL : EfficientHigh.check ruleR10LLLLLL boxR10LLLLLL = true := by decide +kernel

theorem areaR10LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLLLL boxR10LLLLLL).symm.trans geometryR10LLLLLL) hit

def boxR10LLLLLR : Box := [(70742377520284405,71331897332953441),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LLLLLR : EfficientHigh.check ruleR10LLLLLR boxR10LLLLLR = true := by decide +kernel

theorem areaR10LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLLLR boxR10LLLLLR).symm.trans geometryR10LLLLLR) hit

theorem areaR10LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLLLL 2 hit with left | right
  · exact areaR10LLLLLL p w left
  · exact areaR10LLLLLR p w right

def boxR10LLLLR : Box := [(71331897332953441,71921417145622478),(346637649849393573,350174768725407793),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LLLLR : EfficientHigh.check ruleR10LLLLR boxR10LLLLR = true := by decide +kernel

theorem areaR10LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLLR boxR10LLLLR).symm.trans geometryR10LLLLR) hit

theorem areaR10LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLLL 0 hit with left | right
  · exact areaR10LLLLL p w left
  · exact areaR10LLLLR p w right

def boxR10LLLR : Box := [(70742377520284405,71921417145622478),(350174768725407793,353711887601422013),(0,7074237752028440),(1359848396685639,1699810495857048),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10LLLR : EfficientHigh.check ruleR10LLLR boxR10LLLR = true := by decide +kernel

theorem areaR10LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLR boxR10LLLR).symm.trans geometryR10LLLR) hit

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLL 1 hit with left | right
  · exact areaR10LLLL p w left
  · exact areaR10LLLR p w right

def boxR10LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(0,7074237752028440),(1699810495857048,2039772595028458),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(1359848396685639,2039772595028458),(-3498171010560034,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (848,4231,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2504590823937227,0),(-5923999641622072,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2504590823937227,0),(-5923999641622072,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(0,3537118876014220),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2504590823937227,0),(-5923999641622072,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2504590823937227,0),(-5923999641622072,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2504590823937227,0),(-5923999641622072,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (848,4253,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,-1359848396685640),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit

def boxR12LRR : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRRL : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR12LRRL : EfficientHigh.check ruleR12LRRL boxR12LRRL = true := by decide +kernel

theorem areaR12LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRL boxR12LRRL).symm.trans geometryR12LRRL) hit

def boxR12LRRR : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LRRR : EfficientHigh.check ruleR12LRRR boxR12LRRR = true := by decide +kernel

theorem areaR12LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRR boxR12LRRR).symm.trans geometryR12LRRR) hit

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRR 7 hit with left | right
  · exact areaR12LRRL p w left
  · exact areaR12LRRR p w right

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RRL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,-1359848396685640),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RRRL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RRRLL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,2889677842956982),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RRRLLL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,2889677842956982),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RRRLLL : EfficientHigh.check ruleR12RRRLLL boxR12RRRLLL = true := by decide +kernel

theorem areaR12RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLLL boxR12RRRLLL).symm.trans geometryR12RRRLLL) hit

def boxR12RRRLLR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,2889677842956982),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR12RRRLLR : EfficientHigh.check ruleR12RRRLLR boxR12RRRLLR = true := by decide +kernel

theorem areaR12RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLLR boxR12RRRLLR).symm.trans geometryR12RRRLLR) hit

theorem areaR12RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLL 8 hit with left | right
  · exact areaR12RRRLLL p w left
  · exact areaR12RRRLLR p w right

def boxR12RRRLR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2889677842956982,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RRRLRL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2889677842956982,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR12RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RRRLRL : EfficientHigh.check ruleR12RRRLRL boxR12RRRLRL = true := by decide +kernel

theorem areaR12RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRL boxR12RRRLRL).symm.trans geometryR12RRRLRL) hit

def boxR12RRRLRR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2889677842956982,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR12RRRLRR : EfficientHigh.check ruleR12RRRLRR boxR12RRRLRR = true := by decide +kernel

theorem areaR12RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRR boxR12RRRLRR).symm.trans geometryR12RRRLRR) hit

theorem areaR12RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLR 8 hit with left | right
  · exact areaR12RRRLRL p w left
  · exact areaR12RRRLRR p w right

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRL 3 hit with left | right
  · exact areaR12RRRLL p w left
  · exact areaR12RRRLR p w right

def boxR12RRRR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6113897342645866,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 7 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (848,4253,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6118055065821855,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,66615738831601147),(343100530973379353,346637649849393573),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6118055065821855,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,66615738831601147),(343100530973379353,346637649849393573),(0,3537118876014220),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6118055065821855,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(66026219018932111,66615738831601147),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6118055065821855,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6118055065821855,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6118055065821855,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(3059658892542687,3399620991714097),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6118055065821855,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (848,4253,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,66615738831601147),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LL : Box := [(66026219018932111,66615738831601147),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(66026219018932111,66615738831601147),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LRL : Box := [(66026219018932111,66615738831601147),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,-1359848396685640),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit

def boxR14LRR : Box := [(66026219018932111,66615738831601147),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,-1359848396685640),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(66615738831601147,67205258644270184),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-6244830314468423,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (848,4253,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨16240804393770496,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨41581481806513408,[2, 1, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨8861987533564160,[3, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5373320304079872,[3, 4, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (848,4256,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0848B004
