import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0081B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7329143622063938,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7329143622063938,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7329143622063938,-4305441243766195),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7329143622063938,-4305441243766195),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7329143622063938,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7329143622063938,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7329143622063938,-4305441243766195),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (81,29,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (81,29,10,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-4886915042886837,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4255796443777824,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 3, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (81,38,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(9518938776799473,10878787173485113),(-5044499236440262,-4305441243766195),(-2719696793371279,-2039772595028460),(-6996342021120067,-6458161865649292),(0,2019476042443804),(-3741561026805853,-2152720621883098)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 1, 3, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (81,38,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,61899580330248853),(83122293586334172,84890853024341283),(0,3537118876014220),(8159090380113834,9518938776799473),(-5453451302763416,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (81,55,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,62489100142917890),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,61899580330248853),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(61899580330248853,62489100142917890),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨29597724565922816,[0, 8, 5, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4470900018127616,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨18885545914327552,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨19103423539549952,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(62489100142917890,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨29597724565922816,[0, 8, 5, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4470900018127616,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨18885545914327552,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨19103423539549952,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (81,55,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6903322872976505,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (81,68,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8392122117216703,-4305441243766195),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(83122293586334172,84006573305337727),(0,3537118876014220),(10878787173485113,13598483966856391),(-8392122117216703,-4305441243766195),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨17227250474339072,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8826064090596608,[10, 1, 11, 7, 12, 0, 8, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18124812769945856,[7, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27879466703046400,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8392122117216703,-4305441243766195),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR07RL : Box := [(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(0,1768559438007110),(10878787173485113,13598483966856391),(-8392122117216703,-4305441243766195),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def boxR07RLL : Box := [(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(0,884279719003555),(10878787173485113,13598483966856391),(-8392122117216703,-4305441243766195),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done))

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(884279719003555,1768559438007110),(10878787173485113,13598483966856391),(-8392122117216703,-4305441243766195),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨17227250474339072,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8826064090596608,[10, 1, 11, 7, 12, 0, 8, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18124812769945856,[7, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27879466703046400,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,66026219018932111),(84006573305337727,84890853024341283),(1768559438007110,3537118876014220),(10878787173485113,13598483966856391),(-8392122117216703,-4305441243766195),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨17227250474339072,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8826064090596608,[10, 1, 11, 7, 12, 0, 8, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18124812769945856,[7, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27879466703046400,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (81,69,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7630834356781935,-4305441243766195),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7630834356781935,-4305441243766195),(-679924198342820,0),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨17227250474339072,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8826064090596608,[10, 1, 11, 7, 12, 0, 8, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18124812769945856,[7, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27879466703046400,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-7630834356781935,-4305441243766195),(-679924198342820,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (81,69,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,12578597669342161),(-5842088171599458,-4305441243766195),(-679924198342820,0),(-7534522176590841,-7265432098855454),(0,2302566550412790),(-4035472423671515,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 3, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (81,81,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,12918559768513571),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,12918559768513571),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨22213206766545408,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨33404493955874304,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨16439893315508224,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(12238635570170752,12918559768513571),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (81,81,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-5187857099202779,-4305441243766195),(-2719696793371279,-1359848396685640),(-6996342021120067,-6727251943384680),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 11, 3, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (81,86,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58362461454234633,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR12L : Box := [(58362461454234633,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-5112711476972357),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(58362461454234633,58951981266903670),(84890853024341283,88427971900355503),(0,3537118876014220),(9518938776799473,10878787173485113),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (81,199,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(9518938776799473,10198862975142293),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RLLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13RLLL : FullHigh.Rule := .corner [⟨⟨32640965989099008,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14553065734930688,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨24863562313898240,[10, 1, 3, 4, 12, 0, 8, 2]⟩,.terminal⟩] .done

theorem geometryR13RLLL : EfficientHigh.check ruleR13RLLL boxR13RLLL = true := by decide +kernel

theorem areaR13RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLL boxR13RLLL).symm.trans geometryR13RLLL) hit

def boxR13RLLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RLLR : EfficientHigh.check ruleR13RLLR boxR13RLLR = true := by decide +kernel

theorem areaR13RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLR boxR13RLLR).symm.trans geometryR13RLLR) hit

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLL 8 hit with left | right
  · exact areaR13RLLL p w left
  · exact areaR13RLLR p w right

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done .done))

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (81,200,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(9518938776799473,10198862975142293),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,-1019886297514230),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1019886297514230,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RLRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1019886297514230,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1019886297514230,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLL : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRLL : EfficientHigh.check ruleR14RLRLL boxR14RLRLL = true := by decide +kernel

theorem areaR14RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLL boxR14RLRLL).symm.trans geometryR14RLRLL) hit

def boxR14RLRLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1019886297514230,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLR : FullHigh.Rule := .corner [⟨⟨41819467195881984,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨18911393399720704,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨11326733442325248,[10, 1, 3, 4, 12, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR14RLRLR : EfficientHigh.check ruleR14RLRLR boxR14RLRLR = true := by decide +kernel

theorem areaR14RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLR boxR14RLRLR).symm.trans geometryR14RLRLR) hit

theorem areaR14RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRL 0 hit with left | right
  · exact areaR14RLRLL p w left
  · exact areaR14RLRLR p w right

def boxR14RLRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1019886297514230,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RLRR : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR14RLRR : EfficientHigh.check ruleR14RLRR boxR14RLRR = true := by decide +kernel

theorem areaR14RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRR boxR14RLRR).symm.trans geometryR14RLRR) hit

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLR 8 hit with left | right
  · exact areaR14RLRL p w left
  · exact areaR14RLRR p w right

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (81,200,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(9518938776799473,10198862975142293),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(9518938776799473,10198862975142293),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(9518938776799473,10198862975142293),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit

def boxR15LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(9518938776799473,10198862975142293),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨36002406006796032,[7, 0, 8, 2, 5, 1]⟩,.terminal⟩,⟨⟨36055188031131904,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(9518938776799473,10198862975142293),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RLLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RLLLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RLLLLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10538825074313703),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RLLLLL : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RLLLLL : EfficientHigh.check ruleR15RLLLLL boxR15RLLLLL = true := by decide +kernel

theorem areaR15RLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLLL boxR15RLLLLL).symm.trans geometryR15RLLLLL) hit

def boxR15RLLLLR : Box := [(58951981266903670,60131020892241743),(84890853024341283,85332992883843060),(0,3537118876014220),(10538825074313703,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RLLLLR : FullHigh.Rule := .corner [⟨⟨31701442213031424,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13976528211443968,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2503081659788544,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨23876541953664000,[12, 0, 8, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RLLLLR : EfficientHigh.check ruleR15RLLLLR boxR15RLLLLR = true := by decide +kernel

theorem areaR15RLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLLR boxR15RLLLLR).symm.trans geometryR15RLLLLR) hit

theorem areaR15RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLLL 3 hit with left | right
  · exact areaR15RLLLLL p w left
  · exact areaR15RLLLLR p w right

def boxR15RLLLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RLLLR : FullHigh.Rule := .corner [⟨⟨32038417259411712,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13809447722211072,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2709262489753088,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨23500466566552064,[12, 0, 8, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RLLLR : EfficientHigh.check ruleR15RLLLR boxR15RLLLR = true := by decide +kernel

theorem areaR15RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLR boxR15RLLLR).symm.trans geometryR15RLLLR) hit

theorem areaR15RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLL 0 hit with left | right
  · exact areaR15RLLLL p w left
  · exact areaR15RLLLR p w right

def boxR15RLLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RLLR : EfficientHigh.check ruleR15RLLR boxR15RLLR = true := by decide +kernel

theorem areaR15RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLR boxR15RLLR).symm.trans geometryR15RLLR) hit

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLL 8 hit with left | right
  · exact areaR15RLLL p w left
  · exact areaR15RLLR p w right

def boxR15RLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RLRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RLRLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RLRLLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10538825074313703),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RLRLLL : FullHigh.Rule := .corner [⟨⟨9617477318547456,[7, 0, 8, 2, 5, 1]⟩,.terminal⟩,⟨⟨32098358548040960,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨14324497031875584,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16017261139463936,[4, 12, 0, 8, 2, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RLRLLL : EfficientHigh.check ruleR15RLRLLL boxR15RLRLLL = true := by decide +kernel

theorem areaR15RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLL boxR15RLRLLL).symm.trans geometryR15RLRLLL) hit

def boxR15RLRLLR : Box := [(58951981266903670,60131020892241743),(84890853024341283,85332992883843060),(0,3537118876014220),(10538825074313703,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RLRLLR : FullHigh.Rule := .corner [⟨⟨31701442213031168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13976528211443968,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2503081659788544,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨23876541953664256,[12, 0, 8, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRLLR : EfficientHigh.check ruleR15RLRLLR boxR15RLRLLR = true := by decide +kernel

theorem areaR15RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLR boxR15RLRLLR).symm.trans geometryR15RLRLLR) hit

theorem areaR15RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLL 3 hit with left | right
  · exact areaR15RLRLLL p w left
  · exact areaR15RLRLLR p w right

def boxR15RLRLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RLRLR : FullHigh.Rule := .corner [⟨⟨32038417259411712,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13809447722211072,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2709262489753088,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨23500466566552064,[12, 0, 8, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRLR : EfficientHigh.check ruleR15RLRLR boxR15RLRLR = true := by decide +kernel

theorem areaR15RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLR boxR15RLRLR).symm.trans geometryR15RLRLR) hit

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRL 0 hit with left | right
  · exact areaR15RLRLL p w left
  · exact areaR15RLRLR p w right

def boxR15RLRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85332992883843060),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RLRR : EfficientHigh.check ruleR15RLRR boxR15RLRR = true := by decide +kernel

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRR boxR15RLRR).symm.trans geometryR15RLRR) hit

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 8 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RRL : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-679924198342820,-339962099171410),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]

def boxR15RRRL : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RRRLL : Box := [(58951981266903670,60131020892241743),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RRRLLL : Box := [(58951981266903670,60131020892241743),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10538825074313703),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RRRLLL : FullHigh.Rule := .corner [⟨⟨22777759704795648,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9179508887273216,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14233410859719168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13953652903187456,[5, 1, 3, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1169251203558912,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6506671928674048,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4237338550719488,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLLL : EfficientHigh.check ruleR15RRRLLL boxR15RRRLLL = true := by decide +kernel

theorem areaR15RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLLL boxR15RRRLLL).symm.trans geometryR15RRRLLL) hit

def boxR15RRRLLR : Box := [(58951981266903670,60131020892241743),(85332992883843060,85775132743344838),(0,3537118876014220),(10538825074313703,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RRRLLR : FullHigh.Rule := .corner [⟨⟨31701442213031168,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13976528211443968,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2503081659788544,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨23876541953664256,[12, 0, 8, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLLR : EfficientHigh.check ruleR15RRRLLR boxR15RRRLLR = true := by decide +kernel

theorem areaR15RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLLR boxR15RRRLLR).symm.trans geometryR15RRRLLR) hit

theorem areaR15RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLL 3 hit with left | right
  · exact areaR15RRRLLL p w left
  · exact areaR15RRRLLR p w right

def boxR15RRRLR : Box := [(60131020892241743,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RRRLR : FullHigh.Rule := .corner [⟨⟨32038417259411712,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨13809447722211072,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2709262489753088,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨23500466566552064,[12, 0, 8, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLR : EfficientHigh.check ruleR15RRRLR boxR15RRRLR = true := by decide +kernel

theorem areaR15RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLR boxR15RRRLR).symm.trans geometryR15RRRLR) hit

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRL 0 hit with left | right
  · exact areaR15RRRLL p w left
  · exact areaR15RRRLR p w right

def boxR15RRRR : Box := [(58951981266903670,61310060517579817),(85332992883843060,85775132743344838),(0,3537118876014220),(10198862975142293,10878787173485113),(-5381801554707744,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := by decide +kernel

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 8 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (81,200,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0081B000
