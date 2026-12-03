import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0784B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,15917034942063990),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-11288612577848008,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2237995740395402)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨61543087254371840,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10237841190901760,[2, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨276665592654336,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done (.branch (0,2) .done .done)) .done)) .done)

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (784,13248,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-21310828793150120,-16318180760227671),(-10726755738128251,-8610882487532389),(-5439393586742557,0),(-11537258835290924,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1939161368705068)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (784,13536,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-5587658571659056),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (784,13644,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-14192666924125474,-10878787173485114),(-14270517948724051,-13992684042240132),(-15583932611955635,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6523984316075118,-4305441243766195)]

def boxR03L : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-14192666924125474,-10878787173485114),(-14270517948724051,-13992684042240132),(-15583932611955635,-13231359892720375),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6523984316075118,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨35242372135704832,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12909981480395264,[10, 1, 8, 0, 6, 2]⟩,.terminal⟩,⟨⟨23905240421827840,[10, 1, 0, 5, 6, 2]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-14192666924125474,-10878787173485114),(-14270517948724051,-13992684042240132),(-13231359892720375,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6523984316075118,-4305441243766195)]

def boxR03RL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-14192666924125474,-10878787173485114),(-14270517948724051,-13992684042240132),(-13231359892720375,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-6523984316075118,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-14192666924125474,-10878787173485114),(-14270517948724051,-13992684042240132),(-13231359892720375,-10878787173485114),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-6523984316075118,-4305441243766195)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (784,13974,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-14631412643855490,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(56593902016227524,57772941641565597),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-14631412643855490,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-14631412643855490,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-14631412643855490,-13773868187577037),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-14631412643855490,-14202640415716264),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-14631412643855490,-14202640415716264),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLLL : EfficientHigh.check ruleR04RLLL boxR04RLLL = true := by decide +kernel

theorem areaR04RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLL boxR04RLLL).symm.trans geometryR04RLLL) hit

def boxR04RLLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-14631412643855490,-14202640415716264),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLLRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-14631412643855490,-14202640415716264),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04RLLRL : EfficientHigh.check ruleR04RLLRL boxR04RLLRL = true := by decide +kernel

theorem areaR04RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRL boxR04RLLRL).symm.trans geometryR04RLLRL) hit

def boxR04RLLRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLLRRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RLLRRL : EfficientHigh.check ruleR04RLLRRL boxR04RLLRRL = true := by decide +kernel

theorem areaR04RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRRL boxR04RLLRRL).symm.trans geometryR04RLLRRL) hit

def boxR04RLLRRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLLRRRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLLRRRLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-8610882487532389,-6458161865649292)]

def ruleR04RLLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLLRRRLL : EfficientHigh.check ruleR04RLLRRRLL boxR04RLLRRRLL = true := by decide +kernel

theorem areaR04RLLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRRRLL boxR04RLLRRRLL).symm.trans geometryR04RLLRRRLL) hit

def boxR04RLLRRRLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR04RLLRRRLRL : Box := [(57772941641565597,58362461454234633),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR04RLLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RLLRRRLRL : EfficientHigh.check ruleR04RLLRRRLRL boxR04RLLRRRLRL = true := by decide +kernel

theorem areaR04RLLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRRRLRL boxR04RLLRRRLRL).symm.trans geometryR04RLLRRRLRL) hit

def boxR04RLLRRRLRR : Box := [(58362461454234633,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR04RLLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04RLLRRRLRR : EfficientHigh.check ruleR04RLLRRRLRR boxR04RLLRRRLRR = true := by decide +kernel

theorem areaR04RLLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRRRLRR boxR04RLLRRRLRR).symm.trans geometryR04RLLRRRLRR) hit

theorem areaR04RLLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLRRRLR 0 hit with left | right
  · exact areaR04RLLRRRLRL p w left
  · exact areaR04RLLRRRLRR p w right

theorem areaR04RLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLRRRL 8 hit with left | right
  · exact areaR04RLLRRRLL p w left
  · exact areaR04RLLRRRLR p w right

def boxR04RLLRRRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14631412643855490,-14202640415716264),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04RLLRRRR : EfficientHigh.check ruleR04RLLRRRR boxR04RLLRRRR = true := by decide +kernel

theorem areaR04RLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRRRR boxR04RLLRRRR).symm.trans geometryR04RLLRRRR) hit

theorem areaR04RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLRRR 6 hit with left | right
  · exact areaR04RLLRRRL p w left
  · exact areaR04RLLRRRR p w right

theorem areaR04RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLRR 5 hit with left | right
  · exact areaR04RLLRRL p w left
  · exact areaR04RLLRRR p w right

theorem areaR04RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLR 3 hit with left | right
  · exact areaR04RLLRL p w left
  · exact areaR04RLLRR p w right

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLL 2 hit with left | right
  · exact areaR04RLLL p w left
  · exact areaR04RLLR p w right

def boxR04RLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-14202640415716264,-13773868187577037),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-14202640415716264,-13773868187577037),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := by decide +kernel

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit

def boxR04RLRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-14202640415716264,-13773868187577037),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLRRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-14202640415716264,-13773868187577037),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLRRLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-14202640415716264,-13773868187577037),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLRRLL : FullHigh.Rule := .corner [⟨⟨16181505425965568,[10, 1, 8, 0, 5, 2]⟩,.terminal⟩,⟨⟨55876088611962368,[0, 5, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04RLRRLL : EfficientHigh.check ruleR04RLRRLL boxR04RLRRLL = true := by decide +kernel

theorem areaR04RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRLL boxR04RLRRLL).symm.trans geometryR04RLRRLL) hit

def boxR04RLRRLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-14202640415716264,-13773868187577037),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RLRRLR : EfficientHigh.check ruleR04RLRRLR boxR04RLRRLR = true := by decide +kernel

theorem areaR04RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRLR boxR04RLRRLR).symm.trans geometryR04RLRRLR) hit

theorem areaR04RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRRL 5 hit with left | right
  · exact areaR04RLRRLL p w left
  · exact areaR04RLRRLR p w right

def boxR04RLRRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14202640415716264,-13773868187577037),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLRRRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14202640415716264,-13773868187577037),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 10, 1, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RLRRRL : EfficientHigh.check ruleR04RLRRRL boxR04RLRRRL = true := by decide +kernel

theorem areaR04RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRRL boxR04RLRRRL).symm.trans geometryR04RLRRRL) hit

def boxR04RLRRRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14202640415716264,-13773868187577037),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLRRRRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14202640415716264,-13773868187577037),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RLRRRRLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14202640415716264,-13773868187577037),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-8610882487532389,-6458161865649292)]

def ruleR04RLRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLRRRRLL : EfficientHigh.check ruleR04RLRRRRLL boxR04RLRRRRLL = true := by decide +kernel

theorem areaR04RLRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRRRLL boxR04RLRRRRLL).symm.trans geometryR04RLRRRRLL) hit

def boxR04RLRRRRLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14202640415716264,-13773868187577037),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR04RLRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RLRRRRLR : EfficientHigh.check ruleR04RLRRRRLR boxR04RLRRRRLR = true := by decide +kernel

theorem areaR04RLRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRRRLR boxR04RLRRRRLR).symm.trans geometryR04RLRRRRLR) hit

theorem areaR04RLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRRRRL 8 hit with left | right
  · exact areaR04RLRRRRLL p w left
  · exact areaR04RLRRRRLR p w right

def boxR04RLRRRRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-14202640415716264,-13773868187577037),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04RLRRRRR : EfficientHigh.check ruleR04RLRRRRR boxR04RLRRRRR = true := by decide +kernel

theorem areaR04RLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRRRR boxR04RLRRRRR).symm.trans geometryR04RLRRRRR) hit

theorem areaR04RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRRRR 6 hit with left | right
  · exact areaR04RLRRRRL p w left
  · exact areaR04RLRRRRR p w right

theorem areaR04RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRRR 5 hit with left | right
  · exact areaR04RLRRRL p w left
  · exact areaR04RLRRRR p w right

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRR 3 hit with left | right
  · exact areaR04RLRRL p w left
  · exact areaR04RLRRR p w right

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 2 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-13773868187577037,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-13773868187577037,-13345095959437810),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RRLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-13773868187577037,-13345095959437810),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRLL : EfficientHigh.check ruleR04RRLL boxR04RRLL = true := by decide +kernel

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLL boxR04RRLL).symm.trans geometryR04RRLL) hit

def boxR04RRLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-13773868187577037,-13345095959437810),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RRLRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-13773868187577037,-13345095959437810),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRL : EfficientHigh.check ruleR04RRLRL boxR04RRLRL = true := by decide +kernel

theorem areaR04RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRL boxR04RRLRL).symm.trans geometryR04RRLRL) hit

def boxR04RRLRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-13773868187577037,-13345095959437810),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLRR : EfficientHigh.check ruleR04RRLRR boxR04RRLRR = true := by decide +kernel

theorem areaR04RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRR boxR04RRLRR).symm.trans geometryR04RRLRR) hit

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLR 3 hit with left | right
  · exact areaR04RRLRL p w left
  · exact areaR04RRLRR p w right

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 2 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-13345095959437810,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RRRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-13345095959437810,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := by decide +kernel

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit

def boxR04RRRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-13345095959437810,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR04RRRRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-13345095959437810,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRL : EfficientHigh.check ruleR04RRRRL boxR04RRRRL = true := by decide +kernel

theorem areaR04RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRL boxR04RRRRL).symm.trans geometryR04RRRRL) hit

def boxR04RRRRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-13345095959437810,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRRR : EfficientHigh.check ruleR04RRRRR boxR04RRRRR = true := by decide +kernel

theorem areaR04RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRR boxR04RRRRR).symm.trans geometryR04RRRRR) hit

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRR 3 hit with left | right
  · exact areaR04RRRRL p w left
  · exact areaR04RRRRR p w right

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 2 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (784,13974,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-194283846772882),(-13598483966856393,-10878787173485114),(-11407549401415131,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (784,14025,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-15662907014445263,-12916323731298583),(0,679924198342819),(-1076360310941549,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (784,14233,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7485708200661726),(-8159090380113836,-5439393586742557),(-14500155412859762,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done)) .done))

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (784,14233,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(64847179393594037,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-12422747226537286,-8610882487532389),(0,679924198342819),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (784,14234,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-1135988690583874),(-8159090380113836,-5439393586742557),(-12096516557593733,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (784,14234,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-29249618571875),(-10878787173485114,-8159090380113836),(-11329191091354526,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (784,14234,2,0) = some boxR10 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0784B008
