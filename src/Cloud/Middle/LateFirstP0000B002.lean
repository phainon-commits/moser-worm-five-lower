import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-16317499095388072,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 6, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (0,5782,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR01RRRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR01RRRLL : Box := [(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR01RRRLRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970)]

def ruleR01RRRLRL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RRRLRL : EfficientHigh.check ruleR01RRRLRL boxR01RRRLRL = true := by decide +kernel

theorem areaR01RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRL boxR01RRRLRL).symm.trans geometryR01RRRLRL) hit

def boxR01RRRLRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def boxR01RRRLRRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR01RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RRRLRRL : EfficientHigh.check ruleR01RRRLRRL boxR01RRRLRRL = true := by decide +kernel

theorem areaR01RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRL boxR01RRRLRRL).symm.trans geometryR01RRRLRRL) hit

def boxR01RRRLRRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR01RRRLRRR : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RRRLRRR : EfficientHigh.check ruleR01RRRLRRR boxR01RRRLRRR = true := by decide +kernel

theorem areaR01RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRRR boxR01RRRLRRR).symm.trans geometryR01RRRLRRR) hit

theorem areaR01RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLRR 2 hit with left | right
  · exact areaR01RRRLRRL p w left
  · exact areaR01RRRLRRR p w right

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLR 8 hit with left | right
  · exact areaR01RRRLRL p w left
  · exact areaR01RRRLRR p w right

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 0 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR01RRRRL : Box := [(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := by decide +kernel

theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit

def boxR01RRRRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR01RRRRRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970)]

def ruleR01RRRRRL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RRRRRL : EfficientHigh.check ruleR01RRRRRL boxR01RRRRRL = true := by decide +kernel

theorem areaR01RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRL boxR01RRRRRL).symm.trans geometryR01RRRRRL) hit

def boxR01RRRRRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def boxR01RRRRRRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR01RRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RRRRRRL : EfficientHigh.check ruleR01RRRRRRL boxR01RRRRRRL = true := by decide +kernel

theorem areaR01RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRL boxR01RRRRRRL).symm.trans geometryR01RRRRRRL) hit

def boxR01RRRRRRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,42445426512170641),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR01RRRRRRR : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RRRRRRR : EfficientHigh.check ruleR01RRRRRRR boxR01RRRRRRR = true := by decide +kernel

theorem areaR01RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRR boxR01RRRRRRR).symm.trans geometryR01RRRRRRR) hit

theorem areaR01RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRR 2 hit with left | right
  · exact areaR01RRRRRRL p w left
  · exact areaR01RRRRRRR p w right

theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRR 8 hit with left | right
  · exact areaR01RRRRRL p w left
  · exact areaR01RRRRRR p w right

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 0 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 5 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (0,5782,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11320532650854929,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-11634869493326581),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 10, 1, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (0,5949,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-17678029156913310,-16318180760227671),(-14134019968913945,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (0,5977,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-19037877553598949,-17678029156913310),(-14215339846089508,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (0,5977,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14609804733131337,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(3537118876014220,4421398595017775),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14609804733131337,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨59623926217091072,[9, 2, 10, 1, 12, 4]⟩,.terminal⟩,⟨⟨12433667820836864,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(4421398595017775,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14609804733131337,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(4421398595017775,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-11301783264886261),(-21757574346970227,-19037877553598949),(-14609804733131337,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨59623926217091072,[9, 2, 10, 1, 12, 4]⟩,.terminal⟩,⟨⟨12433667820836864,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(4421398595017775,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-21757574346970227,-19037877553598949),(-14609804733131337,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (0,5977,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-17678029156913310,-16318180760227671),(-14649625200748576,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 10, 1, 7, 12, 4]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (0,5983,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(3537118876014220,4421398595017775),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 12, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(4421398595017775,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(4421398595017775,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-11301783264886261),(-21757574346970227,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 12, 4]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(4421398595017775,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-21757574346970227,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(4421398595017775,4863538454519552),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-21757574346970227,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 12, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-21757574346970227,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR07RRRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-21757574346970227,-20397725950284588),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 7, 12, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-20397725950284588,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 5, 10, 1, 7, 12, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := by decide +kernel

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 5 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (0,5983,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15893585710814822,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15893585710814822,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨61896376978485248,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨10161217059442688,[4, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15893585710814822,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR08RL : Box := [(63668139768255964,64847179393594037),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15893585710814822,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨61896376978485248,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨10161217059442688,[4, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15893585710814822,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (0,5989,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11327925760003219),(-19037877553598949,-16318180760227671),(-15574493067136666,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨37613112214201344,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19907880521730304,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14536601301996288,[11, 12, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (0,0) .done (.branch (0,1) .done .done)))

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (0,5990,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR10RRL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR10RRRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR10RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 10, 1, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRL : EfficientHigh.check ruleR10RRRL boxR10RRRL = true := by decide +kernel

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRL boxR10RRRL).symm.trans geometryR10RRRL) hit

def boxR10RRRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR10RRRRL : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR10RRRRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RRRRL : EfficientHigh.check ruleR10RRRRL boxR10RRRRL = true := by decide +kernel

theorem areaR10RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRL boxR10RRRRL).symm.trans geometryR10RRRRL) hit

def boxR10RRRRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR10RRRRRL : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034)]

def ruleR10RRRRRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RRRRRL : EfficientHigh.check ruleR10RRRRRL boxR10RRRRRL = true := by decide +kernel

theorem areaR10RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRL boxR10RRRRRL).symm.trans geometryR10RRRRRL) hit

def boxR10RRRRRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR10RRRRRRL : Box := [(63668139768255964,64847179393594037),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR10RRRRRRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RRRRRRL : EfficientHigh.check ruleR10RRRRRRL boxR10RRRRRRL = true := by decide +kernel

theorem areaR10RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRRL boxR10RRRRRRL).symm.trans geometryR10RRRRRRL) hit

def boxR10RRRRRRR : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR10RRRRRRRL : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR10RRRRRRRLL : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,6632097892526662),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR10RRRRRRRLL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RRRRRRRLL : EfficientHigh.check ruleR10RRRRRRRLL boxR10RRRRRRRLL = true := by decide +kernel

theorem areaR10RRRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRRRLL boxR10RRRRRRRLL).symm.trans geometryR10RRRRRRRLL) hit

def boxR10RRRRRRRLR : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR10RRRRRRRLRL : Box := [(64847179393594037,65436699206263074),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR10RRRRRRRLRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RRRRRRRLRL : EfficientHigh.check ruleR10RRRRRRRLRL boxR10RRRRRRRLRL = true := by decide +kernel

theorem areaR10RRRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRRRLRL boxR10RRRRRRRLRL).symm.trans geometryR10RRRRRRRLRL) hit

def boxR10RRRRRRRLRR : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR10RRRRRRRLRRL : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-20397725950284588,-19717801751941769),(-12916323731298583,-10763603109415486),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR10RRRRRRRLRRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RRRRRRRLRRL : EfficientHigh.check ruleR10RRRRRRRLRRL boxR10RRRRRRRLRRL = true := by decide +kernel

theorem areaR10RRRRRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRRRLRRL boxR10RRRRRRRLRRL).symm.trans geometryR10RRRRRRRLRRL) hit

def boxR10RRRRRRRLRRR : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR10RRRRRRRLRRRL : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR10RRRRRRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRRRRLRRRL : EfficientHigh.check ruleR10RRRRRRRLRRRL boxR10RRRRRRRLRRRL = true := by decide +kernel

theorem areaR10RRRRRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRRRLRRRL boxR10RRRRRRRLRRRL).symm.trans geometryR10RRRRRRRLRRRL) hit

def boxR10RRRRRRRLRRRR : Box := [(65436699206263074,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-19717801751941769,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-17678029156913310),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR10RRRRRRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRRRRLRRRR : EfficientHigh.check ruleR10RRRRRRRLRRRR boxR10RRRRRRRLRRRR = true := by decide +kernel

theorem areaR10RRRRRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRRRLRRRR boxR10RRRRRRRLRRRR).symm.trans geometryR10RRRRRRRLRRRR) hit

theorem areaR10RRRRRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRRRRLRRR 4 hit with left | right
  · exact areaR10RRRRRRRLRRRL p w left
  · exact areaR10RRRRRRRLRRRR p w right

theorem areaR10RRRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRRRRLRR 3 hit with left | right
  · exact areaR10RRRRRRRLRRL p w left
  · exact areaR10RRRRRRRLRRR p w right

theorem areaR10RRRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRRRRLR 0 hit with left | right
  · exact areaR10RRRRRRRLRL p w left
  · exact areaR10RRRRRRRLRR p w right

theorem areaR10RRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRRRRL 2 hit with left | right
  · exact areaR10RRRRRRRLL p w left
  · exact areaR10RRRRRRRLR p w right

def boxR10RRRRRRRR : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR10RRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10RRRRRRRR : EfficientHigh.check ruleR10RRRRRRRR boxR10RRRRRRRR = true := by decide +kernel

theorem areaR10RRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRRRR boxR10RRRRRRRR).symm.trans geometryR10RRRRRRRR) hit

theorem areaR10RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRRRR 5 hit with left | right
  · exact areaR10RRRRRRRL p w left
  · exact areaR10RRRRRRRR p w right

theorem areaR10RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRRR 0 hit with left | right
  · exact areaR10RRRRRRL p w left
  · exact areaR10RRRRRRR p w right

theorem areaR10RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRR 8 hit with left | right
  · exact areaR10RRRRRL p w left
  · exact areaR10RRRRRR p w right

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRR 2 hit with left | right
  · exact areaR10RRRRL p w left
  · exact areaR10RRRRR p w right

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 1 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (0,5998,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16288355401479432,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done)))

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (0,5998,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR12RRRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR12RRRLL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,6189958033024885),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR12RRRLL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RRRLL : EfficientHigh.check ruleR12RRRLL boxR12RRRLL = true := by decide +kernel

theorem areaR12RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLL boxR12RRRLL).symm.trans geometryR12RRRLL) hit

def boxR12RRRLR : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR12RRRLRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034)]

def ruleR12RRRLRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RRRLRL : EfficientHigh.check ruleR12RRRLRL boxR12RRRLRL = true := by decide +kernel

theorem areaR12RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRL boxR12RRRLRL).symm.trans geometryR12RRRLRL) hit

def boxR12RRRLRR : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR12RRRLRRL : Box := [(63668139768255964,64847179393594037),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR12RRRLRRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RRRLRRL : EfficientHigh.check ruleR12RRRLRRL boxR12RRRLRRL = true := by decide +kernel

theorem areaR12RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRRL boxR12RRRLRRL).symm.trans geometryR12RRRLRRL) hit

def boxR12RRRLRRR : Box := [(64847179393594037,66026219018932111),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR12RRRLRRRL : Box := [(64847179393594037,66026219018932111),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-14958332363542032),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR12RRRLRRRLL : Box := [(64847179393594037,66026219018932111),(35371188760142201,38908307636156421),(6189958033024885,6632097892526662),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-14958332363542032),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR12RRRLRRRLL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RRRLRRRLL : EfficientHigh.check ruleR12RRRLRRRLL boxR12RRRLRRRLL = true := by decide +kernel

theorem areaR12RRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRRRLL boxR12RRRLRRRLL).symm.trans geometryR12RRRLRRRLL) hit

def boxR12RRRLRRRLR : Box := [(64847179393594037,66026219018932111),(35371188760142201,38908307636156421),(6632097892526662,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-14958332363542032),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR12RRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12RRRLRRRLR : EfficientHigh.check ruleR12RRRLRRRLR boxR12RRRLRRRLR = true := by decide +kernel

theorem areaR12RRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRRRLR boxR12RRRLRRRLR).symm.trans geometryR12RRRLRRRLR) hit

theorem areaR12RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLRRRL 2 hit with left | right
  · exact areaR12RRRLRRRLL p w left
  · exact areaR12RRRLRRRLR p w right

def boxR12RRRLRRRR : Box := [(64847179393594037,66026219018932111),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-14958332363542032,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR12RRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 5, 6, 10, 1]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRLRRRR : EfficientHigh.check ruleR12RRRLRRRR boxR12RRRLRRRR = true := by decide +kernel

theorem areaR12RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRRRR boxR12RRRLRRRR).symm.trans geometryR12RRRLRRRR) hit

theorem areaR12RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLRRR 5 hit with left | right
  · exact areaR12RRRLRRRL p w left
  · exact areaR12RRRLRRRR p w right

theorem areaR12RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLRR 0 hit with left | right
  · exact areaR12RRRLRRL p w left
  · exact areaR12RRRLRRR p w right

theorem areaR12RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLR 8 hit with left | right
  · exact areaR12RRRLRL p w left
  · exact areaR12RRRLRR p w right

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRL 2 hit with left | right
  · exact areaR12RRRLL p w left
  · exact areaR12RRRLR p w right

def boxR12RRRR : Box := [(63668139768255964,66026219018932111),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 1 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (0,5998,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12378143575827809,-11839963420357035),(-21015329967487802,-19037877553598949),(-15069044353181680,-13609544447253243),(-4079545190056918,-2719696793371279),(-3229080932824647,-2172504034326210)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (0,5999,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨55038901381774848,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17018692656153088,[9, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨55038901381774848,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17018692656153088,[9, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19717801751941769),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨55038901381774848,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17018692656153088,[9, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR14RRRL : Box := [(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR14RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRL : EfficientHigh.check ruleR14RRRL boxR14RRRL = true := by decide +kernel

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRL boxR14RRRL).symm.trans geometryR14RRRL) hit

def boxR14RRRR : Box := [(62489100142917890,63668139768255964),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRR : EfficientHigh.check ruleR14RRRR boxR14RRRR = true := by decide +kernel

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRR boxR14RRRR).symm.trans geometryR14RRRR) hit

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 1 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (0,5999,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-14695374567203257,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 6, 1, 7, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (0,5999,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0000B002
