import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0256B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12903797959726970,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-11205774447166064),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,57772941641565597),(155633230544625685,162707468296654125),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12903797959726970,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-11205774447166064),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12903797959726970,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-11205774447166064),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (256,10258,22,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-2719696793371279,0),(-12817799382970524,-10763603109415486),(-4296110505914223,0),(-12916323731298583,-11236174104938785),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (256,10258,23,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RLL : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RLLL : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLLL : EfficientHigh.check ruleR02RLLL boxR02RLLL = true := by decide +kernel

theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLL boxR02RLLL).symm.trans geometryR02RLLL) hit

def boxR02RLLR : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RLLR : EfficientHigh.check ruleR02RLLR boxR02RLLR = true := by decide +kernel

theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLR boxR02RLLR).symm.trans geometryR02RLLR) hit

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 3 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right

def boxR02RLR : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨35612132503242752,[0, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨36445461534685184,[0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,0) .done .done))

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (256,10313,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-12916323731298583,-10292858773901046),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (256,10345,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6725745579381315),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(57772941641565597,58362461454234633),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6725745579381315),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6725745579381315),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(58362461454234633,58951981266903670),(141484755040568805,145021873916583025),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6725745579381315),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(58362461454234633,58951981266903670),(145021873916583025,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6725745579381315),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (256,10357,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,57772941641565597),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRRL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRRRL : Box := [(57772941641565597,58362461454234633),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRRL : EfficientHigh.check ruleR05RRRRL boxR05RRRRL = true := by decide +kernel

theorem areaR05RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRL boxR05RRRRL).symm.trans geometryR05RRRRL) hit

def boxR05RRRRR : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRRRRL : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6803429790649695),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRRRL : EfficientHigh.check ruleR05RRRRRL boxR05RRRRRL = true := by decide +kernel

theorem areaR05RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRL boxR05RRRRRL).symm.trans geometryR05RRRRRL) hit

def boxR05RRRRRR : Box := [(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-6803429790649695,-4995977093767001),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRRRRR : EfficientHigh.check ruleR05RRRRRR boxR05RRRRRR = true := by decide +kernel

theorem areaR05RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRRR boxR05RRRRRR).symm.trans geometryR05RRRRRR) hit

theorem areaR05RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRR 6 hit with left | right
  · exact areaR05RRRRRL p w left
  · exact areaR05RRRRRR p w right

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRR 0 hit with left | right
  · exact areaR05RRRRL p w left
  · exact areaR05RRRRR p w right

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 3 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (256,10357,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-10759789100963058,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (256,10364,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-11361957120515453,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (256,10364,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-11397131314469127,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (256,10388,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-11428679570290813,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (256,10388,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12231764338147281,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (256,10388,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12376858788926113,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,57772941641565597),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12376858788926113,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12376858788926113,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-12376858788926113,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-12376858788926113,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (256,10388,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12377498660361169,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (256,10388,9,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12377498660361169,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(162707468296654125,169781706048682566),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12377498660361169,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12377498660361169,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (256,10388,10,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9676950091741559),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (256,12112,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(162707468296654125,169781706048682566),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨65437931081506304,[11, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6619662956421632,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(63668139768255964,66026219018932111),(162707468296654125,169781706048682566),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(8842797190035550,10611356628042660),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨65437931081506304,[11, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6619662956421632,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (256,12542,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0256B006
