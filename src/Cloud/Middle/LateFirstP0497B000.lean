import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0497B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,201615775932810547),(14081022329074988,21757574346970226),(-11971321531984416,-8610882487532389),(10878787173485113,21757574346970226),(-16748619680516994,-10856965251706667),(0,7743058294888485),(-15069044353181680,-12916323731298583)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(198078657056796327,201615775932810547),(14081022329074988,21757574346970226),(-11971321531984416,-8610882487532389),(10878787173485113,21757574346970226),(-16748619680516994,-10856965251706667),(0,7743058294888485),(-15069044353181680,-12916323731298583)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,201615775932810547),(14081022329074988,21757574346970226),(-11971321531984416,-8610882487532389),(10878787173485113,21757574346970226),(-16748619680516994,-10856965251706667),(0,7743058294888485),(-15069044353181680,-12916323731298583)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,201615775932810547),(14081022329074988,21757574346970226),(-11971321531984416,-8610882487532389),(10878787173485113,21757574346970226),(-16748619680516994,-10856965251706667),(0,7743058294888485),(-15069044353181680,-13992684042240132)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,201615775932810547),(14081022329074988,21757574346970226),(-11971321531984416,-8610882487532389),(10878787173485113,21757574346970226),(-16748619680516994,-10856965251706667),(0,7743058294888485),(-13992684042240132,-12916323731298583)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 10]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (497,422,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-12916323731298583)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-12916323731298583)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-12916323731298583)]

def boxR01LLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-15069044353181680)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-15069044353181680,-12916323731298583)]

def boxR01LLRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-15069044353181680,-12916323731298583)]

def ruleR01LLRL : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRL : EfficientHigh.check ruleR01LLRL boxR01LLRL = true := by decide +kernel

theorem areaR01LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRL boxR01LLRL).symm.trans geometryR01LLRL) hit

def boxR01LLRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-15069044353181680,-12916323731298583)]

def boxR01LLRRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,201615775932810547),(16318180760227669,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-15069044353181680,-12916323731298583)]

def boxR01LLRRLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(198078657056796327,201615775932810547),(16318180760227669,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-15069044353181680,-12916323731298583)]

def ruleR01LLRRLL : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRRLL : EfficientHigh.check ruleR01LLRRLL boxR01LLRRLL = true := by decide +kernel

theorem areaR01LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLL boxR01LLRRLL).symm.trans geometryR01LLRRLL) hit

def boxR01LLRRLR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,201615775932810547),(16318180760227669,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-15069044353181680,-12916323731298583)]

def boxR01LLRRLRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,201615775932810547),(16318180760227669,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-15069044353181680,-13992684042240132)]

def ruleR01LLRRLRL : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRRLRL : EfficientHigh.check ruleR01LLRRLRL boxR01LLRRLRL = true := by decide +kernel

theorem areaR01LLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLRL boxR01LLRRLRL).symm.trans geometryR01LLRRLRL) hit

def boxR01LLRRLRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,201615775932810547),(16318180760227669,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-13992684042240132,-12916323731298583)]

def ruleR01LLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 10]⟩,.terminal⟩] .done

theorem geometryR01LLRRLRR : EfficientHigh.check ruleR01LLRRLRR boxR01LLRRLRR = true := by decide +kernel

theorem areaR01LLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRLRR boxR01LLRRLRR).symm.trans geometryR01LLRRLRR) hit

theorem areaR01LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRLR 8 hit with left | right
  · exact areaR01LLRRLRL p w left
  · exact areaR01LLRRLRR p w right

theorem areaR01LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRRL 0 hit with left | right
  · exact areaR01LLRRLL p w left
  · exact areaR01LLRRLR p w right

def boxR01LLRRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(201615775932810547,205152894808824767),(16318180760227669,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-15069044353181680,-12916323731298583)]

def ruleR01LLRRR : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LLRRR : EfficientHigh.check ruleR01LLRRR boxR01LLRRR = true := by decide +kernel

theorem areaR01LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRRR boxR01LLRRR).symm.trans geometryR01LLRRR) hit

theorem areaR01LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLRR 2 hit with left | right
  · exact areaR01LLRRL p w left
  · exact areaR01LLRRR p w right

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLR 3 hit with left | right
  · exact areaR01LLRL p w left
  · exact areaR01LLRR p w right

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(205152894808824767,212227132560853208),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-12916323731298583)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-12916323731298583)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-12916323731298583)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨1365809831618048,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨804977122650880,[0, 2, 9, 3, 4]⟩,.terminal⟩,⟨⟨1663498389267712,[2, 9, 3, 1, 4, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20049201143125760,[1, 4, 0, 11, 2, 9]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨48174107551265536,[9, 3, 10, 0, 11, 2]⟩,(.cut 2 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,21757574346970226),(-14712687124746809,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-12916323731298583)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (497,422,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR02RRRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15842953001212191,-12226917744372290),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := by decide +kernel

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit

def boxR02RRRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12226917744372290,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR02RRRRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12226917744372290,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR02RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 4, 10, 0, 11, 2]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR02RRRRL : EfficientHigh.check ruleR02RRRRL boxR02RRRRL = true := by decide +kernel

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRL boxR02RRRRL).symm.trans geometryR02RRRRL) hit

def boxR02RRRRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12226917744372290,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR02RRRRR : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRR : EfficientHigh.check ruleR02RRRRR boxR02RRRRR = true := by decide +kernel

theorem areaR02RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRR boxR02RRRRR).symm.trans geometryR02RRRRR) hit

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRR 3 hit with left | right
  · exact areaR02RRRRL p w left
  · exact areaR02RRRRR p w right

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 6 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (497,434,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-2471024955482478),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (497,434,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR04RRRL : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR04RRRLL : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR04RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04RRRLL : EfficientHigh.check ruleR04RRRLL boxR04RRRLL = true := by decide +kernel

theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLL boxR04RRRLL).symm.trans geometryR04RRRLL) hit

def boxR04RRRLR : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR04RRRLR : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLR : EfficientHigh.check ruleR04RRRLR boxR04RRRLR = true := by decide +kernel

theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLR boxR04RRRLR).symm.trans geometryR04RRRLR) hit

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 3 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right

def boxR04RRRR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR04RRRRL : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR04RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 4, 10, 0, 11, 2]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR04RRRRL : EfficientHigh.check ruleR04RRRRL boxR04RRRRL = true := by decide +kernel

theorem areaR04RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRL boxR04RRRRL).symm.trans geometryR04RRRRL) hit

def boxR04RRRRR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14593606185991610,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR04RRRRR : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 1 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (497,434,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR05RRRL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-11965249598822810),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR05RRRLL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-11965249598822810),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR05RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 4, 10, 0, 11, 2]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR05RRRLL : EfficientHigh.check ruleR05RRRLL boxR05RRRLL = true := by decide +kernel

theorem areaR05RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRLL boxR05RRRLL).symm.trans geometryR05RRRLL) hit

def boxR05RRRLR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-15319616710113230,-11965249598822810),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR05RRRLR : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRLR : EfficientHigh.check ruleR05RRRLR boxR05RRRLR = true := by decide +kernel

theorem areaR05RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRLR boxR05RRRLR).symm.trans geometryR05RRRLR) hit

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRL 3 hit with left | right
  · exact areaR05RRRLL p w left
  · exact areaR05RRRLR p w right

def boxR05RRRR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-11965249598822810,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR05RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 9, 3, 6, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05RRRR : EfficientHigh.check ruleR05RRRR boxR05RRRR = true := by decide +kernel

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRR boxR05RRRR).symm.trans geometryR05RRRR) hit

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 6 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (497,434,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR06RRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR06RRRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-12702200627447208),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR06RRRLL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-12702200627447208),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 4, 10, 0, 11, 2]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR06RRRLL : EfficientHigh.check ruleR06RRRLL boxR06RRRLL = true := by decide +kernel

theorem areaR06RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLL boxR06RRRLL).symm.trans geometryR06RRRLL) hit

def boxR06RRRLR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16793518767362027,-12702200627447208),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRRLR : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRLR : EfficientHigh.check ruleR06RRRLR boxR06RRRLR = true := by decide +kernel

theorem areaR06RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLR boxR06RRRLR).symm.trans geometryR06RRRLR) hit

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRL 3 hit with left | right
  · exact areaR06RRRLL p w left
  · exact areaR06RRRLR p w right

def boxR06RRRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12702200627447208,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR06RRRRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12702200627447208,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 4, 10, 0, 11, 2]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR06RRRRL : EfficientHigh.check ruleR06RRRRL boxR06RRRRL = true := by decide +kernel

theorem areaR06RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRL boxR06RRRRL).symm.trans geometryR06RRRRL) hit

def boxR06RRRRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12702200627447208,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR06RRRRR : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRR : EfficientHigh.check ruleR06RRRRR boxR06RRRRR = true := by decide +kernel

theorem areaR06RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRR boxR06RRRRR).symm.trans geometryR06RRRRR) hit

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRR 3 hit with left | right
  · exact areaR06RRRRL p w left
  · exact areaR06RRRRR p w right

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 6 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (497,434,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-16916801384425578,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-16916801384425578,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-16916801384425578,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-16916801384425578,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-16916801384425578,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR07RRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-16916801384425578,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-16916801384425578,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 9, 3, 4, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (497,434,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-584987327405931),(16318180760227669,21757574346970226),(-11136131503104348,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-584987327405931),(16318180760227669,21757574346970226),(-11136131503104348,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨40487939992301824,[9, 3, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13679629030543872,[9, 1, 4, 0, 11, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12436385531412480,[9, 3, 4, 10, 0, 11, 2]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5453639483669760,[9, 1, 10, 0, 11, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-584987327405931),(16318180760227669,21757574346970226),(-11136131503104348,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 4, 10, 0, 11, 2]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (497,434,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-2092706013536728),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (497,434,10,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-13555153934121535,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (497,435,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587038856870994,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (497,435,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-140990770798371),(0,5439393586742556),(-13508223543700573,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 8, 2, 12, 9, 3, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (497,435,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]

def boxR13RL : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-10763603109415486,-9687242798473938)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-9687242798473938,-8610882487532389)]

def boxR13RRL : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-9687242798473938,-9149062643003164)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨1870819024502528,[0, 11, 2, 9, 1]⟩,.terminal⟩,⟨⟨22577426326310912,[11, 2, 12, 9, 3, 10, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨30057400317099008,[4, 0, 11, 2, 9, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16159524653618176,[11, 2, 9, 3, 10, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1392423716397312,[11, 2, 9, 1, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def boxR13RRRL : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR13RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RRRL : EfficientHigh.check ruleR13RRRL boxR13RRRL = true := by decide +kernel

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRL boxR13RRRL).symm.trans geometryR13RRRL) hit

def boxR13RRRR : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-14587158472477097,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]

def ruleR13RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 8, 12, 9, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RRRR : EfficientHigh.check ruleR13RRRR boxR13RRRR = true := by decide +kernel

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRR boxR13RRRR).symm.trans geometryR13RRRR) hit

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 4 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (497,435,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-15930467669747195,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (497,435,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-16625271491042869,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 11, 2, 9, 1]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (497,435,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0497B000
