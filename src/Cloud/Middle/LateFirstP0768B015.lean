import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5381801554707744),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RLL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RLLL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RLLLL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLLLL : EfficientHigh.check ruleR00RLLLL boxR00RLLLL = true := by decide +kernel

theorem areaR00RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLLL boxR00RLLLL).symm.trans geometryR00RLLLL) hit

def boxR00RLLLR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLLLR : EfficientHigh.check ruleR00RLLLR boxR00RLLLR = true := by decide +kernel

theorem areaR00RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLLR boxR00RLLLR).symm.trans geometryR00RLLLR) hit

theorem areaR00RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLLL 6 hit with left | right
  · exact areaR00RLLLL p w left
  · exact areaR00RLLLR p w right

def boxR00RLLR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RLLRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLLRL : EfficientHigh.check ruleR00RLLRL boxR00RLLRL = true := by decide +kernel

theorem areaR00RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLRL boxR00RLLRL).symm.trans geometryR00RLLRL) hit

def boxR00RLLRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR00RLLRR : EfficientHigh.check ruleR00RLLRR boxR00RLLRR = true := by decide +kernel

theorem areaR00RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLLRR boxR00RLLRR).symm.trans geometryR00RLLRR) hit

theorem areaR00RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLLR 6 hit with left | right
  · exact areaR00RLLRL p w left
  · exact areaR00RLLRR p w right

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLL 5 hit with left | right
  · exact areaR00RLLL p w left
  · exact areaR00RLLR p w right

def boxR00RLR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RLRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RLRRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRL : EfficientHigh.check ruleR00RLRRL boxR00RLRRL = true := by decide +kernel

theorem areaR00RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRL boxR00RLRRL).symm.trans geometryR00RLRRL) hit

def boxR00RLRRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRR : EfficientHigh.check ruleR00RLRRR boxR00RLRRR = true := by decide +kernel

theorem areaR00RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRR boxR00RLRRR).symm.trans geometryR00RLRRR) hit

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRR 6 hit with left | right
  · exact areaR00RLRRL p w left
  · exact areaR00RLRRR p w right

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 5 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRLL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRLL : EfficientHigh.check ruleR00RRLL boxR00RRLL = true := by decide +kernel

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLL boxR00RRLL).symm.trans geometryR00RRLL) hit

def boxR00RRLR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 5 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RRRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 5 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (768,23449,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-1038649689677739),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,23449,9,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727834721273),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727834721273),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5244727834721273),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (768,23449,18,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRRRL : Box := [(57772941641565597,58362461454234633),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRRRL : EfficientHigh.check ruleR03RRRRL boxR03RRRRL = true := by decide +kernel

theorem areaR03RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRL boxR03RRRRL).symm.trans geometryR03RRRRL) hit

def boxR03RRRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRRRRL : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6694679388863744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRRRL : EfficientHigh.check ruleR03RRRRRL boxR03RRRRRL = true := by decide +kernel

theorem areaR03RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRL boxR03RRRRRL).symm.trans geometryR03RRRRRL) hit

def boxR03RRRRRR : Box := [(58362461454234633,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-6694679388863744,-4778476290195098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RRRRRR : EfficientHigh.check ruleR03RRRRRR boxR03RRRRRR = true := by decide +kernel

theorem areaR03RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRR boxR03RRRRRR).symm.trans geometryR03RRRRRR) hit

theorem areaR03RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRR 6 hit with left | right
  · exact areaR03RRRRRL p w left
  · exact areaR03RRRRRR p w right

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRR 0 hit with left | right
  · exact areaR03RRRRL p w left
  · exact areaR03RRRRR p w right

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 3 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,23449,19,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RLLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLLL : EfficientHigh.check ruleR04RLLL boxR04RLLL = true := by decide +kernel

theorem areaR04RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLL boxR04RLLL).symm.trans geometryR04RLLL) hit

def boxR04RLLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RLLRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RLLRL : EfficientHigh.check ruleR04RLLRL boxR04RLLRL = true := by decide +kernel

theorem areaR04RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRL boxR04RLLRL).symm.trans geometryR04RLLRL) hit

def boxR04RLLRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RLLRR : EfficientHigh.check ruleR04RLLRR boxR04RLLRR = true := by decide +kernel

theorem areaR04RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLRR boxR04RLLRR).symm.trans geometryR04RLLRR) hit

theorem areaR04RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLLR 6 hit with left | right
  · exact areaR04RLLRL p w left
  · exact areaR04RLLRR p w right

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLL 5 hit with left | right
  · exact areaR04RLLL p w left
  · exact areaR04RLLR p w right

def boxR04RLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RLRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := by decide +kernel

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit

def boxR04RLRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RLRRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RLRRL : EfficientHigh.check ruleR04RLRRL boxR04RLRRL = true := by decide +kernel

theorem areaR04RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRL boxR04RLRRL).symm.trans geometryR04RLRRL) hit

def boxR04RLRRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RLRRR : EfficientHigh.check ruleR04RLRRR boxR04RLRRR = true := by decide +kernel

theorem areaR04RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRRR boxR04RLRRR).symm.trans geometryR04RLRRR) hit

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRR 6 hit with left | right
  · exact areaR04RLRRL p w left
  · exact areaR04RLRRR p w right

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 5 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRLLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLL : EfficientHigh.check ruleR04RRLLL boxR04RRLLL = true := by decide +kernel

theorem areaR04RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLL boxR04RRLLL).symm.trans geometryR04RRLLL) hit

def boxR04RRLLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRLLR : EfficientHigh.check ruleR04RRLLR boxR04RRLLR = true := by decide +kernel

theorem areaR04RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLR boxR04RRLLR).symm.trans geometryR04RRLLR) hit

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLL 6 hit with left | right
  · exact areaR04RRLLL p w left
  · exact areaR04RRLLR p w right

def boxR04RRLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLR : EfficientHigh.check ruleR04RRLR boxR04RRLR = true := by decide +kernel

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLR boxR04RRLR).symm.trans geometryR04RRLR) hit

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 5 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRRLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLL : EfficientHigh.check ruleR04RRRLL boxR04RRRLL = true := by decide +kernel

theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLL boxR04RRRLL).symm.trans geometryR04RRRLL) hit

def boxR04RRRLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRRLR : EfficientHigh.check ruleR04RRRLR boxR04RRRLR = true := by decide +kernel

theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLR boxR04RRRLR).symm.trans geometryR04RRRLR) hit

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 6 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right

def boxR04RRRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := by decide +kernel

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 5 hit with left | right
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

theorem source_R04 : stationaryView.lookup (768,23449,21,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-11225404376933878,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,23467,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-11572616055533455,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,23467,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,57772941641565597),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-5381801554707744),(-21757574346970227,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLRL : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-21757574346970227,-19037877553598949),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRL : EfficientHigh.check ruleR07RLRL boxR07RLRL = true := by decide +kernel

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRL boxR07RLRL).symm.trans geometryR07RLRL) hit

def boxR07RLRR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLRRL : Box := [(57772941641565597,58362461454234633),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RLRRL : EfficientHigh.check ruleR07RLRRL boxR07RLRRL = true := by decide +kernel

theorem areaR07RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRL boxR07RLRRL).symm.trans geometryR07RLRRL) hit

def boxR07RLRRR : Box := [(58362461454234633,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLRRRL : Box := [(58362461454234633,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5650891632443131),(-19037877553598949,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLRRRLL : Box := [(58362461454234633,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5650891632443131),(-19037877553598949,-16318180760227671),(-11931642297251490,-10271262392391940),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RLRRRLL : EfficientHigh.check ruleR07RLRRRLL boxR07RLRRRLL = true := by decide +kernel

theorem areaR07RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRRLL boxR07RLRRRLL).symm.trans geometryR07RLRRRLL) hit

def boxR07RLRRRLR : Box := [(58362461454234633,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5650891632443131),(-19037877553598949,-16318180760227671),(-10271262392391940,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRRRLR : EfficientHigh.check ruleR07RLRRRLR boxR07RLRRRLR = true := by decide +kernel

theorem areaR07RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRRLR boxR07RLRRRLR).symm.trans geometryR07RLRRRLR) hit

theorem areaR07RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLRRRL 6 hit with left | right
  · exact areaR07RLRRRLL p w left
  · exact areaR07RLRRRLR p w right

def boxR07RLRRRR : Box := [(58362461454234633,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5650891632443131,-5381801554707744),(-19037877553598949,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07RLRRRR : EfficientHigh.check ruleR07RLRRRR boxR07RLRRRR = true := by decide +kernel

theorem areaR07RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRRRR boxR07RLRRRR).symm.trans geometryR07RLRRRR) hit

theorem areaR07RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLRRR 4 hit with left | right
  · exact areaR07RLRRRL p w left
  · exact areaR07RLRRRR p w right

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLRR 0 hit with left | right
  · exact areaR07RLRRL p w left
  · exact areaR07RLRRR p w right

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 5 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-21757574346970227,-16318180760227671),(-11931642297251490,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (768,23467,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-3229080932824647,-2690900777353873),(-19037877553598949,-16318180760227671),(-7119827840598804,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,23483,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-3767261088295421,-3229080932824647),(-19037877553598949,-16318180760227671),(-7492357675439547,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,23483,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,57772941641565597),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRL : EfficientHigh.check ruleR10RLRL boxR10RLRL = true := by decide +kernel

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRL boxR10RLRL).symm.trans geometryR10RLRL) hit

def boxR10RLRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLRRL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRRL : EfficientHigh.check ruleR10RLRRL boxR10RLRRL = true := by decide +kernel

theorem areaR10RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRL boxR10RLRRL).symm.trans geometryR10RLRRL) hit

def boxR10RLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3767261088295421,-3498171010560034),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRRRL : EfficientHigh.check ruleR10RLRRRL boxR10RLRRRL = true := by decide +kernel

theorem areaR10RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRL boxR10RLRRRL).symm.trans geometryR10RLRRRL) hit

def boxR10RLRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3498171010560034,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLRRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3498171010560034,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-2195418349230272),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRRRRL : EfficientHigh.check ruleR10RLRRRRL boxR10RLRRRRL = true := by decide +kernel

theorem areaR10RLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRRL boxR10RLRRRRL).symm.trans geometryR10RLRRRRL) hit

def boxR10RLRRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3498171010560034,-3229080932824647),(-13598483966856393,-10878787173485114),(-2195418349230272,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RLRRRRR : EfficientHigh.check ruleR10RLRRRRR boxR10RLRRRRR = true := by decide +kernel

theorem areaR10RLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRRRRR boxR10RLRRRRR).symm.trans geometryR10RLRRRRR) hit

theorem areaR10RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRRR 6 hit with left | right
  · exact areaR10RLRRRRL p w left
  · exact areaR10RLRRRRR p w right

theorem areaR10RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRRR 4 hit with left | right
  · exact areaR10RLRRRL p w left
  · exact areaR10RLRRRR p w right

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRR 0 hit with left | right
  · exact areaR10RLRRL p w left
  · exact areaR10RLRRR p w right

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 3 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-3229080932824647,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLLL : EfficientHigh.check ruleR10RRLLL boxR10RRLLL = true := by decide +kernel

theorem areaR10RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLL boxR10RRLLL).symm.trans geometryR10RRLLL) hit

def boxR10RRLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-3229080932824647,-2959990855089260),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLLRL : EfficientHigh.check ruleR10RRLLRL boxR10RRLLRL = true := by decide +kernel

theorem areaR10RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRL boxR10RRLLRL).symm.trans geometryR10RRLLRL) hit

def boxR10RRLLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-2959990855089260,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLLRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-2959990855089260,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-2195418349230272),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLLRRL : EfficientHigh.check ruleR10RRLLRRL boxR10RRLLRRL = true := by decide +kernel

theorem areaR10RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRL boxR10RRLLRRL).symm.trans geometryR10RRLLRRL) hit

def boxR10RRLLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-2959990855089260,-2690900777353873),(-13598483966856393,-10878787173485114),(-2195418349230272,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLLRRR : EfficientHigh.check ruleR10RRLLRRR boxR10RRLLRRR = true := by decide +kernel

theorem areaR10RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRR boxR10RRLLRRR).symm.trans geometryR10RRLLRRR) hit

theorem areaR10RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLRR 6 hit with left | right
  · exact areaR10RRLLRRL p w left
  · exact areaR10RRLLRRR p w right

theorem areaR10RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLR 4 hit with left | right
  · exact areaR10RRLLRL p w left
  · exact areaR10RRLLRR p w right

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLL 0 hit with left | right
  · exact areaR10RRLLL p w left
  · exact areaR10RRLLR p w right

def boxR10RRLR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLRL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLRL : EfficientHigh.check ruleR10RRLRL boxR10RRLRL = true := by decide +kernel

theorem areaR10RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRL boxR10RRLRL).symm.trans geometryR10RRLRL) hit

def boxR10RRLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2959990855089260),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLRRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2959990855089260),(-13598483966856393,-10878787173485114),(-4305441243766195,-2195418349230272),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLRRLL : EfficientHigh.check ruleR10RRLRRLL boxR10RRLRRLL = true := by decide +kernel

theorem areaR10RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRLL boxR10RRLRRLL).symm.trans geometryR10RRLRRLL) hit

def boxR10RRLRRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2959990855089260),(-13598483966856393,-10878787173485114),(-2195418349230272,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLRRLR : EfficientHigh.check ruleR10RRLRRLR boxR10RRLRRLR = true := by decide +kernel

theorem areaR10RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRLR boxR10RRLRRLR).symm.trans geometryR10RRLRRLR) hit

theorem areaR10RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRL 6 hit with left | right
  · exact areaR10RRLRRLL p w left
  · exact areaR10RRLRRLR p w right

def boxR10RRLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2959990855089260,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRLRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2959990855089260,-2690900777353873),(-13598483966856393,-10878787173485114),(-4305441243766195,-2195418349230272),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLRRRL : EfficientHigh.check ruleR10RRLRRRL boxR10RRLRRRL = true := by decide +kernel

theorem areaR10RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRL boxR10RRLRRRL).symm.trans geometryR10RRLRRRL) hit

def boxR10RRLRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2959990855089260,-2690900777353873),(-13598483966856393,-10878787173485114),(-2195418349230272,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RRLRRRR : EfficientHigh.check ruleR10RRLRRRR boxR10RRLRRRR = true := by decide +kernel

theorem areaR10RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRRR boxR10RRLRRRR).symm.trans geometryR10RRLRRRR) hit

theorem areaR10RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRRR 6 hit with left | right
  · exact areaR10RRLRRRL p w left
  · exact areaR10RRLRRRR p w right

theorem areaR10RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRR 4 hit with left | right
  · exact areaR10RRLRRL p w left
  · exact areaR10RRLRRR p w right

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLR 0 hit with left | right
  · exact areaR10RRLRL p w left
  · exact areaR10RRLRR p w right

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 3 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRRLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRLL : EfficientHigh.check ruleR10RRRLL boxR10RRRLL = true := by decide +kernel

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLL boxR10RRRLL).symm.trans geometryR10RRRLL) hit

def boxR10RRRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRRLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2195418349230272),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRLRL : EfficientHigh.check ruleR10RRRLRL boxR10RRRLRL = true := by decide +kernel

theorem areaR10RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRL boxR10RRRLRL).symm.trans geometryR10RRRLRL) hit

def boxR10RRRLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-2195418349230272,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRLRR : EfficientHigh.check ruleR10RRRLRR boxR10RRRLRR = true := by decide +kernel

theorem areaR10RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLRR boxR10RRRLRR).symm.trans geometryR10RRRLRR) hit

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLR 6 hit with left | right
  · exact areaR10RRRLRL p w left
  · exact areaR10RRRLRR p w right

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 0 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRRRL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRRL : EfficientHigh.check ruleR10RRRRL boxR10RRRRL = true := by decide +kernel

theorem areaR10RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRL boxR10RRRRL).symm.trans geometryR10RRRRL) hit

def boxR10RRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2195418349230272),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRRRL : EfficientHigh.check ruleR10RRRRRL boxR10RRRRRL = true := by decide +kernel

theorem areaR10RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRL boxR10RRRRRL).symm.trans geometryR10RRRRRL) hit

def boxR10RRRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2690900777353873,-2152720621883098),(-13598483966856393,-10878787173485114),(-2195418349230272,-85395454694348),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR10RRRRRR : EfficientHigh.check ruleR10RRRRRR boxR10RRRRRR = true := by decide +kernel

theorem areaR10RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRRR boxR10RRRRRR).symm.trans geometryR10RRRRRR) hit

theorem areaR10RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRR 6 hit with left | right
  · exact areaR10RRRRRL p w left
  · exact areaR10RRRRRR p w right

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRR 0 hit with left | right
  · exact areaR10RRRRL p w left
  · exact areaR10RRRRR p w right

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 3 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (768,23483,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RLLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-3767261088295421),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-3767261088295421),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RLLRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-3767261088295421),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLRL : EfficientHigh.check ruleR11RLLRL boxR11RLLRL = true := by decide +kernel

theorem areaR11RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRL boxR11RLLRL).symm.trans geometryR11RLLRL) hit

def boxR11RLLRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-3767261088295421),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLLRR : EfficientHigh.check ruleR11RLLRR boxR11RLLRR = true := by decide +kernel

theorem areaR11RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRR boxR11RLLRR).symm.trans geometryR11RLLRR) hit

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLR 6 hit with left | right
  · exact areaR11RLLRL p w left
  · exact areaR11RLLRR p w right

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 5 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RLRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3767261088295421,-3229080932824647),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLRL : EfficientHigh.check ruleR11RLRL boxR11RLRL = true := by decide +kernel

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRL boxR11RLRL).symm.trans geometryR11RLRL) hit

def boxR11RLRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3767261088295421,-3229080932824647),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RLRR : FullHigh.Rule := .corner [⟨⟨11795973194773248,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨60261620843154688,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR11RLRR : EfficientHigh.check ruleR11RLRR boxR11RLRR = true := by decide +kernel

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRR boxR11RLRR).symm.trans geometryR11RLRR) hit

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 5 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRLL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2690900777353873),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRLL : EfficientHigh.check ruleR11RRLL boxR11RRLL = true := by decide +kernel

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLL boxR11RRLL).symm.trans geometryR11RRLL) hit

def boxR11RRLR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-3229080932824647,-2690900777353873),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRLR : FullHigh.Rule := .corner [⟨⟨11795973194772992,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨60261620843154944,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RRLR : EfficientHigh.check ruleR11RRLR boxR11RRLR = true := by decide +kernel

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLR boxR11RRLR).symm.trans geometryR11RRLR) hit

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 5 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRRL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2690900777353873,-2152720621883098),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-2690900777353873,-2152720621883098),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := by decide +kernel

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 5 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : stationaryView.lookup (768,23483,15,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLLL : EfficientHigh.check ruleR12RLLL boxR12RLLL = true := by decide +kernel

theorem areaR12RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLLL boxR12RLLL).symm.trans geometryR12RLLL) hit

def boxR12RLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12RLLRL : EfficientHigh.check ruleR12RLLRL boxR12RLLRL = true := by decide +kernel

theorem areaR12RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLLRL boxR12RLLRL).symm.trans geometryR12RLLRL) hit

def boxR12RLLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12RLLRR : EfficientHigh.check ruleR12RLLRR boxR12RLLRR = true := by decide +kernel

theorem areaR12RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLLRR boxR12RLLRR).symm.trans geometryR12RLLRR) hit

theorem areaR12RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLLR 6 hit with left | right
  · exact areaR12RLLRL p w left
  · exact areaR12RLLRR p w right

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLL 5 hit with left | right
  · exact areaR12RLLL p w left
  · exact areaR12RLLR p w right

def boxR12RLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3767261088295421,-3229080932824647),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3767261088295421,-3229080932824647),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRL : EfficientHigh.check ruleR12RLRL boxR12RLRL = true := by decide +kernel

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRL boxR12RLRL).symm.trans geometryR12RLRL) hit

def boxR12RLRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3767261088295421,-3229080932824647),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12RLRR : EfficientHigh.check ruleR12RLRR boxR12RLRR = true := by decide +kernel

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRR boxR12RLRR).symm.trans geometryR12RLRR) hit

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 5 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2690900777353873),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2690900777353873),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRLLL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2690900777353873),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLL : EfficientHigh.check ruleR12RRLLL boxR12RRLLL = true := by decide +kernel

theorem areaR12RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLL boxR12RRLLL).symm.trans geometryR12RRLLL) hit

def boxR12RRLLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2690900777353873),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12RRLLR : EfficientHigh.check ruleR12RRLLR boxR12RRLLR = true := by decide +kernel

theorem areaR12RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLR boxR12RRLLR).symm.trans geometryR12RRLLR) hit

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLL 6 hit with left | right
  · exact areaR12RRLLL p w left
  · exact areaR12RRLLR p w right

def boxR12RRLR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-3229080932824647,-2690900777353873),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 5 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (768,23483,18,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit

def boxR13RRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRL : EfficientHigh.check ruleR13RRRL boxR13RRRL = true := by decide +kernel

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRL boxR13RRRL).symm.trans geometryR13RRRL) hit

def boxR13RRRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRLL : EfficientHigh.check ruleR13RRRRLL boxR13RRRRLL = true := by decide +kernel

theorem areaR13RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLL boxR13RRRRLL).symm.trans geometryR13RRRRLL) hit

def boxR13RRRRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR13RRRRLRLL : EfficientHigh.check ruleR13RRRRLRLL boxR13RRRRLRLL = true := by decide +kernel

theorem areaR13RRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLL boxR13RRRRLRLL).symm.trans geometryR13RRRRLRLL) hit

def boxR13RRRRLRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLRLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLRLRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLRLRLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRRRLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (2,1) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR13RRRRLRLRLLL : EfficientHigh.check ruleR13RRRRLRLRLLL boxR13RRRRLRLRLLL = true := by decide +kernel

theorem areaR13RRRRLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRLLL boxR13RRRRLRLRLLL).symm.trans geometryR13RRRRLRLRLLL) hit

def boxR13RRRRLRLRLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13RRRRLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRLRLLR : EfficientHigh.check ruleR13RRRRLRLRLLR boxR13RRRRLRLRLLR = true := by decide +kernel

theorem areaR13RRRRLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRLLR boxR13RRRRLRLRLLR).symm.trans geometryR13RRRRLRLRLLR) hit

theorem areaR13RRRRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRLL 7 hit with left | right
  · exact areaR13RRRRLRLRLLL p w left
  · exact areaR13RRRRLRLRLLR p w right

def boxR13RRRRLRLRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLRLRLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRRLRLRLRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13RRRRLRLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRLRLRLL : EfficientHigh.check ruleR13RRRRLRLRLRLL boxR13RRRRLRLRLRLL = true := by decide +kernel

theorem areaR13RRRRLRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRLRLL boxR13RRRRLRLRLRLL).symm.trans geometryR13RRRRLRLRLRLL) hit

def boxR13RRRRLRLRLRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13RRRRLRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRLRLRLR : EfficientHigh.check ruleR13RRRRLRLRLRLR boxR13RRRRLRLRLRLR = true := by decide +kernel

theorem areaR13RRRRLRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRLRLR boxR13RRRRLRLRLRLR).symm.trans geometryR13RRRRLRLRLRLR) hit

theorem areaR13RRRRLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRLRL 8 hit with left | right
  · exact areaR13RRRRLRLRLRLL p w left
  · exact areaR13RRRRLRLRLRLR p w right

def boxR13RRRRLRLRLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RRRRLRLRLRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13RRRRLRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RRRRLRLRLRRL : EfficientHigh.check ruleR13RRRRLRLRLRRL boxR13RRRRLRLRLRRL = true := by decide +kernel

theorem areaR13RRRRLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRLRRL boxR13RRRRLRLRLRRL).symm.trans geometryR13RRRRLRLRLRRL) hit

def boxR13RRRRLRLRLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13RRRRLRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRLRLRRR : EfficientHigh.check ruleR13RRRRLRLRLRRR boxR13RRRRLRLRLRRR = true := by decide +kernel

theorem areaR13RRRRLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRLRRR boxR13RRRRLRLRLRRR).symm.trans geometryR13RRRRLRLRLRRR) hit

theorem areaR13RRRRLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRLRR 8 hit with left | right
  · exact areaR13RRRRLRLRLRRL p w left
  · exact areaR13RRRRLRLRLRRR p w right

theorem areaR13RRRRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRLR 7 hit with left | right
  · exact areaR13RRRRLRLRLRL p w left
  · exact areaR13RRRRLRLRLRR p w right

theorem areaR13RRRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRL 5 hit with left | right
  · exact areaR13RRRRLRLRLL p w left
  · exact areaR13RRRRLRLRLR p w right

def boxR13RRRRLRLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLRLRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRRRLRLRRL : EfficientHigh.check ruleR13RRRRLRLRRL boxR13RRRRLRLRRL = true := by decide +kernel

theorem areaR13RRRRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRRL boxR13RRRRLRLRRL).symm.trans geometryR13RRRRLRLRRL) hit

def boxR13RRRRLRLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRRRLRLRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13RRRRLRLRRRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13RRRRLRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RRRRLRLRRRLL : EfficientHigh.check ruleR13RRRRLRLRRRLL boxR13RRRRLRLRRRLL = true := by decide +kernel

theorem areaR13RRRRLRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRRRLL boxR13RRRRLRLRRRLL).symm.trans geometryR13RRRRLRLRRRLL) hit

def boxR13RRRRLRLRRRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13RRRRLRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR13RRRRLRLRRRLR : EfficientHigh.check ruleR13RRRRLRLRRRLR boxR13RRRRLRLRRRLR = true := by decide +kernel

theorem areaR13RRRRLRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRRRLR boxR13RRRRLRLRRRLR).symm.trans geometryR13RRRRLRLRRRLR) hit

theorem areaR13RRRRLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRRRL 8 hit with left | right
  · exact areaR13RRRRLRLRRRLL p w left
  · exact areaR13RRRRLRLRRRLR p w right

def boxR13RRRRLRLRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RRRRLRLRRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13RRRRLRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RRRRLRLRRRRL : EfficientHigh.check ruleR13RRRRLRLRRRRL boxR13RRRRLRLRRRRL = true := by decide +kernel

theorem areaR13RRRRLRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRRRRL boxR13RRRRLRLRRRRL).symm.trans geometryR13RRRRLRLRRRRL) hit

def boxR13RRRRLRLRRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13RRRRLRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13RRRRLRLRRRRR : EfficientHigh.check ruleR13RRRRLRLRRRRR boxR13RRRRLRLRRRRR = true := by decide +kernel

theorem areaR13RRRRLRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRLRRRRR boxR13RRRRLRLRRRRR).symm.trans geometryR13RRRRLRLRRRRR) hit

theorem areaR13RRRRLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRRRR 8 hit with left | right
  · exact areaR13RRRRLRLRRRRL p w left
  · exact areaR13RRRRLRLRRRRR p w right

theorem areaR13RRRRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRRR 7 hit with left | right
  · exact areaR13RRRRLRLRRRL p w left
  · exact areaR13RRRRLRLRRRR p w right

theorem areaR13RRRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLRR 5 hit with left | right
  · exact areaR13RRRRLRLRRL p w left
  · exact areaR13RRRRLRLRRR p w right

theorem areaR13RRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRLR 3 hit with left | right
  · exact areaR13RRRRLRLRL p w left
  · exact areaR13RRRRLRLRR p w right

theorem areaR13RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLRL 2 hit with left | right
  · exact areaR13RRRRLRLL p w left
  · exact areaR13RRRRLRLR p w right

def boxR13RRRRLRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRLRR : EfficientHigh.check ruleR13RRRRLRR boxR13RRRRLRR = true := by decide +kernel

theorem areaR13RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRLRR boxR13RRRRLRR).symm.trans geometryR13RRRRLRR) hit

theorem areaR13RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRLR 1 hit with left | right
  · exact areaR13RRRRLRL p w left
  · exact areaR13RRRRLRR p w right

theorem areaR13RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRRL 0 hit with left | right
  · exact areaR13RRRRLL p w left
  · exact areaR13RRRRLR p w right

def boxR13RRRRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRRR : EfficientHigh.check ruleR13RRRRR boxR13RRRRR = true := by decide +kernel

theorem areaR13RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRRR boxR13RRRRR).symm.trans geometryR13RRRRR) hit

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRR 6 hit with left | right
  · exact areaR13RRRRL p w left
  · exact areaR13RRRRR p w right

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 5 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (768,23508,9,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-317219146233170),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,23508,10,0) = some boxR14 := by native_decide

def boxR15 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,-3767261088295421),(-19037877553598949,-16318180760227671),(-10875056751841770,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,23563,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B015
