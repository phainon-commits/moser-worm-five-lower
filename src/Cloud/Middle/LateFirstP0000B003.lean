import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-13208288131973340,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (0,6032,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-17821064381798522,-16318180760227671),(-12916323731298583,-12170358297660039),(-16318180760227671,-14792084505313440),(-15946416177035610,-15069044353181680),(-4323296394992853,-2719696793371279),(-3229080932824647,-2312067344186690)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (0,6084,9,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-9955761819776573),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (0,6094,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12671717743153373,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (0,6101,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3498171010560034)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨59463806379133184,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR04RL : Box := [(63668139768255964,64847179393594037),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def boxR04RRL : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,6632097892526662),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨39165919586111488,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨32891674451816448,[9, 5, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (0,6123,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16288343151688445,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done)))

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (0,6123,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,5305678314021330),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨59463806379133184,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3767261088295421)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR06RRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,6189958033024885),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨59463806379133184,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12593787658794752,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def boxR06RRRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨39478722413765376,[9, 2, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨32578871624162560,[9, 5, 6, 10, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(63668139768255964,66026219018932111),(38908307636156421,42445426512170641),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16146135328126773,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 1 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (0,6123,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨21159355778535424,[9, 2, 10, 1, 11, 12, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18631784554751744,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30073207928475648,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2193245776165120,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨21159355778535424,[9, 2, 10, 1, 11, 12, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18631784554751744,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30073207928475648,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2193245776165120,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(62489100142917890,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(62489100142917890,63078619955586927),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨21159355778535424,[9, 2, 10, 1, 11, 12, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18631784554751744,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30073207928475648,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2193245776165120,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(63078619955586927,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR07RRRL : Box := [(63078619955586927,63668139768255964),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(63078619955586927,63668139768255964),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := by decide +kernel

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 1 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : stationaryView.lookup (0,6124,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-16318180760227671,-13650554585748049),(-16575392503873875,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (0,6124,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-14713379598225514,-12916323731298583),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (0,6211,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-14973165239130754,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨30937603511192320,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨16143085093828352,[9, 2, 1, 12, 0]⟩,.terminal⟩,⟨⟨8837394709964288,[9, 5, 6, 1, 4, 0]⟩,.terminal⟩,⟨⟨16139510722942976,[9, 2, 6, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (0,6211,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63078619955586927,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12378143575827809,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(63078619955586927,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12378143575827809,-12109053498092422),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨52774103563747584,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19283490474180352,[12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(63078619955586927,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(63078619955586927,63373379861921445),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(63078619955586927,63373379861921445),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-3229080932824647,-2690900777353873)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨52774103563747584,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19283490474180352,[12, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(63078619955586927,63373379861921445),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨50004425256400640,[9, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨20020677412474624,[12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2032491369052672,[9, 2, 1, 11, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(63373379861921445,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(63373379861921445,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-3229080932824647,-2690900777353873)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(63373379861921445,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13426554187193925),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]

def boxR11RRRL : Box := [(63373379861921445,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-14247799270187803),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨50651617081594880,[9, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨17552648110482432,[12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3853328845850624,[12, 0, 9, 5, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(63373379861921445,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-12109053498092422,-11839963420357035),(-16318180760227671,-14958332363542032),(-14247799270187803,-13426554187193925),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := by decide +kernel

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 6 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (0,6217,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(42445426512170641,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(42445426512170641,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨46030706527308800,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨26026887510619136,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(56593902016227524,61310060517579817),(42445426512170641,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(56593902016227524,58951981266903670),(42445426512170641,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨46030706527308800,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨26026887510619136,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(58951981266903670,61310060517579817),(42445426512170641,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(58951981266903670,61310060517579817),(42445426512170641,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,-2690900777353873)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨46030706527308800,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨26026887510619136,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(58951981266903670,61310060517579817),(42445426512170641,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def boxR12RRRL : Box := [(58951981266903670,61310060517579817),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def boxR12RRRLL : Box := [(58951981266903670,60131020892241743),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR12RRRLL : FullHigh.Rule := .corner [⟨⟨46030706527308800,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨26026887510619136,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRLL : EfficientHigh.check ruleR12RRRLL boxR12RRRLL = true := by decide +kernel

theorem areaR12RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLL boxR12RRRLL).symm.trans geometryR12RRRLL) hit

def boxR12RRRLR : Box := [(60131020892241743,61310060517579817),(42445426512170641,49519664264199081),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def boxR12RRRLRL : Box := [(60131020892241743,61310060517579817),(42445426512170641,49519664264199081),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR12RRRLRL : FullHigh.Rule := .corner [⟨⟨46030706527308800,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨26026887510619136,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRLRL : EfficientHigh.check ruleR12RRRLRL boxR12RRRLRL = true := by decide +kernel

theorem areaR12RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRL boxR12RRRLRL).symm.trans geometryR12RRRLRL) hit

def boxR12RRRLRR : Box := [(60131020892241743,61310060517579817),(42445426512170641,49519664264199081),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def boxR12RRRLRRL : Box := [(60131020892241743,61310060517579817),(42445426512170641,49519664264199081),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR12RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRLRRL : EfficientHigh.check ruleR12RRRLRRL boxR12RRRLRRL = true := by decide +kernel

theorem areaR12RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRRL boxR12RRRLRRL).symm.trans geometryR12RRRLRRL) hit

def boxR12RRRLRRR : Box := [(60131020892241743,61310060517579817),(42445426512170641,49519664264199081),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR12RRRLRRR : FullHigh.Rule := .corner [⟨⟨46030706527308800,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨26026887510619136,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRLRRR : EfficientHigh.check ruleR12RRRLRRR boxR12RRRLRRR = true := by decide +kernel

theorem areaR12RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRRR boxR12RRRLRRR).symm.trans geometryR12RRRLRRR) hit

theorem areaR12RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLRR 4 hit with left | right
  · exact areaR12RRRLRRL p w left
  · exact areaR12RRRLRRR p w right

theorem areaR12RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLR 2 hit with left | right
  · exact areaR12RRRLRL p w left
  · exact areaR12RRRLRR p w right

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRL 0 hit with left | right
  · exact areaR12RRRLL p w left
  · exact areaR12RRRLR p w right

def boxR12RRRR : Box := [(58951981266903670,61310060517579817),(49519664264199081,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def boxR12RRRRL : Box := [(58951981266903670,60131020892241743),(49519664264199081,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR12RRRRL : FullHigh.Rule := .corner [⟨⟨46030706527308800,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨26026887510619136,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRRL : EfficientHigh.check ruleR12RRRRL boxR12RRRRL = true := by decide +kernel

theorem areaR12RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRL boxR12RRRRL).symm.trans geometryR12RRRRL) hit

def boxR12RRRRR : Box := [(60131020892241743,61310060517579817),(49519664264199081,56593902016227522),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]

def ruleR12RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 10, 1, 7, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRRR : EfficientHigh.check ruleR12RRRRR boxR12RRRRR = true := by decide +kernel

theorem areaR12RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRR boxR12RRRRR).symm.trans geometryR12RRRRR) hit

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRR 0 hit with left | right
  · exact areaR12RRRRL p w left
  · exact areaR12RRRRR p w right

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 1 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (0,6531,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-8610882487532389,-5795622552660039),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 7, 4, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (0,6731,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-6111781011108971),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 10, 1, 7, 4, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (0,6731,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,57772941641565597),(21222713256085320,28296951008113761),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RL : Box := [(57772941641565597,58362461454234633),(21222713256085320,28296951008113761),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (0,6748,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0000B003
