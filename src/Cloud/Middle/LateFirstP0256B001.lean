import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0256B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-18981726313156923,-16318180760227671),(-15069044353181680,-13836816981152629),(-4419507289228328,-4079545190056918),(-3229080932824647,-2177718842406735)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (256,5635,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3767261088295421,-3498171010560034)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨58617098026897920,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13218942890274304,[9, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨221553120755712,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RL : Box := [(63668139768255964,64847179393594037),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨58617098026897920,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13218942890274304,[9, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨221553120755712,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(64847179393594037,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RRL : Box := [(64847179393594037,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,6632097892526662),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨58617098026897920,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13218942890274304,[9, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨221553120755712,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(64847179393594037,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RRRL : Box := [(64847179393594037,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-14958332363542032),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RRRLL : Box := [(64847179393594037,65436699206263074),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-14958332363542032),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨58617098026897920,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13218942890274304,[9, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨221553120755712,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-14958332363542032),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RRRLRL : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-18357953355256130),(-12916323731298583,-10763603109415486),(-16318180760227671,-14958332363542032),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRRLRL : FullHigh.Rule := .corner [⟨⟨34289887408477952,[9, 8, 2, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨29413720126651136,[9, 2, 10, 1, 12, 4, 0]⟩,.terminal⟩,⟨⟨8353986502798848,[9, 8, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RRRLRL : EfficientHigh.check ruleR01RRRLRL boxR01RRRLRL = true := by decide +kernel

theorem areaR01RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRL boxR01RRRLRL).symm.trans geometryR01RRRLRL) hit

def boxR01RRRLRR : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-14958332363542032),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRLRR : EfficientHigh.check ruleR01RRRLRR boxR01RRRLRR = true := by decide +kernel

theorem areaR01RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLRR boxR01RRRLRR).symm.trans geometryR01RRRLRR) hit

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLR 3 hit with left | right
  · exact areaR01RRRLRL p w left
  · exact areaR01RRRLRR p w right

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 0 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(64847179393594037,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RRRRL : Box := [(64847179393594037,65436699206263074),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨58617098026897920,[9, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13218942890274304,[9, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨221553120755712,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := by decide +kernel

theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit

def boxR01RRRRR : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RRRRRL : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-19037877553598949,-18357953355256130),(-12916323731298583,-10763603109415486),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRRRRL : FullHigh.Rule := .corner [⟨⟨31600358651891712,[9, 8, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨40457235386036224,[9, 2, 10, 1, 12, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01RRRRRL : EfficientHigh.check ruleR01RRRRRL boxR01RRRRRL = true := by decide +kernel

theorem areaR01RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRL boxR01RRRRRL).symm.trans geometryR01RRRRRL) hit

def boxR01RRRRRR : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RRRRRRL : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-18357953355256130,-18017991256084720),(-12916323731298583,-10763603109415486),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRRRRRL : FullHigh.Rule := .corner [⟨⟨31600358651891712,[9, 8, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨40457235386036224,[9, 2, 10, 1, 12, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done))))

theorem geometryR01RRRRRRL : EfficientHigh.check ruleR01RRRRRRL boxR01RRRRRRL = true := by decide +kernel

theorem areaR01RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRL boxR01RRRRRRL).symm.trans geometryR01RRRRRRL) hit

def boxR01RRRRRRR : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-18017991256084720,-17678029156913310),(-12916323731298583,-10763603109415486),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def boxR01RRRRRRRL : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-18017991256084720,-17678029156913310),(-12916323731298583,-11839963420357035),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 6, 12, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RRRRRRRL : EfficientHigh.check ruleR01RRRRRRRL boxR01RRRRRRRL = true := by decide +kernel

theorem areaR01RRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRRL boxR01RRRRRRRL).symm.trans geometryR01RRRRRRRL) hit

def boxR01RRRRRRRR : Box := [(65436699206263074,66026219018932111),(155633230544625685,159170349420639905),(6632097892526662,7074237752028440),(-18017991256084720,-17678029156913310),(-11839963420357035,-10763603109415486),(-14958332363542032,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]

def ruleR01RRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RRRRRRRR : EfficientHigh.check ruleR01RRRRRRRR boxR01RRRRRRRR = true := by decide +kernel

theorem areaR01RRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRRRRR boxR01RRRRRRRR).symm.trans geometryR01RRRRRRRR) hit

theorem areaR01RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRRR 4 hit with left | right
  · exact areaR01RRRRRRRL p w left
  · exact areaR01RRRRRRRR p w right

theorem areaR01RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRRR 3 hit with left | right
  · exact areaR01RRRRRRL p w left
  · exact areaR01RRRRRRR p w right

theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRR 3 hit with left | right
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
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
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

theorem source_R01 : stationaryView.lookup (256,5725,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-16676820052665722,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (256,5762,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-16511526417126179,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (256,5762,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-14614771663088371,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (256,5807,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-10739034352152314,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5327337542830115),(-3059658892542689,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 6, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (256,6139,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9822218201322021),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 6, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (256,6405,17,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15438552813104413,-10878787173485114),(-12916323731298583,-10873003830987629),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,57772941641565597),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15438552813104413,-10878787173485114),(-12916323731298583,-10873003830987629),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15438552813104413,-10878787173485114),(-12916323731298583,-10873003830987629),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 6, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (256,6405,18,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11741361249827415,-11301783264886261),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)]

def boxR08L : Box := [(57772941641565597,58362461454234633),(148558992792597245,155633230544625685),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11741361249827415,-11301783264886261),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(58362461454234633,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11741361249827415,-11301783264886261),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)]

def boxR08RL : Box := [(58362461454234633,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11741361249827415,-11521572257356838),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done))))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(58362461454234633,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11521572257356838,-11301783264886261),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)]

def boxR08RRL : Box := [(58362461454234633,58951981266903670),(148558992792597245,152096111668611465),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11521572257356838,-11301783264886261),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(58362461454234633,58951981266903670),(152096111668611465,155633230544625685),(0,7074237752028440),(-14714252215689313,-13598483966856393),(-11521572257356838,-11301783264886261),(-10878787173485114,-9754815527858944),(-13902405244397833,-13229754089237238),(-5439393586742557,-2719696793371279),(-2152720621883098,-687021601139577)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (256,6412,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16274231392472057,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def boxR09L : Box := [(57772941641565597,58362461454234633),(148558992792597245,155633230544625685),(0,7074237752028440),(-16274231392472057,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(58362461454234633,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16274231392472057,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def boxR09RL : Box := [(58362461454234633,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16274231392472057,-13598483966856393),(-12378143575827809,-12109053498092422),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(58362461454234633,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16274231392472057,-13598483966856393),(-12109053498092422,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def boxR09RRL : Box := [(58362461454234633,58951981266903670),(148558992792597245,152096111668611465),(0,7074237752028440),(-16274231392472057,-13598483966856393),(-12109053498092422,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(58362461454234633,58951981266903670),(152096111668611465,155633230544625685),(0,7074237752028440),(-16274231392472057,-13598483966856393),(-12109053498092422,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def boxR09RRRL : Box := [(58362461454234633,58951981266903670),(152096111668611465,155633230544625685),(0,3537118876014220),(-16274231392472057,-13598483966856393),(-12109053498092422,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := by decide +kernel

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit

def boxR09RRRR : Box := [(58362461454234633,58951981266903670),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-16274231392472057,-13598483966856393),(-12109053498092422,-11839963420357035),(-10878787173485114,-8178610422050739),(-14497249330092212,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-641971193347065)]

def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := by decide +kernel

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 2 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (256,6412,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11297653644171946),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 12, 4]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (256,6505,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-15550997247448719,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8926347751926675),(-13987168753992469,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (256,6541,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-14544792210062497,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (256,6541,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,57772941641565597),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RL : Box := [(57772941641565597,58362461454234633),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(58362461454234633,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLLL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLLLL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RRLLLLL : EfficientHigh.check ruleR13RRLLLLL boxR13RRLLLLL = true := by decide +kernel

theorem areaR13RRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLLL boxR13RRLLLLL).symm.trans geometryR13RRLLLLL) hit

def boxR13RRLLLLR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLLLRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RRLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLLLLRL : EfficientHigh.check ruleR13RRLLLLRL boxR13RRLLLLRL = true := by decide +kernel

theorem areaR13RRLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLLRL boxR13RRLLLLRL).symm.trans geometryR13RRLLLLRL) hit

def boxR13RRLLLLRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLLLLRR : EfficientHigh.check ruleR13RRLLLLRR boxR13RRLLLLRR = true := by decide +kernel

theorem areaR13RRLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLLRR boxR13RRLLLLRR).symm.trans geometryR13RRLLLLRR) hit

theorem areaR13RRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLLLR 8 hit with left | right
  · exact areaR13RRLLLLRL p w left
  · exact areaR13RRLLLLRR p w right

theorem areaR13RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLLL 7 hit with left | right
  · exact areaR13RRLLLLL p w left
  · exact areaR13RRLLLLR p w right

def boxR13RRLLLR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLLRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RRLLLRL : EfficientHigh.check ruleR13RRLLLRL boxR13RRLLLRL = true := by decide +kernel

theorem areaR13RRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLRL boxR13RRLLLRL).symm.trans geometryR13RRLLLRL) hit

def boxR13RRLLLRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLLRRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RRLLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLLLRRL : EfficientHigh.check ruleR13RRLLLRRL boxR13RRLLLRRL = true := by decide +kernel

theorem areaR13RRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLRRL boxR13RRLLLRRL).symm.trans geometryR13RRLLLRRL) hit

def boxR13RRLLLRRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRLLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLLLRRR : EfficientHigh.check ruleR13RRLLLRRR boxR13RRLLLRRR = true := by decide +kernel

theorem areaR13RRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLLRRR boxR13RRLLLRRR).symm.trans geometryR13RRLLLRRR) hit

theorem areaR13RRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLLRR 8 hit with left | right
  · exact areaR13RRLLLRRL p w left
  · exact areaR13RRLLLRRR p w right

theorem areaR13RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLLR 7 hit with left | right
  · exact areaR13RRLLLRL p w left
  · exact areaR13RRLLLRR p w right

theorem areaR13RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLL 3 hit with left | right
  · exact areaR13RRLLLL p w left
  · exact areaR13RRLLLR p w right

def boxR13RRLLR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLRLL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLLRLL : EfficientHigh.check ruleR13RRLLRLL boxR13RRLLRLL = true := by decide +kernel

theorem areaR13RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLL boxR13RRLLRLL).symm.trans geometryR13RRLLRLL) hit

def boxR13RRLLRLR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLRLRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR13RRLLRLRLL : Box := [(58362461454234633,58657221360569151),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RRLLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLLRLRLL : EfficientHigh.check ruleR13RRLLRLRLL boxR13RRLLRLRLL = true := by decide +kernel

theorem areaR13RRLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRLL boxR13RRLLRLRLL).symm.trans geometryR13RRLLRLRLL) hit

def boxR13RRLLRLRLR : Box := [(58657221360569151,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR13RRLLRLRLRL : Box := [(58657221360569151,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-13937909462132201),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RRLLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLRLRLRL : EfficientHigh.check ruleR13RRLLRLRLRL boxR13RRLLRLRLRL = true := by decide +kernel

theorem areaR13RRLLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRLRL boxR13RRLLRLRLRL).symm.trans geometryR13RRLLRLRLRL) hit

def boxR13RRLLRLRLRR : Box := [(58657221360569151,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-13937909462132201,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RRLLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLLRLRLRR : EfficientHigh.check ruleR13RRLLRLRLRR boxR13RRLLRLRLRR = true := by decide +kernel

theorem areaR13RRLLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRLRR boxR13RRLLRLRLRR).symm.trans geometryR13RRLLRLRLRR) hit

theorem areaR13RRLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRLRLR 6 hit with left | right
  · exact areaR13RRLLRLRLRL p w left
  · exact areaR13RRLLRLRLRR p w right

theorem areaR13RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRLRL 0 hit with left | right
  · exact areaR13RRLLRLRLL p w left
  · exact areaR13RRLLRLRLR p w right

def boxR13RRLLRLRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLLRLRR : EfficientHigh.check ruleR13RRLLRLRR boxR13RRLLRLRR = true := by decide +kernel

theorem areaR13RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRLRR boxR13RRLLRLRR).symm.trans geometryR13RRLLRLRR) hit

theorem areaR13RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRLR 8 hit with left | right
  · exact areaR13RRLLRLRL p w left
  · exact areaR13RRLLRLRR p w right

theorem areaR13RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRL 7 hit with left | right
  · exact areaR13RRLLRLL p w left
  · exact areaR13RRLLRLR p w right

def boxR13RRLLRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLRRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLLRRL : EfficientHigh.check ruleR13RRLLRRL boxR13RRLLRRL = true := by decide +kernel

theorem areaR13RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRL boxR13RRLLRRL).symm.trans geometryR13RRLLRRL) hit

def boxR13RRLLRRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLLRRRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLRRRL : EfficientHigh.check ruleR13RRLLRRRL boxR13RRLLRRRL = true := by decide +kernel

theorem areaR13RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRRL boxR13RRLLRRRL).symm.trans geometryR13RRLLRRRL) hit

def boxR13RRLLRRRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLRRRR : EfficientHigh.check ruleR13RRLLRRRR boxR13RRLLRRRR = true := by decide +kernel

theorem areaR13RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRRR boxR13RRLLRRRR).symm.trans geometryR13RRLLRRRR) hit

theorem areaR13RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRRR 8 hit with left | right
  · exact areaR13RRLLRRRL p w left
  · exact areaR13RRLLRRRR p w right

theorem areaR13RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRR 7 hit with left | right
  · exact areaR13RRLLRRL p w left
  · exact areaR13RRLLRRR p w right

theorem areaR13RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLR 3 hit with left | right
  · exact areaR13RRLLRL p w left
  · exact areaR13RRLLRR p w right

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLL 2 hit with left | right
  · exact areaR13RRLLL p w left
  · exact areaR13RRLLR p w right

def boxR13RRLR : Box := [(58362461454234633,58951981266903670),(166244587172668345,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-9067586040560567),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 1 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLLL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLLLL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 12, 0]⟩,(.cut 1 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLLLL : EfficientHigh.check ruleR13RRRLLLL boxR13RRRLLLL = true := by decide +kernel

theorem areaR13RRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLLL boxR13RRRLLLL).symm.trans geometryR13RRRLLLL) hit

def boxR13RRRLLLR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLLLRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RRRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLLLRL : EfficientHigh.check ruleR13RRRLLLRL boxR13RRRLLLRL = true := by decide +kernel

theorem areaR13RRRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLLRL boxR13RRRLLLRL).symm.trans geometryR13RRRLLLRL) hit

def boxR13RRRLLLRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RRRLLLRR : EfficientHigh.check ruleR13RRRLLLRR boxR13RRRLLLRR = true := by decide +kernel

theorem areaR13RRRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLLRR boxR13RRRLLLRR).symm.trans geometryR13RRRLLLRR) hit

theorem areaR13RRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLLLR 8 hit with left | right
  · exact areaR13RRRLLLRL p w left
  · exact areaR13RRRLLLRR p w right

theorem areaR13RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLLL 7 hit with left | right
  · exact areaR13RRRLLLL p w left
  · exact areaR13RRRLLLR p w right

def boxR13RRRLLR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLLRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR13RRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13RRRLLRL : EfficientHigh.check ruleR13RRRLLRL boxR13RRRLLRL = true := by decide +kernel

theorem areaR13RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLRL boxR13RRRLLRL).symm.trans geometryR13RRRLLRL) hit

def boxR13RRRLLRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR13RRRLLRRL : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR13RRRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLLRRL : EfficientHigh.check ruleR13RRRLLRRL boxR13RRRLLRRL = true := by decide +kernel

theorem areaR13RRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLRRL boxR13RRRLLRRL).symm.trans geometryR13RRRLLRRL) hit

def boxR13RRRLLRRR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR13RRRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RRRLLRRR : EfficientHigh.check ruleR13RRRLLRRR boxR13RRRLLRRR = true := by decide +kernel

theorem areaR13RRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLLRRR boxR13RRRLLRRR).symm.trans geometryR13RRRLLRRR) hit

theorem areaR13RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLLRR 8 hit with left | right
  · exact areaR13RRRLLRRL p w left
  · exact areaR13RRRLLRRR p w right

theorem areaR13RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLLR 7 hit with left | right
  · exact areaR13RRRLLRL p w left
  · exact areaR13RRRLLRR p w right

theorem areaR13RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRLL 3 hit with left | right
  · exact areaR13RRRLLL p w left
  · exact areaR13RRRLLR p w right

def boxR13RRRLR : Box := [(58362461454234633,58951981266903670),(162707468296654125,166244587172668345),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRRLR : EfficientHigh.check ruleR13RRRLR boxR13RRRLR = true := by decide +kernel

theorem areaR13RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRLR boxR13RRRLR).symm.trans geometryR13RRRLR) hit

theorem areaR13RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRRL 2 hit with left | right
  · exact areaR13RRRLL p w left
  · exact areaR13RRRLR p w right

def boxR13RRRR : Box := [(58362461454234633,58951981266903670),(166244587172668345,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-9067586040560567,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 4, 12]⟩,(.cut 2 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RRRR : EfficientHigh.check ruleR13RRRR boxR13RRRR = true := by decide +kernel

theorem areaR13RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRRR boxR13RRRR).symm.trans geometryR13RRRR) hit

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRR 1 hit with left | right
  · exact areaR13RRRL p w left
  · exact areaR13RRRR p w right

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (256,6541,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-10940749498598328,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (256,6638,11,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995975652615121),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,57772941641565597),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995975652615121),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995975652615121),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995975652615121),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4995975652615121),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (256,6645,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0256B001
