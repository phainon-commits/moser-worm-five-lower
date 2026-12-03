import Dec03.DirectRoute
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.MixedMoreP0513R01
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,4421398595017775),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def boxWholeL : Box := [(60131020892241743,61310060517579817),(330720614907329582,331604894626333137),(3537118876014220,4421398595017775),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def ruleWholeL : FullHigh.Rule := .corner [⟨⟨27981051564578816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15790792804171008,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨28285749669178112,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryWholeL : EfficientHigh.check ruleWholeL boxWholeL = true := by decide +kernel

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeL boxWholeL).symm.trans geometryWholeL) hit

def boxWholeR : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,4421398595017775),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def boxWholeRL : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def boxWholeRLL : Box := [(60131020892241743,61310060517579817),(331604894626333137,332047034485834914),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def ruleWholeRLL : FullHigh.Rule := .corner [⟨⟨15757492912070912,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨22388192685661696,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14281728838479104,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨19630179601716224,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryWholeRLL : EfficientHigh.check ruleWholeRLL boxWholeRLL = true := by decide +kernel

theorem areaWholeRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLL boxWholeRLL).symm.trans geometryWholeRLL) hit

def boxWholeRLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2209753644614165,-2124763119821313),(-538180155470775,0)]

def ruleWholeRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryWholeRLRLL : EfficientHigh.check ruleWholeRLRLL boxWholeRLRLL = true := by decide +kernel

theorem areaWholeRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLL boxWholeRLRLL).symm.trans geometryWholeRLRLL) hit

def boxWholeRLRLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRLRL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRLRLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRLRLLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6799241983428197,-6459279884256787),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def ruleWholeRLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryWholeRLRLRLLL : EfficientHigh.check ruleWholeRLRLRLLL boxWholeRLRLRLLL = true := by decide +kernel

theorem areaWholeRLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLLL boxWholeRLRLRLLL).symm.trans geometryWholeRLRLRLLL) hit

def boxWholeRLRLRLLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRLRLLRL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRLRLLRLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def boxWholeRLRLRLLRLLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2421810699618486),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleWholeRLRLRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRLLRLLL : EfficientHigh.check ruleWholeRLRLRLLRLLL boxWholeRLRLRLLRLLL = true := by decide +kernel

theorem areaWholeRLRLRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLLRLLL boxWholeRLRLRLLRLLL).symm.trans geometryWholeRLRLRLLRLLL) hit

def boxWholeRLRLRLLRLLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2421810699618486,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleWholeRLRLRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRLLRLLR : EfficientHigh.check ruleWholeRLRLRLLRLLR boxWholeRLRLRLLRLLR = true := by decide +kernel

theorem areaWholeRLRLRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLLRLLR boxWholeRLRLRLLRLLR).symm.trans geometryWholeRLRLRLLRLLR) hit

theorem areaWholeRLRLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRLLRLL 4 hit with left | right
  · exact areaWholeRLRLRLLRLLL p w left
  · exact areaWholeRLRLRLLRLLR p w right

def boxWholeRLRLRLLRLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2082267857424887,-2039772595028460),(-538180155470775,0)]

def ruleWholeRLRLRLLRLR : FullHigh.Rule := .corner [⟨⟨21094351063799040,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨36834124817315072,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨14129118156813824,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRLLRLR : EfficientHigh.check ruleWholeRLRLRLLRLR boxWholeRLRLRLLRLR = true := by decide +kernel

theorem areaWholeRLRLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLLRLR boxWholeRLRLRLLRLR).symm.trans geometryWholeRLRLRLLRLR) hit

theorem areaWholeRLRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRLLRL 7 hit with left | right
  · exact areaWholeRLRLRLLRLL p w left
  · exact areaWholeRLRLRLLRLR p w right

def boxWholeRLRLRLLRR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRLRLLRRL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def boxWholeRLRLRLLRRLL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def boxWholeRLRLRLLRRLLL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2690900777353873,-2421810699618486),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleWholeRLRLRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRLLRRLLL : EfficientHigh.check ruleWholeRLRLRLLRRLLL boxWholeRLRLRLLRRLLL = true := by decide +kernel

theorem areaWholeRLRLRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLLRRLLL boxWholeRLRLRLLRRLLL).symm.trans geometryWholeRLRLRLLRRLLL) hit

def boxWholeRLRLRLLRRLLR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2421810699618486,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleWholeRLRLRLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done .done))) .done) .done)

theorem geometryWholeRLRLRLLRRLLR : EfficientHigh.check ruleWholeRLRLRLLRRLLR boxWholeRLRLRLLRRLLR = true := by decide +kernel

theorem areaWholeRLRLRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLLRRLLR boxWholeRLRLRLLRRLLR).symm.trans geometryWholeRLRLRLLRRLLR) hit

theorem areaWholeRLRLRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRLLRRLL 4 hit with left | right
  · exact areaWholeRLRLRLLRRLLL p w left
  · exact areaWholeRLRLRLLRRLLR p w right

def boxWholeRLRLRLLRRLR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2549715743785575,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleWholeRLRLRLLRRLR : FullHigh.Rule := .corner [⟨⟨11009802692842752,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨25655466646607616,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨35392324698477568,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRLLRRLR : EfficientHigh.check ruleWholeRLRLRLLRRLR boxWholeRLRLRLLRRLR = true := by decide +kernel

theorem areaWholeRLRLRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLLRRLR boxWholeRLRLRLLRRLR).symm.trans geometryWholeRLRLRLLRRLR) hit

theorem areaWholeRLRLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRLLRRL 3 hit with left | right
  · exact areaWholeRLRLRLLRRLL p w left
  · exact areaWholeRLRLRLLRRLR p w right

def boxWholeRLRLRLLRRR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2082267857424887,-2039772595028460),(-538180155470775,0)]

def ruleWholeRLRLRLLRRR : FullHigh.Rule := .corner [⟨⟨21067341470037760,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨36787750202633984,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨14202502365256192,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRLLRRR : EfficientHigh.check ruleWholeRLRLRLLRRR boxWholeRLRLRLLRRR = true := by decide +kernel

theorem areaWholeRLRLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLLRRR boxWholeRLRLRLLRRR).symm.trans geometryWholeRLRLRLLRRR) hit

theorem areaWholeRLRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRLLRR 7 hit with left | right
  · exact areaWholeRLRLRLLRRL p w left
  · exact areaWholeRLRLRLLRRR p w right

theorem areaWholeRLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRLLR 1 hit with left | right
  · exact areaWholeRLRLRLLRL p w left
  · exact areaWholeRLRLRLLRR p w right

theorem areaWholeRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRLL 5 hit with left | right
  · exact areaWholeRLRLRLLL p w left
  · exact areaWholeRLRLRLLR p w right

def boxWholeRLRLRLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3758188805765108,3979258735515997),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxWholeRLRLRLRL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3758188805765108,3979258735515997),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6799241983428197,-6459279884256787),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def ruleWholeRLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryWholeRLRLRLRL : EfficientHigh.check ruleWholeRLRLRLRL boxWholeRLRLRLRL = true := by decide +kernel

theorem areaWholeRLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLRL boxWholeRLRLRLRL).symm.trans geometryWholeRLRLRLRL) hit

def boxWholeRLRLRLRR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3758188805765108,3979258735515997),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6459279884256787,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def ruleWholeRLRLRLRR : FullHigh.Rule := .corner [⟨⟨14933736057490432,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨13702003713281024,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨43421854267156480,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done) .done)

theorem geometryWholeRLRLRLRR : EfficientHigh.check ruleWholeRLRLRLRR boxWholeRLRLRLRR = true := by decide +kernel

theorem areaWholeRLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRLRR boxWholeRLRLRLRR).symm.trans geometryWholeRLRLRLRR) hit

theorem areaWholeRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRLR 5 hit with left | right
  · exact areaWholeRLRLRLRL p w left
  · exact areaWholeRLRLRLRR p w right

theorem areaWholeRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLRL 2 hit with left | right
  · exact areaWholeRLRLRLL p w left
  · exact areaWholeRLRLRLR p w right

def boxWholeRLRLRR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2379734694199870,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def ruleWholeRLRLRR : FullHigh.Rule := .corner [⟨⟨12541226011482624,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨27138393153050880,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨32377974873394432,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryWholeRLRLRR : EfficientHigh.check ruleWholeRLRLRR boxWholeRLRLRR = true := by decide +kernel

theorem areaWholeRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRLRR boxWholeRLRLRR).symm.trans geometryWholeRLRLRR) hit

theorem areaWholeRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRLR 3 hit with left | right
  · exact areaWholeRLRLRL p w left
  · exact areaWholeRLRLRR p w right

theorem areaWholeRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLRL 7 hit with left | right
  · exact areaWholeRLRLL p w left
  · exact areaWholeRLRLR p w right

def boxWholeRLRR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-2690900777353873,-2152720621883098),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def ruleWholeRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryWholeRLRR : EfficientHigh.check ruleWholeRLRR boxWholeRLRR = true := by decide +kernel

theorem areaWholeRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRLRR boxWholeRLRR).symm.trans geometryWholeRLRR) hit

theorem areaWholeRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRLR 6 hit with left | right
  · exact areaWholeRLRL p w left
  · exact areaWholeRLRR p w right

theorem areaWholeRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeRL 1 hit with left | right
  · exact areaWholeRLL p w left
  · exact areaWholeRLR p w right

def boxWholeRR : Box := [(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3979258735515997,4421398595017775),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def ruleWholeRR : FullHigh.Rule := .corner [⟨⟨27981051564578816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15790792804171008,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨28285749669178112,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryWholeRR : EfficientHigh.check ruleWholeRR boxWholeRR = true := by decide +kernel

theorem areaWholeRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeRR boxWholeRR).symm.trans geometryWholeRR) hit

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeR 2 hit with left | right
  · exact areaWholeRL p w left
  · exact areaWholeRR p w right

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 1 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : tailAdaptiveView.lookup (513,7714,1,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.MixedMoreP0513R01
