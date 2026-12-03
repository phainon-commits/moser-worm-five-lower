import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0577B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨26815724754891008,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨45241869283036928,[2, 1, 3, 8, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (577,586,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨22264405429499136,[6, 2, 7, 1, 3, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30241299217016320,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4726429749817600,[2, 1, 8, 4, 5, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14825459641594880,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (577,589,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(6119317785085375,6289298834671080),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-4305441243766195,-3388495389266634),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (577,598,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(6119317785085375,6289298834671080),(-3767261088295421,-3498171010560034),(-1359848396685640,0),(-4305441243766195,-3345229848078441),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (577,598,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(6119317785085375,6799241983428195),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-4305441243766195,-2847363034168126),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (577,598,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-5650891632443131,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨3647283495522304,[2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨62224109071700736,[7, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨6186201470704896,[2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (577,727,9,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-5650891632443131,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨10358800565245952,[7, 1, 11, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨61698793472681984,[7, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (577,727,10,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨32024255199945472,[3, 4, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨40033338837982464,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (577,757,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08LLL : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4305441243766195,-4170896204898502),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08LLLL : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4305441243766195,-4170896204898502),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR08LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLLL : EfficientHigh.check ruleR08LLLL boxR08LLLL = true := by decide +kernel

theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLL boxR08LLLL).symm.trans geometryR08LLLL) hit

def boxR08LLLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR08LLLRL : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2379734694199870),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR08LLLRLL : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2379734694199870),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR08LLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LLLRLL : EfficientHigh.check ruleR08LLLRLL boxR08LLLRLL = true := by decide +kernel

theorem areaR08LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLRLL boxR08LLLRLL).symm.trans geometryR08LLLRLL) hit

def boxR08LLLRLR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2379734694199870),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR08LLLRLRL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2549715743785575),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR08LLLRLRLL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2549715743785575),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08LLLRLRLL : FullHigh.Rule := .corner [⟨⟨10413608326754048,[9, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨28875197034227968,[0, 2, 7, 1, 3, 8, 4, 5]⟩,.terminal⟩,⟨⟨32768788676945920,[2, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR08LLLRLRLL : EfficientHigh.check ruleR08LLLRLRLL boxR08LLLRLRLL = true := by decide +kernel

theorem areaR08LLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLRLRLL boxR08LLLRLRLL).symm.trans geometryR08LLLRLRLL) hit

def boxR08LLLRLRLR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2549715743785575),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR08LLLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LLLRLRLR : EfficientHigh.check ruleR08LLLRLRLR boxR08LLLRLRLR = true := by decide +kernel

theorem areaR08LLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLRLRLR boxR08LLLRLRLR).symm.trans geometryR08LLLRLRLR) hit

theorem areaR08LLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLRLRL 8 hit with left | right
  · exact areaR08LLLRLRLL p w left
  · exact areaR08LLLRLRLR p w right

def boxR08LLLRLRR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2549715743785575,-2379734694199870),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR08LLLRLRR : FullHigh.Rule := .corner [⟨⟨23424327782493696,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17471429825634816,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13529213643464192,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8415017184229120,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4734977488820992,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4482628113285120,[2, 1, 3, 4, 5, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) (.branch (1,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done) .done)

theorem geometryR08LLLRLRR : EfficientHigh.check ruleR08LLLRLRR boxR08LLLRLRR = true := by decide +kernel

theorem areaR08LLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLRLRR boxR08LLLRLRR).symm.trans geometryR08LLLRLRR) hit

theorem areaR08LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLRLR 5 hit with left | right
  · exact areaR08LLLRLRL p w left
  · exact areaR08LLLRLRR p w right

theorem areaR08LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLRL 0 hit with left | right
  · exact areaR08LLLRLL p w left
  · exact areaR08LLLRLR p w right

def boxR08LLLRR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2379734694199870,-2039772595028460),(-4305441243766195,-4170896204898502),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR08LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLLRR : EfficientHigh.check ruleR08LLLRR boxR08LLLRR = true := by decide +kernel

theorem areaR08LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLRR boxR08LLLRR).symm.trans geometryR08LLLRR) hit

theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLR 5 hit with left | right
  · exact areaR08LLLRL p w left
  · exact areaR08LLLRR p w right

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 7 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right

def boxR08LLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4170896204898502,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨23424327782493696,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17471429825634816,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13529213643464192,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8415017184229120,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4734977488820992,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4482628113285120,[2, 1, 3, 4, 5, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,3) (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done) .done)

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(62489100142917890,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨23424327782493696,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17471429825634816,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13529213643464192,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8415017184229120,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4734977488820992,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4482628113285120,[2, 1, 3, 4, 5, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨23424327782493696,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17471429825634816,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13529213643464192,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8415017184229120,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4734977488820992,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4482628113285120,[2, 1, 3, 4, 5, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (577,777,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨18870104744561408,[0, 2, 7, 1, 3, 8, 4, 5]⟩,.terminal⟩,⟨⟨42353490497911296,[0, 2, 1, 3, 4, 5]⟩,.terminal⟩,⟨⟨1722902351976960,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨9111096443478272,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨23424327782493696,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17471429825634816,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13529213643464192,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8415017184229120,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4734977488820992,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4482628113285120,[2, 1, 3, 4, 5, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (577,777,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (577,827,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3094535893956954,-2959990855089260),(-5439393586742557,-4759469388399738),(-4305441243766195,-3631529801285876),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))))

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (577,828,7,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-3094535893956954),(-5439393586742557,-4759469388399738),(-4305441243766195,-3638109380197480),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (577,828,8,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,61899580330248853),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(849905247928524,1019886297514229),(-3229080932824647,-3094535893956954),(-4079545190056918,-2719696793371279),(-4305441243766195,-3868889677774632),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (577,839,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(0,339962099171409),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-4036351166030808),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨2817580025529600,[3, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨17070412310927104,[1, 3, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨31555544065539328,[8, 5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20614057635931904,[8, 4, 12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (577,849,9,0) = some boxR14 := by native_decide

def boxR15 : Box := [(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(339962099171409,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2447255316937187),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (577,855,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0577B001
