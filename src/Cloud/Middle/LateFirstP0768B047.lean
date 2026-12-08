import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13866680530425708),(-7667173722031202,-7534522176590841),(-14784850643447973,-14278408165199213),(-9335045454942876,-8848711458958331),(-4079545190056918,-2719696793371279),(-1076360310941549,-862226758739038)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done
def boxR01 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-345568765455512)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done
def boxR02 : Box := [(71921417145622478,73100456770960552),(345311230270888240,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1614540466412324,-1076360310941549)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨15148703934616832,[11, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18064877395241216,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨29064303982789888,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9779708725280000,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩] .done
def boxR03 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8657871244604521),(-3059658892542689,-2719696793371279),(-1076360310941549,-123269646696623)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩] .done
def boxR04 : Box := [(71921417145622478,73100456770960552),(346195509989891795,346637649849393573),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(-8072702332061615,-7938157293193922),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-543003690815673)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR05 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def boxR05L : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7803612254326228),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-7803612254326228,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨29465002148993792,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨5809602807124992,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1635591071804160,[2, 1, 3, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35147398010004992,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)
def boxR06 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def boxR06L : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7803612254326228),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,.terminal⟩] .done
def boxR06R : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-7803612254326228,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨29465002148993792,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨5809602807124992,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1635591071804160,[2, 1, 3, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35147398010004992,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR07 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-158178668704238)]
def boxR07L : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7803612254326228),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-158178668704238)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR07R : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-7803612254326228,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-158178668704238)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨29465002148993792,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨5809602807124992,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1635591071804160,[2, 1, 3, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35147398010004992,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)
def boxR08 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def boxR08L : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7803612254326228),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨34322645161258240,[6, 2, 7, 1, 11, 12, 4, 0]⟩,.terminal⟩,⟨⟨8629784294975744,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨11955967114941696,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨17149197466752256,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,.terminal⟩] .done
def boxR08R : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-7803612254326228,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨29465002148993792,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨5809602807124992,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1635591071804160,[2, 1, 3, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35147398010004992,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)
def boxR09 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-1076360310941549,-52671939513904)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨18533816200560128,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨7050976685644800,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨24795041703679488,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨21677759448043520,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)
def boxR10 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8157367122752418,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-1076360310941549,-340814405400889)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8189126507324635,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-254289087632026)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done
def boxR12 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-14958332363542032,-13781708053808362),(-7928215326800523,-7534522176590841),(-14950895119117392,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-512809397185960)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 12]⟩,.terminal⟩] .done
def boxR13 : Box := [(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8444166435086537,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 5, 4, 12, 0]⟩,.terminal⟩] .done
def boxR14 : Box := [(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12918559768513574),(-8429132338666464,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-143882442047113)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,8842797190035550),(-13598483966856393,-12918559768513574),(-8144256243517217,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07L,boxR07L),(ruleR07R,boxR07R),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,30384,6,0),boxR00),((768,30384,18,0),boxR01),((768,30391,30,0),boxR02),((768,30392,10,0),boxR03),((768,30393,1,0),boxR04),((768,30393,24,0),boxR05),((768,30393,25,0),boxR06),((768,30393,26,0),boxR07),((768,30393,27,0),boxR08),((768,30393,39,0),boxR09),((768,30397,8,0),boxR10),((768,30397,11,0),boxR11),((768,30397,12,0),boxR12),((768,30407,4,0),boxR13),((768,30407,7,0),boxR14),((768,30407,8,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,30384,6,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,30384,18,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,30391,30,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,30392,10,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,30393,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (768,30393,24,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (768,30393,25,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (768,30393,26,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (768,30393,27,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,30393,39,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,30397,8,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,30397,11,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,30397,12,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,30407,4,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,30407,7,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,30407,8,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B047
