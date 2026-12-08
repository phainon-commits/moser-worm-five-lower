import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0816B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68973818082277294,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1273362890737483,0),(-8610882487532389,-8341792409797002),(0,1307991608704290),(-9956332876209325,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-816508377049793)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done
def boxR01 : Box := [(68973818082277294,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1078188412102291,0),(-8610882487532389,-8341792409797002),(0,1111919292447386),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-2152720621883098,-863510825064793)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12378143575827809,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def boxR02L : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12378143575827809,-12109053498092422),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨48133152196982272,[7, 1, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨23924441840945664,[7, 1, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR02R : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12109053498092422,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def boxR02RL : Box := [(74279496396298625,75458536021636699),(345753370130390018,346195509989891795),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12109053498092422,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨48133152196982272,[7, 1, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨23924441840945664,[7, 1, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR02RR : Box := [(74279496396298625,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12109053498092422,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def boxR02RRL : Box := [(74279496396298625,74869016208967662),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12109053498092422,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨48133152196982272,[7, 1, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨23924441840945664,[7, 1, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR02RRR : Box := [(74869016208967662,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12109053498092422,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def boxR02RRRL : Box := [(74869016208967662,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,5305678314021330),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12109053498092422,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done
def boxR02RRRR : Box := [(74869016208967662,75458536021636699),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12109053498092422,-11839963420357035),(0,1359848396685639),(-4305441243766195,-3229080932824647)]
def ruleR02RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨46850419894075904,[7, 1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨17288672485047808,[0, 2, 7, 1, 8]⟩,.terminal⟩,⟨⟨7918501658804224,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR04 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨47404129368097536,[7, 1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨24653464669830400,[0, 2, 7, 1, 8]⟩,.terminal⟩] .done
def boxR05 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-339962099171410,0),(-9687242798473938,-8610882487532389),(4079545190056917,4419507289228326),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨50856144498944,[7, 1, 8, 4, 0, 2]⟩,.terminal⟩,⟨⟨22130968407427072,[7, 1, 3, 4, 0, 2]⟩,.terminal⟩,⟨⟨34080934521001728,[2, 7, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15794834965000192,[7, 1, 8, 5, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR06 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨20038104066150656,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨28259302092620032,[7, 1, 3, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨8476493334483200,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨15283694544674048,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩] .done
def boxR07 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨20842012807730432,[7, 1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨51215581230197504,[2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-9174426916104513),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 12]⟩,.terminal⟩] .done
def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-9045247105544898),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 3, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR02RRRL,boxR02RRRL),(ruleR02RRRR,boxR02RRRR),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((816,1312,0,0),boxR00),((816,1312,1,0),boxR01),((816,2162,0,0),boxR02),((816,2189,2,0),boxR03),((816,2189,4,0),boxR04),((816,2290,3,0),boxR05),((816,2326,5,0),boxR06),((816,2328,8,0),boxR07),((816,2368,2,0),boxR08),((816,2368,3,0),boxR09)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 816 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 816 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (816,1312,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (816,1312,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit
theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit
theorem geometryR02RRRR : EfficientHigh.check ruleR02RRRR boxR02RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRR boxR02RRRR).symm.trans geometryR02RRRR) hit
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 2 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 0 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (816,2162,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (816,2189,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (816,2189,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (816,2290,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (816,2326,5,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (816,2328,8,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (816,2368,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (816,2368,3,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
end FifthStrict.CloudMiddle.LateFirstP0816B000
