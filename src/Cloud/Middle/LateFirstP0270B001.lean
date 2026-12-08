import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-23117422743655867,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(5367970820108102,8610882487532388),(-8159090380113836,-6799241983428197),(4305441243766194,4843621399236968)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(6228814073041612,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,11659033286911261),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]
def boxR02L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,11495636347046215),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨29817141496208896,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24598426911014144,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨17642025630704896,[7, 9, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(11495636347046215,12379916066049770),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨25737104386829568,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨25737104386829056,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨20583385264269312,[4, 2, 9, 10, 1, 11]⟩,.terminal⟩] .done
def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,11796961609963020),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-22437498545313047),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,11796961609963020),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,11796961609963020),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR03RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,11796961609963020),(-4079545190056918,-3399620991714099),(0,2152720621883097)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨52683633918395904,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨19373960119532032,[2, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR03RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-22437498545313047,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,11796961609963020),(-3399620991714099,-2719696793371279),(0,2152720621883097)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,9642273815762688),(-19037877553598949,-16318180760227671),(6532624021600264,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,10199611203184386),(-16318180760227671,-10878787173485114),(5012037290326175,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def boxR05L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,10199611203184386),(-16318180760227671,-10878787173485114),(5012037290326175,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def boxR05LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,1768559438007110),(-24477271140341506,-21757574346970227),(8610882487532388,10199611203184386),(-16318180760227671,-10878787173485114),(5012037290326175,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(1768559438007110,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,10199611203184386),(-16318180760227671,-10878787173485114),(5012037290326175,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))
def boxR05R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,10199611203184386),(-16318180760227671,-10878787173485114),(5012037290326175,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-24477271140341506,-21757574346970227),(8610882487532388,9335459786108594),(-16318180760227671,-10878787173485114),(6503135892392123,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR07 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,9038424692541388),(-19037877553598949,-16318180760227671),(7179968549734738,8610882487532388),(-8159090380113836,-6799241983428197),(1230256596832112,4305441243766194)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(-23117422743655867,-21757574346970227),(9339054018899205,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10399782155390167),(-8159090380113836,-6799241983428197),(1943270813293051,4305441243766194)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨39380261704375296,[2, 10, 1, 4, 9]⟩,.terminal⟩,⟨⟨32677332333552640,[9, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)
def boxR09 : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(-22097536446141637,-21757574346970227),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(7193650125114719,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def boxR09L : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(5305678314021330,6189958033024885),(-22097536446141637,-21757574346970227),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(7193650125114719,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨36028797018963968,[2, 1, 4, 9]⟩,.terminal⟩,⟨⟨36028797018963968,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR09R : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(-22097536446141637,-21757574346970227),(8610882487532388,9687242798473936),(-17678029156913310,-16318180760227671),(7193650125114719,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def boxR09RL : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(-22097536446141637,-21757574346970227),(8610882487532388,9149062643003162),(-17678029156913310,-16318180760227671),(7193650125114719,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR09RR : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(6189958033024885,7074237752028440),(-22097536446141637,-21757574346970227),(9149062643003162,9687242798473936),(-17678029156913310,-16318180760227671),(7193650125114719,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR09RR : FullHigh.Rule := .corner [⟨⟨36028797018963968,[2, 1, 4, 9]⟩,.terminal⟩,⟨⟨36028797018963968,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done
def boxR10 : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13181891994125366),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 0, 5, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done))
def boxR11 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10538846106123964),(-19037877553598949,-16318180760227671),(9338329840079124,12916323731298582),(-10198862975142295,-9518938776799475),(4305441243766194,5381801554707742)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR12 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10888545933445670),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,6458161865649291)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR13 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13310932012952547),(-13598483966856393,-10878787173485114),(9406378149584782,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(10763603109415485,12359556319445725),(-8159090380113836,-5439393586742557),(9819591702019339,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,4843621399236968)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done
def boxR15 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,6996342021120065),(-14278408165199213,-13598483966856393),(7803612254326226,8072702332061613),(-4079545190056918,-2719696793371279),(2899382852455987,4305441243766194)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RR,boxR03RR),(ruleR04,boxR04),(ruleR05LL,boxR05LL),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09RL,boxR09RL),(ruleR09RR,boxR09RR),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((270,2014,0,0),boxR00),((270,2192,10,0),boxR01),((270,4169,0,0),boxR02),((270,4175,3,0),boxR03),((270,4492,0,0),boxR04),((270,4492,1,0),boxR05),((270,4492,3,0),boxR06),((270,4761,1,0),boxR07),((270,4761,8,0),boxR08),((270,4767,0,0),boxR09),((270,5937,0,0),boxR10),((270,6061,0,0),boxR11),((270,6061,1,0),boxR12),((270,6633,1,0),boxR13),((270,7606,0,0),boxR14),((270,7691,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (270,2014,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (270,2192,10,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (270,4169,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (270,4175,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (270,4492,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (270,4492,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (270,4492,3,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (270,4761,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (270,4761,8,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit
theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (270,4767,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (270,5937,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (270,6061,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (270,6061,1,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (270,6633,1,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (270,7606,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (270,7691,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0270B001
