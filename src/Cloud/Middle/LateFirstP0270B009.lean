import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9635941394398635),(-16998104958570491,-16318180760227671),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(863002098450886,2152720621883097)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-16998104958570491,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(743320919937351,2152720621883097)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9283630920444934),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(1210650446070332,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR03 : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9548977245882081),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(957699467959590,2152720621883097)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR04 : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8610882487532388,9687242798473936),(-16998104958570491,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(483744246054821,2152720621883097)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨43703462404959744,[7, 0, 9, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨5958861932143104,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨22395269700825088,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def boxR06 : Box := [(0,4716158501352293),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-14958332363542032,-14118449043418288),(9687242798473936,9956332876209323),(-14761372117582595,-13598483966856393),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(1479717825663598,2152720621883097)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(386470096983320,2152720621883097)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨19102151446217984,[7, 0, 9, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨51972223525753600,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨1079831351808,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨982139234604544,[4, 7, 0, 9, 10, 1]⟩,.terminal⟩] .done
def boxR08 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def boxR08L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10494513031680097),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done
def boxR08R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def boxR08RL : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR08RL : FullHigh.Rule := .corner [⟨⟨18911962185842176,[0, 2, 10, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨49139044433888256,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨4006587418197504,[0, 2, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done
def boxR08RR : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9956332876209323,10225422953944710),(-13598483966856393,-12238635570170754),(10494513031680097,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]
def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩] .done
def boxR09 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(313201214789615,2152720621883097)]
def boxR09L : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10494513031680097),(-2719696793371279,-1359848396685640),(313201214789615,2152720621883097)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR09R : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-2719696793371279,-1359848396685640),(313201214789615,2152720621883097)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(327232269500680,2152720621883097)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done .done))
def boxR11 : Box := [(0,2358079250676146),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-11643336260626038),(9687242798473936,9910604766744885),(-12998808779769740,-12238635570170754),(10322738896420753,10763603109415485),(-4079545190056918,-2719696793371279),(3624770798965119,4305441243766194)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 4, 7, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR12 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-1359848396685640,0),(941637830248536,2152720621883097)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done
def boxR13 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10629058070547791,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4202720261161367)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done
def boxR14 : Box := [(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,6162343824845386)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 7, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR15 : Box := [(2358079250676146,2947599063345182),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(1420461263206508,2152720621883097)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08L,boxR08L),(ruleR08RL,boxR08RL),(ruleR08RR,boxR08RR),(ruleR09L,boxR09L),(ruleR09R,boxR09R),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((270,8519,0,0),boxR00),((270,8525,0,0),boxR01),((270,8530,1,0),boxR02),((270,8533,1,0),boxR03),((270,8545,0,0),boxR04),((270,8548,4,0),boxR05),((270,8552,0,0),boxR06),((270,8554,5,0),boxR07),((270,8554,6,0),boxR08),((270,8555,5,0),boxR09),((270,8555,6,0),boxR10),((270,8556,3,0),boxR11),((270,8560,6,0),boxR12),((270,8561,0,0),boxR13),((270,8564,1,0),boxR14),((270,8568,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 270 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (270,8519,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (270,8525,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (270,8530,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (270,8533,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (270,8545,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (270,8548,4,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (270,8552,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (270,8554,5,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit
theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 4 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (270,8554,6,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (270,8555,5,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (270,8555,6,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (270,8556,3,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (270,8560,6,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (270,8561,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (270,8564,1,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (270,8568,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0270B009
