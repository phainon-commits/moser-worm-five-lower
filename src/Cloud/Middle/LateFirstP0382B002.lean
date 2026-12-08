import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0382B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(825228787080263,2152720621883097)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR01 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(52989713503611,2152720621883097)]
def boxR01L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(52989713503611,2152720621883097)]
def boxR01LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(52989713503611,2152720621883097)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨49282995160366336,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22774598877561600,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩] .done
def boxR01LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(52989713503611,2152720621883097)]
def boxR01LRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(52989713503611,2152720621883097)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨49282995160366336,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22774598877561600,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩] .done
def boxR01LRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(52989713503611,2152720621883097)]
def boxR01LRRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(52989713503611,1102855167693354)]
def ruleR01LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR01LRRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(11558711371827932,12238635570170752),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(1102855167693354,2152720621883097)]
def ruleR01LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done
def boxR01R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(52989713503611,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨49282995160366336,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22774598877561600,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14278408165199210,14958332363542030),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(1003120251785458,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(937105407583550,2152720621883097)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(935948883199242,2152720621883097)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR05 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(935953206654884,2152720621883097)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR06 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(937109731039193,2152720621883097)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR07 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,4079545190056917),(937114775070775,2152720621883097)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR08 : Box := [(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(14958332363542030,16318180760227669),(9687242798473936,10225422953944710),(0,1359848396685639),(260265544481532,2152720621883097)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done
def boxR09 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(813708939521420,2152720621883097)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(813682998787566,2152720621883097)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR11 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(809890607613350,2152720621883097)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(809866108031377,2152720621883097)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR13 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14251636697358292,14958332363542030),(8072702332061613,8316240426663182),(14958332363542030,15804943340933125),(9687242798473936,10225422953944710),(294408594264523,2719696793371278),(1419747172449592,2152720621883097)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨43613779715938304,[6, 4, 7, 0, 8, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨9980008595362304,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨15202629594945792,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨1461992601781248,[0, 2, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1176651679645696,[6, 4, 12, 0, 9, 2, 3, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨196064389340672,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨426467460913920,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(0,1179039625338073),(122914880941494149,123799160660497704),(0,3537118876014220),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(868492887116576,2152720621883097)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨23769762829684736,[4, 0, 9, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨13886037109371648,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨34401794098871552,[6, 4, 7, 0, 2, 8, 3, 1]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRRL,boxR01LRRL),(ruleR01LRRR,boxR01LRRR),(ruleR01R,boxR01R),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((382,3654,14,0),boxR00),((382,3674,11,0),boxR01),((382,3696,1,0),boxR02),((382,3697,2,0),boxR03),((382,3711,6,0),boxR04),((382,3711,7,0),boxR05),((382,3712,2,0),boxR06),((382,3712,3,0),boxR07),((382,3712,10,0),boxR08),((382,3713,15,0),boxR09),((382,3713,16,0),boxR10),((382,3713,17,0),boxR11),((382,3713,18,0),boxR12),((382,3713,28,0),boxR13),((382,3713,35,0),boxR14),((382,3805,21,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 382 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 382 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (382,3654,14,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit
theorem geometryR01LRRL : EfficientHigh.check ruleR01LRRL boxR01LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRL boxR01LRRL).symm.trans geometryR01LRRL) hit
theorem geometryR01LRRR : EfficientHigh.check ruleR01LRRR boxR01LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRR boxR01LRRR).symm.trans geometryR01LRRR) hit
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRR 8 hit with left | right
  · exact areaR01LRRL p w left
  · exact areaR01LRRR p w right
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (382,3674,11,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (382,3696,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (382,3697,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (382,3711,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (382,3711,7,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (382,3712,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (382,3712,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (382,3712,10,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (382,3713,15,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (382,3713,16,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (382,3713,17,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (382,3713,18,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (382,3713,28,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (382,3713,35,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (382,3805,21,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0382B002
