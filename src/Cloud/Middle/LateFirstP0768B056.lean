import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B056
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7420888791944909,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,-689166755714086)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-7465191962487248,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7267307397740289),(-5439393586742557,-4079545190056918),(-4305441243766195,-2467178521112733)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8608431808759159,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨30015705576356096,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨19904268560897280,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15064517737370624,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨7073102163303936,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done
def boxR03 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-8192038354699708,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨19909874717195264,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15060310385412352,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29787906461824256,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨7299502473496064,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR04 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨19904235556658432,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15064542506649600,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29789036569217792,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨7299779405402112,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def boxR05L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨3279614625351168,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10547245583026432,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1810765785696768,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨10516330964785152,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45903637079068416,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8558433205984062,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨21228715567361024,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨27209180058837504,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16377904764706304,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨7241793647023104,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done
def boxR07 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨27208106330179840,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16378442415664640,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22867405903442688,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨5603639388640768,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR08 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨21804236619192576,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨10205316253481728,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨18739246490397440,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨21308794674856192,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR09 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def boxR09L : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨20312194640244736,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨16937445654798848,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15378364651251968,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨19429589091632384,[2, 1, 11, 5, 0, 9, 6]⟩,.terminal⟩] .done
def boxR09R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨42566418462996992,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨646088996701440,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨5744692996268032,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨10622318240843520,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12478075341117952,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)
def boxR10 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨3658060002459648,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨21777200081563136,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨15697927953145344,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨15996546248584704,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨14927859752175104,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR11 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-8316877415794478,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6603869526553385),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨13157381750892544,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨51744484912166144,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨7155727374869248,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done
def boxR12 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨13211783633486848,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨52143207809244416,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨6702602595196672,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR13 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-8839014578456656,-8159090380113836),(-8521894241199309,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨28660482310592256,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨34855740585751552,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨8541371141584128,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR14 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-8586983145317829,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨13545557985178368,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨42099470584587264,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16412565468162304,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR15 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨13955396235693824,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨44166716820544512,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨2291713360236032,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨11643767621453568,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09R,boxR09R),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,34872,11,0),boxR00),((768,34874,30,0),boxR01),((768,34876,27,0),boxR02),((768,34876,29,0),boxR03),((768,34876,30,0),boxR04),((768,34876,34,0),boxR05),((768,34880,24,0),boxR06),((768,34880,26,0),boxR07),((768,34880,29,0),boxR08),((768,34880,30,0),boxR09),((768,34880,34,0),boxR10),((768,34881,18,0),boxR11),((768,34881,19,0),boxR12),((768,34881,20,0),boxR13),((768,34881,22,0),boxR14),((768,34881,23,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,34872,11,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,34874,30,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,34876,27,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,34876,29,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,34876,30,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (768,34876,34,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,34880,24,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,34880,26,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,34880,29,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (768,34880,30,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,34880,34,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,34881,18,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,34881,19,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,34881,20,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,34881,22,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,34881,23,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B056
