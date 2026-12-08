import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-9295544923043164),(-9149062643003164,-8610882487532389),(-12493827719600060,-10878787173485114),(-12035828210743109,-10518362293866801),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-9096791343712109),(-9687242798473938,-9149062643003164),(-12654673960435582,-10878787173485114),(-12495651497305160,-10777546253861824),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-10323217358845165),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11254999151381195,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-11792249043312940,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-11729574789170631,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 7, 4]⟩,.terminal⟩] .done
def boxR06 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-12251861921700400,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 7, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)
def boxR07 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-10734690720383708,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-11211662993750845,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 7, 4]⟩,.terminal⟩] .done
def boxR09 : Box := [(63668139768255964,66026219018932111),(14148475504056880,21222713256085320),(7074237752028440,8842797190035550),(-19037877553598949,-16556764174663189),(-11837780795833626,-10763603109415486),(-18858722558982299,-16318180760227671),(-12916323731298583,-10791222064634282),(-1359848396685640,-679924198342820),(-2152720621883098,-954607476599423)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8610882487532389,-6788201499013689),(-2719696793371279,0),(-2152720621883098,-95093686275913)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(66026219018932111,70742377520284405),(22991272694092430,24759832132099540),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-9602193220230970),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(70742377520284405,75458536021636699),(22991272694092430,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def boxR12L : Box := [(70742377520284405,75458536021636699),(22991272694092430,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13992684042240132,-13454503886769358),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 4]⟩,.terminal⟩] .done
def boxR12R : Box := [(70742377520284405,75458536021636699),(22991272694092430,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def boxR12RL : Box := [(70742377520284405,75458536021636699),(22991272694092430,23875552413095985),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 4]⟩,.terminal⟩] .done
def boxR12RR : Box := [(70742377520284405,75458536021636699),(23875552413095985,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def boxR12RRL : Box := [(70742377520284405,75458536021636699),(23875552413095985,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13454503886769358,-13185413809033971),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 4]⟩,.terminal⟩] .done
def boxR12RRR : Box := [(70742377520284405,75458536021636699),(23875552413095985,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13185413809033971,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]
def boxR12RRRL : Box := [(70742377520284405,75458536021636699),(23875552413095985,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13185413809033971,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]
def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR12RRRR : Box := [(70742377520284405,75458536021636699),(23875552413095985,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13185413809033971,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def boxR12RRRRL : Box := [(70742377520284405,73100456770960552),(23875552413095985,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13185413809033971,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def ruleR12RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 1, 4]⟩,.terminal⟩] .done
def boxR12RRRRR : Box := [(73100456770960552,75458536021636699),(23875552413095985,24759832132099540),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11646180373862716,-8610882487532389),(-18017991256084720,-17678029156913310),(-13185413809033971,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]
def ruleR12RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))))
def boxR13 : Box := [(66026219018932111,70742377520284405),(17685594380071100,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-9967030186332224),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(66026219018932111,75458536021636699),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 1, 7, 8, 0, 5]⟩,.terminal⟩] .done
def boxR15 : Box := [(66026219018932111,75458536021636699),(12379916066049770,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR15L : Box := [(66026219018932111,75458536021636699),(12379916066049770,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 8]⟩,.terminal⟩] .done
def boxR15R : Box := [(66026219018932111,75458536021636699),(12379916066049770,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR15RL : Box := [(66026219018932111,75458536021636699),(12379916066049770,13264195785053325),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 8]⟩,.terminal⟩] .done
def boxR15RR : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR15RRL : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 8]⟩,.terminal⟩] .done
def boxR15RRR : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def boxR15RRRL : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR15RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR15RRRR : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨45276963591750400,[0, 5, 6, 1, 8]⟩,.terminal⟩,⟨⟨26780630446177536,[6, 1, 7, 8, 4, 0, 2]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12L,boxR12L),(ruleR12RL,boxR12RL),(ruleR12RRL,boxR12RRL),(ruleR12RRRL,boxR12RRRL),(ruleR12RRRRL,boxR12RRRRL),(ruleR12RRRRR,boxR12RRRRR),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15L,boxR15L),(ruleR15RL,boxR15RL),(ruleR15RRL,boxR15RRL),(ruleR15RRRL,boxR15RRRL),(ruleR15RRRR,boxR15RRRR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((0,10111,0,0),boxR00),((0,10111,1,0),boxR01),((0,10127,0,0),boxR02),((0,10140,0,0),boxR03),((0,10140,1,0),boxR04),((0,10152,0,0),boxR05),((0,10152,1,0),boxR06),((0,10172,0,0),boxR07),((0,10181,0,0),boxR08),((0,10611,0,0),boxR09),((0,11122,0,0),boxR10),((0,11235,1,0),boxR11),((0,11236,0,0),boxR12),((0,11271,4,0),boxR13),((0,11359,19,0),boxR14),((0,11375,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 0 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 0 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (0,10111,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (0,10111,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (0,10127,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (0,10140,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (0,10140,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (0,10152,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (0,10152,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (0,10172,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (0,10181,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (0,10611,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (0,11122,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (0,11235,1,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit
theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit
theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit
theorem geometryR12RRRRL : EfficientHigh.check ruleR12RRRRL boxR12RRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR12RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRRL boxR12RRRRL).symm.trans geometryR12RRRRL) hit
theorem geometryR12RRRRR : EfficientHigh.check ruleR12RRRRR boxR12RRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 8 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right
theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (0,11236,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (0,11271,4,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (0,11359,19,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit
theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit
theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit
theorem geometryR15RRRL : EfficientHigh.check ruleR15RRRL boxR15RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRL boxR15RRRL).symm.trans geometryR15RRRL) hit
theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit
theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 3 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right
theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right
theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right
theorem source_R15 : stationaryView.lookup (0,11375,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0000B007
