import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(12379916066049770,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR00L : Box := [(66026219018932111,75458536021636699),(12379916066049770,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 8]⟩,.terminal⟩] .done
def boxR00R : Box := [(66026219018932111,75458536021636699),(12379916066049770,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR00RL : Box := [(66026219018932111,75458536021636699),(12379916066049770,13264195785053325),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 8]⟩,.terminal⟩] .done
def boxR00RR : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR00RRL : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 8]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR00RRRL : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00RRRR : Box := [(66026219018932111,75458536021636699),(13264195785053325,14148475504056880),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨45276963591750400,[0, 5, 6, 1, 8]⟩,.terminal⟩,⟨⟨26780630446177536,[6, 1, 7, 8, 4, 0, 2]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(7074237752028440,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(7074237752028440,10611356628042660),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 8]⟩,.terminal⟩] .done
def boxR01R : Box := [(66026219018932111,75458536021636699),(10611356628042660,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def boxR01RL : Box := [(66026219018932111,75458536021636699),(10611356628042660,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 8]⟩,.terminal⟩] .done
def boxR01RR : Box := [(66026219018932111,75458536021636699),(10611356628042660,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 6, 1, 11, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(66026219018932111,68384298269608258),(33602629322135091,35371188760142201),(10611356628042660,14148475504056880),(-20397725950284588,-19259011861350213),(-13454503886769358,-12916323731298583),(-18357953355256130,-17678029156913310),(-15825417065127121,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3715377458860290)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨22770035413204224,[4, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨14908082982695936,[5, 2, 6, 1, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8787442169918208,[6, 1, 11, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6706600237359360,[7, 0, 4, 9, 5, 2, 6, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15437651483627520,[4, 5, 2, 10, 1, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3447781751122688,[5, 6, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (1,1) .done .done)))))) .done)
def boxR03 : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13696984896466389,-12916323731298583),(-13598483966856393,-10878787173485114),(-15218749769402998,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 11, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(68384298269608258,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-13696984896466389,-12916323731298583),(-13598483966856393,-10878787173485114),(-15218749769402998,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 11, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(66026219018932111,75458536021636699),(35371188760142201,36255468479145756),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8712890099956240),(-21757574346970227,-19037877553598949),(-15475839735715279,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2620199307235737)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨38672195136072448,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11817006283538176,[9, 5, 10, 1, 11, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11738400576473856,[1, 11, 7, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1822796934167296,[4, 5, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨233112443802624,[2, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774082663873536,[0, 5, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7695634309948362),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3429602084937451)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩] .done
def boxR07 : Box := [(70742377520284405,75458536021636699),(30065510446120871,31834069884127981),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7582358330968858),(-19377839652770359,-19037877553598949),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1224711764970894)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 11]⟩,.terminal⟩] .done
def boxR08 : Box := [(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-12538114316895770,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def boxR08L : Box := [(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-8072702332061615),(-16318180760227671,-13598483966856393),(-12538114316895770,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def boxR08LL : Box := [(68384298269608258,70742377520284405),(33602629322135091,34486909041138646),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-8072702332061615),(-16318180760227671,-13598483966856393),(-12538114316895770,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR08LR : Box := [(68384298269608258,70742377520284405),(34486909041138646,35371188760142201),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-8072702332061615),(-16318180760227671,-13598483966856393),(-12538114316895770,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR08LR : FullHigh.Rule := .corner [⟨⟨70038253498953728,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨2019340538974208,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done
def boxR08R : Box := [(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8072702332061615,-7534522176590841),(-16318180760227671,-13598483966856393),(-12538114316895770,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨70038253498953728,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨2019340538974208,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done
def boxR09 : Box := [(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(0,3537118876014220),(-16998104958570491,-16318180760227671),(-8132229831072287,-7534522176590841),(-14744138102816544,-13598483966856393),(-10763603109415486,-10314707356989286),(-5314261971815993,-2719696793371279),(-2037692922792532,-445342592464188)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨63728416705548288,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨4281101448578048,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨4048075883801600,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done
def boxR10 : Box := [(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-13924474323723829,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-742281849431324)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨53618176344149504,[7, 4, 0, 5, 2, 6, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5049763721881600,[5, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨13389653971896832,[4, 5, 6, 1, 7]⟩,.terminal⟩] (.branch (1,3) .done (.branch (1,0) .done .done))
def boxR11 : Box := [(70742377520284405,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-14323879479412898,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨59262286966979840,[4, 5, 1, 7]⟩,.terminal⟩,⟨⟨10709541089057024,[4, 5, 10, 1, 11]⟩,.terminal⟩,⟨⟨2085765981891072,[4, 8, 5, 10, 1]⟩,.terminal⟩] (.branch (0,0) .done .done)
def boxR12 : Box := [(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-13887255855827299,-12916323731298583),(-5285556388079104,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨28823968652797184,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨25445199409464832,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨17788425975665920,[0, 5, 2, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def boxR13 : Box := [(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-14921219640164752,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2618009476952924)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨25396582347859712,[0, 5, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨22148019371730688,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨24512992318337536,[0, 5, 2, 1, 7, 4]⟩,.terminal⟩] .done
def boxR14 : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-13434215350592038,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(0,3537118876014220),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-13432439130899003,-12916323731298583),(-5137360578452880,-2738695858903288),(-2152720621883098,-1586293889549455)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 5, 10, 1, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR00RRRL,boxR00RRRL),(ruleR00RRRR,boxR00RRRR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08LL,boxR08LL),(ruleR08LR,boxR08LR),(ruleR08R,boxR08R),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((0,11375,1,0),boxR00),((0,11375,8,0),boxR01),((0,11463,2,0),boxR02),((0,11469,5,0),boxR03),((0,11469,6,0),boxR04),((0,11624,0,0),boxR05),((0,11681,4,0),boxR06),((0,11681,6,0),boxR07),((0,11712,4,0),boxR08),((0,11713,2,0),boxR09),((0,11738,1,0),boxR10),((0,11807,15,0),boxR11),((0,11816,3,0),boxR12),((0,11816,7,0),boxR13),((0,11818,3,0),boxR14),((0,11836,1,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 0 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 0 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit
theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit
theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 3 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (0,11375,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (0,11375,8,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (0,11463,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (0,11469,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (0,11469,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (0,11624,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (0,11681,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (0,11681,6,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit
theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (0,11712,4,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (0,11713,2,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (0,11738,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (0,11807,15,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (0,11816,3,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (0,11816,7,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (0,11818,3,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (0,11836,1,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0000B008
