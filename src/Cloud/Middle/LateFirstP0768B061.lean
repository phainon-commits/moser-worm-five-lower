import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B061
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-679924198342820,0),(-1076360310941549,-124422568201230)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨35271361547701248,[6, 2, 10, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨36786232490226688,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩] .done
def boxR01 : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,-473797415773826)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR02 : Box := [(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-1076360310941549,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨48107366594639104,[6, 2, 7, 10, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨23950227443288832,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5560757310076877),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2299558145861705)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨16657791182724608,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨55399802855203328,[0, 9, 6, 2, 1, 4]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) .done .done)))
def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)
def boxR05 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-7998390776482180,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2251875474158987)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨7371263251407616,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨39184250000445184,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25502080786075136,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR06 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8515581275385647,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨32873344037482752,[2, 1, 11, 5, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨39184250000445184,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR07 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-8472919576835491,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨7371263251407616,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨39184250000445184,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25502080786075136,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR08 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8437439138107156,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨26429225738433280,[9, 6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨45628368299494656,[6, 2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR09 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 5, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)
def boxR10 : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8166348381273306,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 3, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR11 : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def boxR11L : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-6799241983428197,-6119317785085377),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR11R : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def boxR11RL : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def boxR11RLL : Box := [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR11RLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def boxR11RLRL : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def boxR11RLRLL : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def boxR11RLRLLL : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5779355685913967),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def ruleR11RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR11RLRLLR : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-5779355685913967,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def boxR11RLRLLRL : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-5779355685913967,-5439393586742557),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def boxR11RLRLLRLL : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-5779355685913967,-5439393586742557),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def ruleR11RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩] .done
def boxR11RLRLLRLR : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(12379916066049770,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-5779355685913967,-5439393586742557),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def ruleR11RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR11RLRLLRR : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-5779355685913967,-5439393586742557),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def ruleR11RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR11RLRLR : Box := [(73689976583629588,74279496396298625),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]
def ruleR11RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR11RLRR : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR11RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR11RR : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR12 : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8174566549873331,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12L : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8174566549873331,-6458161865649292),(-6799241983428197,-6119317785085377),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR12R : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-8174566549873331,-6458161865649292),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12RL : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-2039772595028460),(-8174566549873331,-6458161865649292),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def boxR12RLL : Box := [(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-2719696793371279,-2039772595028460),(-8174566549873331,-6458161865649292),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR12RLR : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-2039772595028460),(-8174566549873331,-6458161865649292),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR12RR : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-2039772595028460,-1359848396685640),(-8174566549873331,-6458161865649292),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR13 : Box := [(66026219018932111,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨26578618226723328,[6, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨39564468233875200,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5914507577329408,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR14 : Box := [(66026219018932111,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨14229750983076608,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨42088892591652096,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4402155955640064,[6, 2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨11336794507559168,[6, 2, 7, 10, 1, 4, 12, 0]⟩,.terminal⟩] .done
def boxR15 : Box := [(70152857707615368,70742377520284405),(343984810692382908,344426950551884685),(3537118876014220,5305678314021330),(-10198862975142295,-9518938776799475),(-7534522176590841,-7265432098855454),(-10198862975142295,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11L,boxR11L),(ruleR11RLL,boxR11RLL),(ruleR11RLRLLL,boxR11RLRLLL),(ruleR11RLRLLRLL,boxR11RLRLLRLL),(ruleR11RLRLLRLR,boxR11RLRLLRLR),(ruleR11RLRLLRR,boxR11RLRLLRR),(ruleR11RLRLR,boxR11RLRLR),(ruleR11RLRR,boxR11RLRR),(ruleR11RR,boxR11RR),(ruleR12L,boxR12L),(ruleR12RLL,boxR12RLL),(ruleR12RLR,boxR12RLR),(ruleR12RR,boxR12RR),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,35874,8,0),boxR00),((768,35874,21,0),boxR01),((768,35876,6,0),boxR02),((768,35888,14,0),boxR03),((768,35892,20,0),boxR04),((768,35896,14,0),boxR05),((768,35896,15,0),boxR06),((768,35896,16,0),boxR07),((768,35938,2,0),boxR08),((768,35938,5,0),boxR09),((768,35947,4,0),boxR10),((768,35947,8,0),boxR11),((768,35947,10,0),boxR12),((768,35995,10,0),boxR13),((768,35995,19,0),boxR14),((768,36003,1,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,35874,8,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,35874,21,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,35876,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,35888,14,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,35892,20,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,35896,14,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,35896,15,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,35896,16,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,35938,2,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,35938,5,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,35947,4,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit
theorem geometryR11RLRLLL : EfficientHigh.check ruleR11RLRLLL boxR11RLRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR11RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLLL boxR11RLRLLL).symm.trans geometryR11RLRLLL) hit
theorem geometryR11RLRLLRLL : EfficientHigh.check ruleR11RLRLLRLL boxR11RLRLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR11RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLLRLL boxR11RLRLLRLL).symm.trans geometryR11RLRLLRLL) hit
theorem geometryR11RLRLLRLR : EfficientHigh.check ruleR11RLRLLRLR boxR11RLRLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR11RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLLRLR boxR11RLRLLRLR).symm.trans geometryR11RLRLLRLR) hit
theorem areaR11RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLLRL 2 hit with left | right
  · exact areaR11RLRLLRLL p w left
  · exact areaR11RLRLLRLR p w right
theorem geometryR11RLRLLRR : EfficientHigh.check ruleR11RLRLLRR boxR11RLRLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR11RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLLRR boxR11RLRLLRR).symm.trans geometryR11RLRLLRR) hit
theorem areaR11RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLLR 6 hit with left | right
  · exact areaR11RLRLLRL p w left
  · exact areaR11RLRLLRR p w right
theorem areaR11RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRLL 5 hit with left | right
  · exact areaR11RLRLLL p w left
  · exact areaR11RLRLLR p w right
theorem geometryR11RLRLR : EfficientHigh.check ruleR11RLRLR boxR11RLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR11RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRLR boxR11RLRLR).symm.trans geometryR11RLRLR) hit
theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRL 0 hit with left | right
  · exact areaR11RLRLL p w left
  · exact areaR11RLRLR p w right
theorem geometryR11RLRR : EfficientHigh.check ruleR11RLRR boxR11RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRR boxR11RLRR).symm.trans geometryR11RLRR) hit
theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 8 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right
theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right
theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (768,35947,8,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit
theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit
theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right
theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (768,35947,10,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,35995,10,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,35995,19,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,36003,1,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B061
