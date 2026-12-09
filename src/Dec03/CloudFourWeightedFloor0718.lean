import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0718
def c10187 : Cut := ⟨10187,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10187 : AnnotatedLeaf := [⟨⟨6450472671847098,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9507401239101294,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨992992773116209,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14555620088545793,[0, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18940242828326881,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21610864436990658,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10187 : CornerProof.Search := .done
def c10198 : Cut := ⟨10198,[(61310060517579817,62489100142917890),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f10198 : AnnotatedLeaf := [⟨⟨11483326752572484,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3997005197670307,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4802942941847519,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7594387553659956,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13129659029474340,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31050272562703328,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10198 : CornerProof.Search := .done
def c10202 : Cut := ⟨10202,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f10202 : AnnotatedLeaf := [⟨⟨11483326752572484,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3997005197670307,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4802942941847519,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7594387553659956,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13129659029474340,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31050272562703328,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10202 : CornerProof.Search := .done
def c10220 : Cut := ⟨10220,[(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(-9518938776799475,-8839014578456656),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f10220 : AnnotatedLeaf := [⟨⟨31415662097851327,[0, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4315717237452472,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3949427085485965,[0, 6, 2, 12, 1, 9, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6320529561514369,[0, 6, 2, 7, 1, 9, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13868188205333952,[0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12188069850289849,[0, 2, 7, 1, 9, 8, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t10220 : CornerProof.Search := .done
def c10225 : Cut := ⟨10225,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10225 : AnnotatedLeaf := [⟨⟨50098186319959,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨42340970156751,[0, 9, 2, 3, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨254705508213266,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨55704746673791842,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨488443985964719,[0, 9, 2, 8, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨15517258713481397,[0, 2, 1, 5]⟩,.terminal⟩]
def t10225 : CornerProof.Search := .done
def c10359 : Cut := ⟨10359,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10359 : AnnotatedLeaf := [⟨⟨17695105960342860,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7270068565416160,[4, 9, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨13590880508000222,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨17589822249511357,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10270427306664206,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5641289447993128,[0, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t10359 : CornerProof.Search := .done
def c10400 : Cut := ⟨10400,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f10400 : AnnotatedLeaf := [⟨⟨8516618103589639,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5732408797578760,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14403611985445787,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28693856046535446,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2203545074539917,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12507554030238384,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t10400 : CornerProof.Search := .done
def c10401 : Cut := ⟨10401,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f10401 : AnnotatedLeaf := [⟨⟨8516618103589639,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5732408797578760,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14403611985445787,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28693856046535446,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2203545074539917,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12507554030238384,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩]
def t10401 : CornerProof.Search := .done
def c10406 : Cut := ⟨10406,[(70742377520284405,71921417145622478),(344205880622133796,344426950551884685),(1768559438007110,3537118876014220),(-10538825074313705,-10198862975142295),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8634943238757592),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10406 : AnnotatedLeaf := [⟨⟨13420665411015698,[6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨3761091080987237,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨7318685103488993,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨13623975407987243,[6, 2, 7, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8999154663885849,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24934022370562914,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩]
def t10406 : CornerProof.Search := .done
def c10407 : Cut := ⟨10407,[(70742377520284405,71921417145622478),(344426950551884685,344648020481635574),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10407 : AnnotatedLeaf := [⟨⟨13420665411015698,[6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨3761091080987237,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨7318685103488993,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨13623975407987243,[6, 2, 7, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8999154663885849,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24934022370562914,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩]
def t10407 : CornerProof.Search := .done
def c10409 : Cut := ⟨10409,[(70742377520284405,71921417145622478),(344648020481635574,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10409 : AnnotatedLeaf := [⟨⟨13420665411015698,[6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨3761091080987237,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨7318685103488993,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩,⟨⟨13623975407987243,[6, 2, 7, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8999154663885849,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24934022370562914,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩]
def t10409 : CornerProof.Search := .done
def c10430 : Cut := ⟨10430,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f10430 : AnnotatedLeaf := [⟨⟨7966123962332747,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨80052095866059,[6, 2, 7, 10, 1, 4, 0, 9]⟩,.terminal⟩,⟨⟨5495433065856229,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨9396351407431998,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4809912280285273,[0, 9, 6, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨44309721226155626,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t10430 : CornerProof.Search := .done
def c10433 : Cut := ⟨10433,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f10433 : AnnotatedLeaf := [⟨⟨7966123962332747,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨80052095866059,[6, 2, 7, 10, 1, 4, 0, 9]⟩,.terminal⟩,⟨⟨5495433065856229,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9396351407431998,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4809912280285273,[0, 9, 6, 2, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44309721226155626,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t10433 : CornerProof.Search := .done
def c10473 : Cut := ⟨10473,[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,7074237752028440),(-6119317785085377,-5779355685913967),(-6458161865649292,-5919981710178518),(-8839014578456656,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10473 : AnnotatedLeaf := [⟨⟨475880024356710,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4281233350933964,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7091259814808932,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨12579832277136810,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨22530410129483107,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25098978441208412,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t10473 : CornerProof.Search := .done
def c10483 : Cut := ⟨10483,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10483 : AnnotatedLeaf := [⟨⟨1814889110830112,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1622798265066271,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17255239096947074,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8145672743555141,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13541509887206537,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29677484934322798,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t10483 : CornerProof.Search := .done
def c10484 : Cut := ⟨10484,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10484 : AnnotatedLeaf := [⟨⟨1814889110830112,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1622798265066271,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17255239096947074,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8145672743555141,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13541509887206537,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29677484934322798,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t10484 : CornerProof.Search := .done
def c10493 : Cut := ⟨10493,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,1768559438007110),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-6119317785085377,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10493 : AnnotatedLeaf := [⟨⟨1814889110830112,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1622798265066271,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17255239096947074,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8145672743555141,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13541509887206537,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29677484934322798,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t10493 : CornerProof.Search := .done
def c10494 : Cut := ⟨10494,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-1359848396685640,0),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f10494 : AnnotatedLeaf := [⟨⟨27620829220645542,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2330627362798227,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9641264144755027,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11139521020270298,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8279295849681589,[0, 6, 2, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13046056439777250,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10494 : CornerProof.Search := .done
def cuts : List Cut := [c10187,c10198,c10202,c10220,c10225,c10359,c10400,c10401,c10406,c10407,c10409,c10430,c10433,c10473,c10483,c10484,c10493,c10494]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10187,t10187,c10187.box),(f10198,t10198,c10198.box),(f10202,t10202,c10202.box),(f10220,t10220,c10220.box),(f10225,t10225,c10225.box),(f10359,t10359,c10359.box),(f10400,t10400,c10400.box),(f10401,t10401,c10401.box),(f10406,t10406,c10406.box),(f10407,t10407,c10407.box),(f10409,t10409,c10409.box),(f10430,t10430,c10430.box),(f10433,t10433,c10433.box),(f10473,t10473,c10473.box),(f10483,t10483,c10483.box),(f10484,t10484,c10484.box),(f10493,t10493,c10493.box),(f10494,t10494,c10494.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10187 : FifthStrict.CornerKernel.rawCheck f10187 t10187 c10187.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10187 : StrictCut c10187 := physical c10187 f10187 t10187 check10187
theorem check10198 : FifthStrict.CornerKernel.rawCheck f10198 t10198 c10198.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10198 : StrictCut c10198 := physical c10198 f10198 t10198 check10198
theorem check10202 : FifthStrict.CornerKernel.rawCheck f10202 t10202 c10202.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10202 : StrictCut c10202 := physical c10202 f10202 t10202 check10202
theorem check10220 : FifthStrict.CornerKernel.rawCheck f10220 t10220 c10220.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10220 : StrictCut c10220 := physical c10220 f10220 t10220 check10220
theorem check10225 : FifthStrict.CornerKernel.rawCheck f10225 t10225 c10225.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10225 : StrictCut c10225 := physical c10225 f10225 t10225 check10225
theorem check10359 : FifthStrict.CornerKernel.rawCheck f10359 t10359 c10359.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10359 : StrictCut c10359 := physical c10359 f10359 t10359 check10359
theorem check10400 : FifthStrict.CornerKernel.rawCheck f10400 t10400 c10400.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10400 : StrictCut c10400 := physical c10400 f10400 t10400 check10400
theorem check10401 : FifthStrict.CornerKernel.rawCheck f10401 t10401 c10401.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10401 : StrictCut c10401 := physical c10401 f10401 t10401 check10401
theorem check10406 : FifthStrict.CornerKernel.rawCheck f10406 t10406 c10406.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10406 : StrictCut c10406 := physical c10406 f10406 t10406 check10406
theorem check10407 : FifthStrict.CornerKernel.rawCheck f10407 t10407 c10407.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10407 : StrictCut c10407 := physical c10407 f10407 t10407 check10407
theorem check10409 : FifthStrict.CornerKernel.rawCheck f10409 t10409 c10409.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10409 : StrictCut c10409 := physical c10409 f10409 t10409 check10409
theorem check10430 : FifthStrict.CornerKernel.rawCheck f10430 t10430 c10430.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10430 : StrictCut c10430 := physical c10430 f10430 t10430 check10430
theorem check10433 : FifthStrict.CornerKernel.rawCheck f10433 t10433 c10433.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10433 : StrictCut c10433 := physical c10433 f10433 t10433 check10433
theorem check10473 : FifthStrict.CornerKernel.rawCheck f10473 t10473 c10473.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10473 : StrictCut c10473 := physical c10473 f10473 t10473 check10473
theorem check10483 : FifthStrict.CornerKernel.rawCheck f10483 t10483 c10483.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10483 : StrictCut c10483 := physical c10483 f10483 t10483 check10483
theorem check10484 : FifthStrict.CornerKernel.rawCheck f10484 t10484 c10484.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10484 : StrictCut c10484 := physical c10484 f10484 t10484 check10484
theorem check10493 : FifthStrict.CornerKernel.rawCheck f10493 t10493 c10493.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10493 : StrictCut c10493 := physical c10493 f10493 t10493 check10493
theorem check10494 : FifthStrict.CornerKernel.rawCheck f10494 t10494 c10494.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10494 : StrictCut c10494 := physical c10494 f10494 t10494 check10494
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10187
  · exact area10198
  · exact area10202
  · exact area10220
  · exact area10225
  · exact area10359
  · exact area10400
  · exact area10401
  · exact area10406
  · exact area10407
  · exact area10409
  · exact area10430
  · exact area10433
  · exact area10473
  · exact area10483
  · exact area10484
  · exact area10493
  · exact area10494
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0718
