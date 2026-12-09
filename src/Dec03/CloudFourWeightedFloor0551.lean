import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0551
def c30189 : Cut := ⟨30189,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f30189 : AnnotatedLeaf := [⟨⟨23749501425868544,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8174202378967265,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11923529632892665,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨28210360600199460,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30189 : CornerProof.Search := .done
def c30190 : Cut := ⟨30190,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-5381801554707744),(-3399620991714099,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f30190 : AnnotatedLeaf := [⟨⟨13191231811234186,[0, 6, 2, 1, 11, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18943423090239745,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22601301111073561,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17321638025380443,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩]
def t30190 : CornerProof.Search := .done
def c30194 : Cut := ⟨30194,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30194 : AnnotatedLeaf := [⟨⟨12324747241321040,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨13583014930798705,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨14912622953023244,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨31237208912784945,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t30194 : CornerProof.Search := .done
def c30199 : Cut := ⟨30199,[(69563337894946331,70742377520284405),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-7803612254326228,-7534522176590841),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f30199 : AnnotatedLeaf := [⟨⟨26725297874287738,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨12661659007428836,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6826430646724195,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25844206509487165,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30199 : CornerProof.Search := .done
def c30202 : Cut := ⟨30202,[(70742377520284405,71921417145622478),(341331971535372243,343100530973379353),(3537118876014220,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f30202 : AnnotatedLeaf := [⟨⟨3551466608550335,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15507423299758042,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41013907179031703,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11984796950587853,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30202 : CornerProof.Search := .done
def c30220 : Cut := ⟨30220,[(56593902016227524,66026219018932111),(343100530973379353,346637649849393573),(0,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30220 : AnnotatedLeaf := [⟨⟨2489569551279321,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1618422927960663,[0, 6, 2, 1, 4, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27572021197924713,[0, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40377580360763237,[0, 6, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30220 : CornerProof.Search := .done
def c30230 : Cut := ⟨30230,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30230 : AnnotatedLeaf := [⟨⟨20588190204141504,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14600691032752607,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26217142172697530,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10651570628336294,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30230 : CornerProof.Search := .done
def c30243 : Cut := ⟨30243,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-374448007994032)]⟩
def f30243 : AnnotatedLeaf := [⟨⟨17107702847734319,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32788470345668199,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5246143550271336,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16915277294254081,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30243 : CornerProof.Search := .done
def c30244 : Cut := ⟨30244,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-252777319309110)]⟩
def f30244 : AnnotatedLeaf := [⟨⟨3412937108991517,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18337019453252207,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17353270660644747,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32954366815039463,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t30244 : CornerProof.Search := .done
def c30260 : Cut := ⟨30260,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30260 : AnnotatedLeaf := [⟨⟨32356430089466570,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨737034038972730,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨13876296904580446,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨25087833004908189,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30260 : CornerProof.Search := .done
def c30261 : Cut := ⟨30261,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30261 : AnnotatedLeaf := [⟨⟨18108868465223904,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19318886029445802,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11989522775835237,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22640316767422991,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30261 : CornerProof.Search := .done
def c30264 : Cut := ⟨30264,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(5305678314021330,10611356628042660),(3399620991714097,4079545190056917),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30264 : AnnotatedLeaf := [⟨⟨16764931141906577,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5846798216233746,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4646768771294227,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44799095908493384,[6, 2, 10, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30264 : CornerProof.Search := .done
def c30265 : Cut := ⟨30265,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30265 : AnnotatedLeaf := [⟨⟨2198337114134371,[0, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨3033629680970754,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20140117565612000,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46685509677210809,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30265 : CornerProof.Search := .done
def c30268 : Cut := ⟨30268,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30268 : AnnotatedLeaf := [⟨⟨7213216002894648,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34451815599089414,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28867305650474928,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1525256785468944,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30268 : CornerProof.Search := .done
def c30269 : Cut := ⟨30269,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(2719696793371278,3399620991714097),(-10225422953944712,-9687242798473938),(-1699810495857050,-1359848396685640),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30269 : AnnotatedLeaf := [⟨⟨40892657739041527,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11815776568342263,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17066150187614001,[6, 2, 10, 1, 3, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2283009542930143,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30269 : CornerProof.Search := .done
def c30282 : Cut := ⟨30282,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30282 : AnnotatedLeaf := [⟨⟨14050246746834171,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18354431089987562,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24994418260573360,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨14658497940532842,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t30282 : CornerProof.Search := .done
def c30291 : Cut := ⟨30291,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-338958922354413)]⟩
def f30291 : AnnotatedLeaf := [⟨⟨3867074835211193,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨32979869799009337,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11640025862698341,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨23570623541009063,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t30291 : CornerProof.Search := .done
def c30292 : Cut := ⟨30292,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f30292 : AnnotatedLeaf := [⟨⟨14050246746834171,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18354431089987562,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24994418260573360,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨14658497940532842,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t30292 : CornerProof.Search := .done
def cuts : List Cut := [c30189,c30190,c30194,c30199,c30202,c30220,c30230,c30243,c30244,c30260,c30261,c30264,c30265,c30268,c30269,c30282,c30291,c30292]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30189,t30189,c30189.box),(f30190,t30190,c30190.box),(f30194,t30194,c30194.box),(f30199,t30199,c30199.box),(f30202,t30202,c30202.box),(f30220,t30220,c30220.box),(f30230,t30230,c30230.box),(f30243,t30243,c30243.box),(f30244,t30244,c30244.box),(f30260,t30260,c30260.box),(f30261,t30261,c30261.box),(f30264,t30264,c30264.box),(f30265,t30265,c30265.box),(f30268,t30268,c30268.box),(f30269,t30269,c30269.box),(f30282,t30282,c30282.box),(f30291,t30291,c30291.box),(f30292,t30292,c30292.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30189 : FifthStrict.CornerKernel.rawCheck f30189 t30189 c30189.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30189 : StrictCut c30189 := physical c30189 f30189 t30189 check30189
theorem check30190 : FifthStrict.CornerKernel.rawCheck f30190 t30190 c30190.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30190 : StrictCut c30190 := physical c30190 f30190 t30190 check30190
theorem check30194 : FifthStrict.CornerKernel.rawCheck f30194 t30194 c30194.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30194 : StrictCut c30194 := physical c30194 f30194 t30194 check30194
theorem check30199 : FifthStrict.CornerKernel.rawCheck f30199 t30199 c30199.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30199 : StrictCut c30199 := physical c30199 f30199 t30199 check30199
theorem check30202 : FifthStrict.CornerKernel.rawCheck f30202 t30202 c30202.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30202 : StrictCut c30202 := physical c30202 f30202 t30202 check30202
theorem check30220 : FifthStrict.CornerKernel.rawCheck f30220 t30220 c30220.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30220 : StrictCut c30220 := physical c30220 f30220 t30220 check30220
theorem check30230 : FifthStrict.CornerKernel.rawCheck f30230 t30230 c30230.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30230 : StrictCut c30230 := physical c30230 f30230 t30230 check30230
theorem check30243 : FifthStrict.CornerKernel.rawCheck f30243 t30243 c30243.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30243 : StrictCut c30243 := physical c30243 f30243 t30243 check30243
theorem check30244 : FifthStrict.CornerKernel.rawCheck f30244 t30244 c30244.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30244 : StrictCut c30244 := physical c30244 f30244 t30244 check30244
theorem check30260 : FifthStrict.CornerKernel.rawCheck f30260 t30260 c30260.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30260 : StrictCut c30260 := physical c30260 f30260 t30260 check30260
theorem check30261 : FifthStrict.CornerKernel.rawCheck f30261 t30261 c30261.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30261 : StrictCut c30261 := physical c30261 f30261 t30261 check30261
theorem check30264 : FifthStrict.CornerKernel.rawCheck f30264 t30264 c30264.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30264 : StrictCut c30264 := physical c30264 f30264 t30264 check30264
theorem check30265 : FifthStrict.CornerKernel.rawCheck f30265 t30265 c30265.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30265 : StrictCut c30265 := physical c30265 f30265 t30265 check30265
theorem check30268 : FifthStrict.CornerKernel.rawCheck f30268 t30268 c30268.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30268 : StrictCut c30268 := physical c30268 f30268 t30268 check30268
theorem check30269 : FifthStrict.CornerKernel.rawCheck f30269 t30269 c30269.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30269 : StrictCut c30269 := physical c30269 f30269 t30269 check30269
theorem check30282 : FifthStrict.CornerKernel.rawCheck f30282 t30282 c30282.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30282 : StrictCut c30282 := physical c30282 f30282 t30282 check30282
theorem check30291 : FifthStrict.CornerKernel.rawCheck f30291 t30291 c30291.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30291 : StrictCut c30291 := physical c30291 f30291 t30291 check30291
theorem check30292 : FifthStrict.CornerKernel.rawCheck f30292 t30292 c30292.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30292 : StrictCut c30292 := physical c30292 f30292 t30292 check30292
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30189
  · exact area30190
  · exact area30194
  · exact area30199
  · exact area30202
  · exact area30220
  · exact area30230
  · exact area30243
  · exact area30244
  · exact area30260
  · exact area30261
  · exact area30264
  · exact area30265
  · exact area30268
  · exact area30269
  · exact area30282
  · exact area30291
  · exact area30292
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0551
