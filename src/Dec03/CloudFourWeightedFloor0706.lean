import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0706
def c35041 : Cut := ⟨35041,[(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7669067215458535,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35041 : AnnotatedLeaf := [⟨⟨5899097395914595,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27547555338930293,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24670687461069077,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11634531027172854,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2305722814841115,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35041 : CornerProof.Search := .done
def c35074 : Cut := ⟨35074,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,7958517471031995),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]⟩
def f35074 : AnnotatedLeaf := [⟨⟨20709666430089784,[0, 6, 2, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6171321486657892,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5728965104563467,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13937852118225198,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25509788898391593,[6, 2, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t35074 : CornerProof.Search := .done
def c35079 : Cut := ⟨35079,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(-7479166181771017,-6799241983428197),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35079 : AnnotatedLeaf := [⟨⟨20709666430089784,[0, 6, 2, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6171321486657892,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5728965104563467,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13937852118225198,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨25509788898391593,[6, 2, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t35079 : CornerProof.Search := .done
def c35096 : Cut := ⟨35096,[(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15978218661056262),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f35096 : AnnotatedLeaf := [⟨⟨14013616759294532,[0, 9, 6, 2, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨37743356991037279,[6, 2, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6564026930690749,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨5026183271873547,[4, 0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨8710410085031827,[4, 0, 9, 6, 2, 1, 8, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t35096 : CornerProof.Search := .done
def c35107 : Cut := ⟨35107,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f35107 : AnnotatedLeaf := [⟨⟨6494156428816930,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21890763131940972,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10625426321154056,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨4256511106738980,[0, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28790737049276995,[0, 2, 7, 10, 1, 8, 3, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t35107 : CornerProof.Search := .done
def c35206 : Cut := ⟨35206,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f35206 : AnnotatedLeaf := [⟨⟨14601176542220058,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10446326811063916,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11619612294975754,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16568983612833563,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18821494776834643,[0, 9, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t35206 : CornerProof.Search := .done
def c35224 : Cut := ⟨35224,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-9418152720738551,-9149062643003164),(10878787173485113,12238635570170752),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35224 : AnnotatedLeaf := [⟨⟨14601176542220058,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10446326811063916,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11619612294975754,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16568983612833563,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18821494776834643,[0, 9, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t35224 : CornerProof.Search := .done
def c35227 : Cut := ⟨35227,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(7074237752028440,7516377611530217),(15978218661056259,16318180760227669),(-9687242798473938,-8610882487532389),(13598483966856391,13938446066027800),(-10763603109415486,-9687242798473938),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35227 : AnnotatedLeaf := [⟨⟨14601176542220058,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10446326811063916,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11619612294975754,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16568983612833563,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18821494776834643,[0, 9, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t35227 : CornerProof.Search := .done
def c35243 : Cut := ⟨35243,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35243 : AnnotatedLeaf := [⟨⟨14601176542220058,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10446326811063916,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11619612294975754,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16568983612833563,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18821494776834643,[0, 9, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t35243 : CornerProof.Search := .done
def c35272 : Cut := ⟨35272,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-9956332876209325,-9687242798473938),(14278408165199210,14958332363542030),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35272 : AnnotatedLeaf := [⟨⟨14601176542220058,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10446326811063916,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11619612294975754,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16568983612833563,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18821494776834643,[0, 9, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t35272 : CornerProof.Search := .done
def c35300 : Cut := ⟨35300,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f35300 : AnnotatedLeaf := [⟨⟨5031377975880141,[0, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9230672398648868,[0, 6, 2, 1, 9, 8, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5240846807465543,[0, 6, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18829432209040359,[0, 6, 2, 7, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33725264646893023,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t35300 : CornerProof.Search := .done
def c2468 : Cut := ⟨2468,[(0,9432317002704587),(123799160660497704,125567720098504814),(8842797190035550,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-19037877553598949,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]⟩
def f2468 : AnnotatedLeaf := [⟨⟨2675326318360781,[9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9074076186923892,[9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2014891231893060,[9, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31785473568813448,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4016490575887988,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22491336156048764,[9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2468 : CornerProof.Search := .done
def c2495 : Cut := ⟨2495,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2495 : AnnotatedLeaf := [⟨⟨19236922336904432,[0, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12333480417879135,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16756426561126677,[0, 2, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3789651332107694,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7234234122232619,[0, 2, 8, 3, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12706879267677375,[2, 5, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t2495 : CornerProof.Search := .done
def c2539 : Cut := ⟨2539,[(2358079250676146,4716158501352293),(120262041784483484,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f2539 : AnnotatedLeaf := [⟨⟨373550675522579,[2, 3, 11, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10002381301684024,[0, 9, 8, 3, 1, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11224455256754120,[0, 8, 3, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11657342334666656,[0, 8, 5, 3, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6002057411462058,[2, 3, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32797807057838495,[2, 3, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t2539 : CornerProof.Search := .done
def c2583 : Cut := ⟨2583,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-2719696793371279),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f2583 : AnnotatedLeaf := [⟨⟨10732796830639608,[2, 7, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨1329554627547356,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨3397662412264951,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12375643681717850,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8848047232056489,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35373889253701679,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2583 : CornerProof.Search := .done
def c2589 : Cut := ⟨2589,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f2589 : AnnotatedLeaf := [⟨⟨5997531900319517,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5752143078227291,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10360727310070306,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6101462585916985,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5891901087846619,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37953828075547215,[2, 7, 10, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2589 : CornerProof.Search := .done
def c2598 : Cut := ⟨2598,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-6119317785085377,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f2598 : AnnotatedLeaf := [⟨⟨3171984801152000,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10104879966606482,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨16161285941676405,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6272841551229162,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17897716295974713,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18448885481289170,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2598 : CornerProof.Search := .done
def c2603 : Cut := ⟨2603,[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f2603 : AnnotatedLeaf := [⟨⟨12461097706775053,[9, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13231174403242145,[4, 0, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17171805266218654,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8907029606461235,[9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14396110285510782,[9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5890376769720063,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t2603 : CornerProof.Search := .done
def cuts : List Cut := [c35041,c35074,c35079,c35096,c35107,c35206,c35224,c35227,c35243,c35272,c35300,c2468,c2495,c2539,c2583,c2589,c2598,c2603]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f35041,t35041,c35041.box),(f35074,t35074,c35074.box),(f35079,t35079,c35079.box),(f35096,t35096,c35096.box),(f35107,t35107,c35107.box),(f35206,t35206,c35206.box),(f35224,t35224,c35224.box),(f35227,t35227,c35227.box),(f35243,t35243,c35243.box),(f35272,t35272,c35272.box),(f35300,t35300,c35300.box),(f2468,t2468,c2468.box),(f2495,t2495,c2495.box),(f2539,t2539,c2539.box),(f2583,t2583,c2583.box),(f2589,t2589,c2589.box),(f2598,t2598,c2598.box),(f2603,t2603,c2603.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check35041 : FifthStrict.CornerKernel.rawCheck f35041 t35041 c35041.box = true := check_of_batch batchCheckOK 0 rfl
theorem area35041 : StrictCut c35041 := physical c35041 f35041 t35041 check35041
theorem check35074 : FifthStrict.CornerKernel.rawCheck f35074 t35074 c35074.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35074 : StrictCut c35074 := physical c35074 f35074 t35074 check35074
theorem check35079 : FifthStrict.CornerKernel.rawCheck f35079 t35079 c35079.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35079 : StrictCut c35079 := physical c35079 f35079 t35079 check35079
theorem check35096 : FifthStrict.CornerKernel.rawCheck f35096 t35096 c35096.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35096 : StrictCut c35096 := physical c35096 f35096 t35096 check35096
theorem check35107 : FifthStrict.CornerKernel.rawCheck f35107 t35107 c35107.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35107 : StrictCut c35107 := physical c35107 f35107 t35107 check35107
theorem check35206 : FifthStrict.CornerKernel.rawCheck f35206 t35206 c35206.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35206 : StrictCut c35206 := physical c35206 f35206 t35206 check35206
theorem check35224 : FifthStrict.CornerKernel.rawCheck f35224 t35224 c35224.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35224 : StrictCut c35224 := physical c35224 f35224 t35224 check35224
theorem check35227 : FifthStrict.CornerKernel.rawCheck f35227 t35227 c35227.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35227 : StrictCut c35227 := physical c35227 f35227 t35227 check35227
theorem check35243 : FifthStrict.CornerKernel.rawCheck f35243 t35243 c35243.box = true := check_of_batch batchCheckOK 8 rfl
theorem area35243 : StrictCut c35243 := physical c35243 f35243 t35243 check35243
theorem check35272 : FifthStrict.CornerKernel.rawCheck f35272 t35272 c35272.box = true := check_of_batch batchCheckOK 9 rfl
theorem area35272 : StrictCut c35272 := physical c35272 f35272 t35272 check35272
theorem check35300 : FifthStrict.CornerKernel.rawCheck f35300 t35300 c35300.box = true := check_of_batch batchCheckOK 10 rfl
theorem area35300 : StrictCut c35300 := physical c35300 f35300 t35300 check35300
theorem check2468 : FifthStrict.CornerKernel.rawCheck f2468 t2468 c2468.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2468 : StrictCut c2468 := physical c2468 f2468 t2468 check2468
theorem check2495 : FifthStrict.CornerKernel.rawCheck f2495 t2495 c2495.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2495 : StrictCut c2495 := physical c2495 f2495 t2495 check2495
theorem check2539 : FifthStrict.CornerKernel.rawCheck f2539 t2539 c2539.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2539 : StrictCut c2539 := physical c2539 f2539 t2539 check2539
theorem check2583 : FifthStrict.CornerKernel.rawCheck f2583 t2583 c2583.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2583 : StrictCut c2583 := physical c2583 f2583 t2583 check2583
theorem check2589 : FifthStrict.CornerKernel.rawCheck f2589 t2589 c2589.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2589 : StrictCut c2589 := physical c2589 f2589 t2589 check2589
theorem check2598 : FifthStrict.CornerKernel.rawCheck f2598 t2598 c2598.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2598 : StrictCut c2598 := physical c2598 f2598 t2598 check2598
theorem check2603 : FifthStrict.CornerKernel.rawCheck f2603 t2603 c2603.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2603 : StrictCut c2603 := physical c2603 f2603 t2603 check2603
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35041
  · exact area35074
  · exact area35079
  · exact area35096
  · exact area35107
  · exact area35206
  · exact area35224
  · exact area35227
  · exact area35243
  · exact area35272
  · exact area35300
  · exact area2468
  · exact area2495
  · exact area2539
  · exact area2583
  · exact area2589
  · exact area2598
  · exact area2603
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0706
