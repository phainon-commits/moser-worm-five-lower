import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0704
def c33877 : Cut := ⟨33877,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f33877 : AnnotatedLeaf := [⟨⟨14930686509742546,[0, 9, 2, 10, 3, 8, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15684072795456472,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨12580169014853918,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22565716787860339,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6296948930014658,[0, 9, 6, 2, 7, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t33877 : CornerProof.Search := .done
def c33878 : Cut := ⟨33878,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,10611356628042660),(2719696793371278,5439393586742556),(-3767261088295421,-3229080932824647),(0,1359848396685639),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33878 : AnnotatedLeaf := [⟨⟨884434477760397,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1462192051161479,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26348668565155658,[0, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14859481212855694,[0, 9, 6, 2, 1, 11, 3, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨28502817730994706,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33878 : CornerProof.Search := .done
def c33879 : Cut := ⟨33879,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]⟩
def f33879 : AnnotatedLeaf := [⟨⟨11739970250032105,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16304312411563942,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5190378178245383,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17012423324923382,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21810509873163121,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33879 : CornerProof.Search := .done
def c33899 : Cut := ⟨33899,[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33899 : AnnotatedLeaf := [⟨⟨16330389350600717,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5114947068942329,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23356915440198668,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15591918842752370,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11663423335433850,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t33899 : CornerProof.Search := .done
def c33926 : Cut := ⟨33926,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-1076360310941549)]⟩
def f33926 : AnnotatedLeaf := [⟨⟨12119944871436010,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨439556800448064,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38297782535067450,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4641637410549236,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16558672420427174,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33926 : CornerProof.Search := .done
def c33949 : Cut := ⟨33949,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(-11301783264886261,-10763603109415486),(10878787173485113,11558711371827932),(-12581183861428180,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33949 : AnnotatedLeaf := [⟨⟨9680410729752824,[0, 9, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17550591086487982,[0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24303556998477877,[0, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11838116944509812,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8684918278699439,[0, 9, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩]
def t33949 : CornerProof.Search := .done
def c33950 : Cut := ⟨33950,[(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(10538825074313703,10878787173485113),(-11301783264886261,-10763603109415486),(10878787173485113,11558711371827932),(-12916323731298583,-11839963420357035),(3514523400663029,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33950 : AnnotatedLeaf := [⟨⟨9680410729752824,[0, 9, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17550591086487982,[0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24303556998477877,[0, 2, 7, 10, 1, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11838116944509812,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8684918278699439,[0, 9, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩]
def t33950 : CornerProof.Search := .done
def c33955 : Cut := ⟨33955,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(10538825074313703,10878787173485113),(-11301783264886261,-10763603109415486),(11558711371827932,11898673470999342),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33955 : AnnotatedLeaf := [⟨⟨9680410729752824,[0, 9, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17550591086487982,[0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24303556998477877,[0, 2, 7, 10, 1, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11838116944509812,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8684918278699439,[0, 9, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩]
def t33955 : CornerProof.Search := .done
def c33989 : Cut := ⟨33989,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-3229080932824647,-1076360310941549)]⟩
def f33989 : AnnotatedLeaf := [⟨⟨14897289241127161,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5211108787762125,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6143599410850705,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨45709174386050753,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨96422212137190,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t33989 : CornerProof.Search := .done
def c34006 : Cut := ⟨34006,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f34006 : AnnotatedLeaf := [⟨⟨32365918889313941,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3045040142056808,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6804967348786309,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6434060827794958,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23407606829975917,[0, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t34006 : CornerProof.Search := .done
def c34089 : Cut := ⟨34089,[(60131020892241743,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(9858900875970883,10198862975142293),(-5783929046299565,-4305441243766195),(0,339962099171409),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34089 : AnnotatedLeaf := [⟨⟨24324692211385141,[0, 2, 5, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29996604557218610,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨206390026974412,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9166099003788767,[0, 8, 2, 5, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8363808238561003,[5, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t34089 : CornerProof.Search := .done
def c34090 : Cut := ⟨34090,[(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f34090 : AnnotatedLeaf := [⟨⟨17550587645274056,[5, 10, 3, 1, 4, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9020329742662101,[0, 5, 10, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13617300163832033,[0, 9, 2, 10, 3, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨12096497546485403,[0, 5, 10, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19772878939674341,[2, 3, 1, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t34090 : CornerProof.Search := .done
def c34253 : Cut := ⟨34253,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f34253 : AnnotatedLeaf := [⟨⟨19657160837002419,[2, 8, 10, 1, 6, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20147441715642797,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9670721000967356,[2, 8, 3, 1, 6, 4, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1433311221893697,[2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21148959262421664,[2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t34253 : CornerProof.Search := .done
def c34294 : Cut := ⟨34294,[(63668139768255964,64257659580925000),(84890853024341283,85775132743344838),(5084608384270441,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f34294 : AnnotatedLeaf := [⟨⟨20756886615444300,[0, 9, 5, 10, 3, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9091610402700782,[0, 2, 10, 1, 11, 7, 12]⟩,.terminal⟩,⟨⟨9830756161524387,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19099835555256520,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13278505303001944,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t34294 : CornerProof.Search := .done
def c34349 : Cut := ⟨34349,[(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8559025519407054)]⟩
def f34349 : AnnotatedLeaf := [⟨⟨10388394111559212,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6667486156578008,[0, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17478368858326046,[8, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨23278246057425932,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14245098854038735,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t34349 : CornerProof.Search := .done
def c34366 : Cut := ⟨34366,[(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,0),(10763603109415485,11839963420357033),(1359848396685639,2039772595028458),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f34366 : AnnotatedLeaf := [⟨⟨19251940993762459,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13480624116089759,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1436705062515290,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19984709006995362,[4, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17903614858565064,[4, 7, 0, 2, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34366 : CornerProof.Search := .done
def c34463 : Cut := ⟨34463,[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4824724295200521),(9518938776799473,10878787173485113),(-10003056101047428,-8610882487532389),(2719696793371278,5439393586742556),(-1076360310941549,-807270233206162)]⟩
def f34463 : AnnotatedLeaf := [⟨⟨9216092850762658,[0, 2, 10, 1, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3101254868284221,[0, 8, 10, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5757242011944460,[8, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14362135000202821,[0, 9, 8, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨39620869306733774,[0, 7, 8, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t34463 : CornerProof.Search := .done
def c34485 : Cut := ⟨34485,[(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(0,5439393586742556),(865819550377769,4305441243766194)]⟩
def f34485 : AnnotatedLeaf := [⟨⟨15662996437919463,[0, 8, 5, 9, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1809742398990842,[0, 8, 5, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨26973749071823594,[0, 8, 5, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17158365965641634,[0, 8, 5, 1, 6, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10452740163552400,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34485 : CornerProof.Search := .done
def cuts : List Cut := [c33877,c33878,c33879,c33899,c33926,c33949,c33950,c33955,c33989,c34006,c34089,c34090,c34253,c34294,c34349,c34366,c34463,c34485]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33877,t33877,c33877.box),(f33878,t33878,c33878.box),(f33879,t33879,c33879.box),(f33899,t33899,c33899.box),(f33926,t33926,c33926.box),(f33949,t33949,c33949.box),(f33950,t33950,c33950.box),(f33955,t33955,c33955.box),(f33989,t33989,c33989.box),(f34006,t34006,c34006.box),(f34089,t34089,c34089.box),(f34090,t34090,c34090.box),(f34253,t34253,c34253.box),(f34294,t34294,c34294.box),(f34349,t34349,c34349.box),(f34366,t34366,c34366.box),(f34463,t34463,c34463.box),(f34485,t34485,c34485.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33877 : FifthStrict.CornerKernel.rawCheck f33877 t33877 c33877.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33877 : StrictCut c33877 := physical c33877 f33877 t33877 check33877
theorem check33878 : FifthStrict.CornerKernel.rawCheck f33878 t33878 c33878.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33878 : StrictCut c33878 := physical c33878 f33878 t33878 check33878
theorem check33879 : FifthStrict.CornerKernel.rawCheck f33879 t33879 c33879.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33879 : StrictCut c33879 := physical c33879 f33879 t33879 check33879
theorem check33899 : FifthStrict.CornerKernel.rawCheck f33899 t33899 c33899.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33899 : StrictCut c33899 := physical c33899 f33899 t33899 check33899
theorem check33926 : FifthStrict.CornerKernel.rawCheck f33926 t33926 c33926.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33926 : StrictCut c33926 := physical c33926 f33926 t33926 check33926
theorem check33949 : FifthStrict.CornerKernel.rawCheck f33949 t33949 c33949.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33949 : StrictCut c33949 := physical c33949 f33949 t33949 check33949
theorem check33950 : FifthStrict.CornerKernel.rawCheck f33950 t33950 c33950.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33950 : StrictCut c33950 := physical c33950 f33950 t33950 check33950
theorem check33955 : FifthStrict.CornerKernel.rawCheck f33955 t33955 c33955.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33955 : StrictCut c33955 := physical c33955 f33955 t33955 check33955
theorem check33989 : FifthStrict.CornerKernel.rawCheck f33989 t33989 c33989.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33989 : StrictCut c33989 := physical c33989 f33989 t33989 check33989
theorem check34006 : FifthStrict.CornerKernel.rawCheck f34006 t34006 c34006.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34006 : StrictCut c34006 := physical c34006 f34006 t34006 check34006
theorem check34089 : FifthStrict.CornerKernel.rawCheck f34089 t34089 c34089.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34089 : StrictCut c34089 := physical c34089 f34089 t34089 check34089
theorem check34090 : FifthStrict.CornerKernel.rawCheck f34090 t34090 c34090.box = true := check_of_batch batchCheckOK 11 rfl
theorem area34090 : StrictCut c34090 := physical c34090 f34090 t34090 check34090
theorem check34253 : FifthStrict.CornerKernel.rawCheck f34253 t34253 c34253.box = true := check_of_batch batchCheckOK 12 rfl
theorem area34253 : StrictCut c34253 := physical c34253 f34253 t34253 check34253
theorem check34294 : FifthStrict.CornerKernel.rawCheck f34294 t34294 c34294.box = true := check_of_batch batchCheckOK 13 rfl
theorem area34294 : StrictCut c34294 := physical c34294 f34294 t34294 check34294
theorem check34349 : FifthStrict.CornerKernel.rawCheck f34349 t34349 c34349.box = true := check_of_batch batchCheckOK 14 rfl
theorem area34349 : StrictCut c34349 := physical c34349 f34349 t34349 check34349
theorem check34366 : FifthStrict.CornerKernel.rawCheck f34366 t34366 c34366.box = true := check_of_batch batchCheckOK 15 rfl
theorem area34366 : StrictCut c34366 := physical c34366 f34366 t34366 check34366
theorem check34463 : FifthStrict.CornerKernel.rawCheck f34463 t34463 c34463.box = true := check_of_batch batchCheckOK 16 rfl
theorem area34463 : StrictCut c34463 := physical c34463 f34463 t34463 check34463
theorem check34485 : FifthStrict.CornerKernel.rawCheck f34485 t34485 c34485.box = true := check_of_batch batchCheckOK 17 rfl
theorem area34485 : StrictCut c34485 := physical c34485 f34485 t34485 check34485
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33877
  · exact area33878
  · exact area33879
  · exact area33899
  · exact area33926
  · exact area33949
  · exact area33950
  · exact area33955
  · exact area33989
  · exact area34006
  · exact area34089
  · exact area34090
  · exact area34253
  · exact area34294
  · exact area34349
  · exact area34366
  · exact area34463
  · exact area34485
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0704
