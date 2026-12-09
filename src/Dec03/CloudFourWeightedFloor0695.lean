import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0695
def c31916 : Cut := ⟨31916,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,14148475504056880),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31916 : AnnotatedLeaf := [⟨⟨93836425375139,[2, 10, 11, 5, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨3611425660491701,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨148375088920190,[0, 9, 2, 7, 1, 8, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨12001154096492057,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨56202802766648847,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31916 : CornerProof.Search := .done
def c31917 : Cut := ⟨31917,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31917 : AnnotatedLeaf := [⟨⟨20348870577267699,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12032342929034682,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14808486759271511,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16407313626151983,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨8460580146202059,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31917 : CornerProof.Search := .done
def c31918 : Cut := ⟨31918,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(0,679924198342819),(-6458161865649292,-5919981710178518),(-4079545190056918,-3399620991714099),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31918 : AnnotatedLeaf := [⟨⟨1138261097731193,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4082538638574699,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23056646859800636,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13186908126232220,[0, 6, 2, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨30593239315589187,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t31918 : CornerProof.Search := .done
def c31925 : Cut := ⟨31925,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-2039772595028460,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31925 : AnnotatedLeaf := [⟨⟨15815715663011418,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22216779883778590,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16476799917004261,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13271511681154999,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4276786892978665,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t31925 : CornerProof.Search := .done
def c31931 : Cut := ⟨31931,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31931 : AnnotatedLeaf := [⟨⟨13942678666051194,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12213523678792519,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33103878468390414,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12628322426238317,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨169190798455490,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31931 : CornerProof.Search := .done
def c31934 : Cut := ⟨31934,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f31934 : AnnotatedLeaf := [⟨⟨5764808425371221,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1500529573531756,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨30462774058607949,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17091331163287451,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17238150817129558,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t31934 : CornerProof.Search := .done
def c31952 : Cut := ⟨31952,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2039772595028458),(-3229080932824647,-2152720621883098)]⟩
def f31952 : AnnotatedLeaf := [⟨⟨3869541006367141,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5641489197285090,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44869409492582812,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13733865990707632,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3943288350985258,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t31952 : CornerProof.Search := .done
def c31955 : Cut := ⟨31955,[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-10225422953944712),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f31955 : AnnotatedLeaf := [⟨⟨3869541006367141,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5641489197285090,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨44869409492582812,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13733865990707632,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3943288350985258,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t31955 : CornerProof.Search := .done
def c31973 : Cut := ⟨31973,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-1076360310941549,0)]⟩
def f31973 : AnnotatedLeaf := [⟨⟨11803089111332718,[0, 2, 1, 3, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4199609755199140,[0, 9, 6, 2, 3, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12356246870622997,[0, 2, 7, 3, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26440073767399363,[0, 6, 2, 7, 1, 3, 11, 8, 4, 5]⟩,(.cut 2 8 true (.side 7 true) (.cut 1 6 true (.side 1 true) (.cut 0 4 true (.side 1 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨17258574533373716,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31973 : CornerProof.Search := .done
def c32035 : Cut := ⟨32035,[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32035 : AnnotatedLeaf := [⟨⟨30334459989577926,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13111618402000629,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8074420185103478,[2, 7, 10, 1, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨1191518578392510,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19345576882853391,[0, 9, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32035 : CornerProof.Search := .done
def c32052 : Cut := ⟨32052,[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,10611356628042660),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(13598483966856391,14278408165199210),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32052 : AnnotatedLeaf := [⟨⟨14714277579962414,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6026192802350571,[0, 9, 6, 2, 7, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15171817649599778,[0, 6, 2, 7, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19387683017353514,[0, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16757622988661656,[0, 6, 2, 7, 3, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t32052 : CornerProof.Search := .done
def c32057 : Cut := ⟨32057,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32057 : AnnotatedLeaf := [⟨⟨5250459661289479,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18696207627080253,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12352114944061542,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21114430725625000,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14644381079871658,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t32057 : CornerProof.Search := .done
def c32058 : Cut := ⟨32058,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(9518938776799473,10198862975142293),(-10225422953944712,-9687242798473938),(11558711371827932,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32058 : AnnotatedLeaf := [⟨⟨5250459661289479,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18696207627080253,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12352114944061542,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21114430725625000,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14644381079871658,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t32058 : CornerProof.Search := .done
def c32072 : Cut := ⟨32072,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(10538825074313703,10878787173485113),(-9687242798473938,-9149062643003164),(10878787173485113,11558711371827932),(-11839963420357035,-10763603109415486),(3399620991714097,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32072 : AnnotatedLeaf := [⟨⟨5250459661289479,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18696207627080253,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12352114944061542,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21114430725625000,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14644381079871658,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t32072 : CornerProof.Search := .done
def c32090 : Cut := ⟨32090,[(56593902016227524,61310060517579817),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-11301783264886261,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-1614540466412324,-1076360310941549)]⟩
def f32090 : AnnotatedLeaf := [⟨⟨1607975371077121,[2, 1, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18605746360713643,[2, 1, 4, 0, 9, 5]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11040624278296251,[2, 10, 1, 4, 0, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35080081259483461,[2, 6, 10, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 5 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5723166768357458,[2, 10, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t32090 : CornerProof.Search := .done
def c32114 : Cut := ⟨32114,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f32114 : AnnotatedLeaf := [⟨⟨20147359281755218,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17752164639761711,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5018305220143564,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20712151171395327,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8427613724872113,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t32114 : CornerProof.Search := .done
def c32119 : Cut := ⟨32119,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-11995733203692585,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]⟩
def f32119 : AnnotatedLeaf := [⟨⟨26425767183640449,[0, 6, 2, 7, 12, 9, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4254841532286791,[0, 6, 2, 7, 3, 8, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6727983897696931,[0, 11, 6, 2, 7, 9, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17795275599615417,[0, 11, 2, 7, 9, 1, 8, 5, 10]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16853725824688345,[0, 6, 2, 7, 9, 1, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32119 : CornerProof.Search := .done
def c32129 : Cut := ⟨32129,[(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(0,1076360310941548)]⟩
def f32129 : AnnotatedLeaf := [⟨⟨20147359281755218,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17752164639761711,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5018305220143564,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20712151171395327,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8427613724872113,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t32129 : CornerProof.Search := .done
def cuts : List Cut := [c31916,c31917,c31918,c31925,c31931,c31934,c31952,c31955,c31973,c32035,c32052,c32057,c32058,c32072,c32090,c32114,c32119,c32129]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31916,t31916,c31916.box),(f31917,t31917,c31917.box),(f31918,t31918,c31918.box),(f31925,t31925,c31925.box),(f31931,t31931,c31931.box),(f31934,t31934,c31934.box),(f31952,t31952,c31952.box),(f31955,t31955,c31955.box),(f31973,t31973,c31973.box),(f32035,t32035,c32035.box),(f32052,t32052,c32052.box),(f32057,t32057,c32057.box),(f32058,t32058,c32058.box),(f32072,t32072,c32072.box),(f32090,t32090,c32090.box),(f32114,t32114,c32114.box),(f32119,t32119,c32119.box),(f32129,t32129,c32129.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31916 : FifthStrict.CornerKernel.rawCheck f31916 t31916 c31916.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31916 : StrictCut c31916 := physical c31916 f31916 t31916 check31916
theorem check31917 : FifthStrict.CornerKernel.rawCheck f31917 t31917 c31917.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31917 : StrictCut c31917 := physical c31917 f31917 t31917 check31917
theorem check31918 : FifthStrict.CornerKernel.rawCheck f31918 t31918 c31918.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31918 : StrictCut c31918 := physical c31918 f31918 t31918 check31918
theorem check31925 : FifthStrict.CornerKernel.rawCheck f31925 t31925 c31925.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31925 : StrictCut c31925 := physical c31925 f31925 t31925 check31925
theorem check31931 : FifthStrict.CornerKernel.rawCheck f31931 t31931 c31931.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31931 : StrictCut c31931 := physical c31931 f31931 t31931 check31931
theorem check31934 : FifthStrict.CornerKernel.rawCheck f31934 t31934 c31934.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31934 : StrictCut c31934 := physical c31934 f31934 t31934 check31934
theorem check31952 : FifthStrict.CornerKernel.rawCheck f31952 t31952 c31952.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31952 : StrictCut c31952 := physical c31952 f31952 t31952 check31952
theorem check31955 : FifthStrict.CornerKernel.rawCheck f31955 t31955 c31955.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31955 : StrictCut c31955 := physical c31955 f31955 t31955 check31955
theorem check31973 : FifthStrict.CornerKernel.rawCheck f31973 t31973 c31973.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31973 : StrictCut c31973 := physical c31973 f31973 t31973 check31973
theorem check32035 : FifthStrict.CornerKernel.rawCheck f32035 t32035 c32035.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32035 : StrictCut c32035 := physical c32035 f32035 t32035 check32035
theorem check32052 : FifthStrict.CornerKernel.rawCheck f32052 t32052 c32052.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32052 : StrictCut c32052 := physical c32052 f32052 t32052 check32052
theorem check32057 : FifthStrict.CornerKernel.rawCheck f32057 t32057 c32057.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32057 : StrictCut c32057 := physical c32057 f32057 t32057 check32057
theorem check32058 : FifthStrict.CornerKernel.rawCheck f32058 t32058 c32058.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32058 : StrictCut c32058 := physical c32058 f32058 t32058 check32058
theorem check32072 : FifthStrict.CornerKernel.rawCheck f32072 t32072 c32072.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32072 : StrictCut c32072 := physical c32072 f32072 t32072 check32072
theorem check32090 : FifthStrict.CornerKernel.rawCheck f32090 t32090 c32090.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32090 : StrictCut c32090 := physical c32090 f32090 t32090 check32090
theorem check32114 : FifthStrict.CornerKernel.rawCheck f32114 t32114 c32114.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32114 : StrictCut c32114 := physical c32114 f32114 t32114 check32114
theorem check32119 : FifthStrict.CornerKernel.rawCheck f32119 t32119 c32119.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32119 : StrictCut c32119 := physical c32119 f32119 t32119 check32119
theorem check32129 : FifthStrict.CornerKernel.rawCheck f32129 t32129 c32129.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32129 : StrictCut c32129 := physical c32129 f32129 t32129 check32129
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31916
  · exact area31917
  · exact area31918
  · exact area31925
  · exact area31931
  · exact area31934
  · exact area31952
  · exact area31955
  · exact area31973
  · exact area32035
  · exact area32052
  · exact area32057
  · exact area32058
  · exact area32072
  · exact area32090
  · exact area32114
  · exact area32119
  · exact area32129
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0695
