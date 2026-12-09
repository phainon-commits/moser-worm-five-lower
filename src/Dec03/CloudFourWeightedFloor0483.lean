import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0483
def c15991 : Cut := ⟨15991,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15991 : AnnotatedLeaf := [⟨⟨19733736153956149,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18614936225969270,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10473798058661262,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23235123599341253,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15991 : CornerProof.Search := .done
def c15995 : Cut := ⟨15995,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15995 : AnnotatedLeaf := [⟨⟨4605587131120024,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨33489573192172313,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4285944760376595,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29676488954259002,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t15995 : CornerProof.Search := .done
def c15998 : Cut := ⟨15998,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15998 : AnnotatedLeaf := [⟨⟨19733736153956149,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18614936225969270,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10473798058661262,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23235123599341253,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15998 : CornerProof.Search := .done
def c16000 : Cut := ⟨16000,[(61310060517579817,63668139768255964),(335584153361849134,336026293221350912),(1768559438007110,3537118876014220),(8839014578456653,9518938776799473),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f16000 : AnnotatedLeaf := [⟨⟨41343671624444471,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8334393103695622,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14115320807088319,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8264208502699522,[2, 7, 10, 1, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t16000 : CornerProof.Search := .done
def c16007 : Cut := ⟨16007,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f16007 : AnnotatedLeaf := [⟨⟨34425582132836962,[0, 6, 2, 10, 3, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1065168253377983,[0, 6, 2, 10, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21466278784883329,[0, 6, 2, 10, 11, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15100564866829660,[0, 9, 6, 2, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩]
def t16007 : CornerProof.Search := .done
def c16038 : Cut := ⟨16038,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16038 : AnnotatedLeaf := [⟨⟨12809374972726986,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28198282393993368,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12343297087468521,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18706639583739059,[4, 0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16038 : CornerProof.Search := .done
def c16043 : Cut := ⟨16043,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5306940920261740,0),(-4305441243766195,-2152720621883098)]⟩
def f16043 : AnnotatedLeaf := [⟨⟨5597813653984635,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9568794318790403,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨39144331651860611,[4, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17746654413292285,[4, 0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩]
def t16043 : CornerProof.Search := .done
def c16047 : Cut := ⟨16047,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16047 : AnnotatedLeaf := [⟨⟨11930014216041782,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2599695820655707,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17377702851389514,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40150181149840931,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16047 : CornerProof.Search := .done
def c16048 : Cut := ⟨16048,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16048 : AnnotatedLeaf := [⟨⟨22932970759272691,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1014057369581317,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20800934918276527,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27309630990797399,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16048 : CornerProof.Search := .done
def c16051 : Cut := ⟨16051,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16051 : AnnotatedLeaf := [⟨⟨22932970759272691,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1014057369581317,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20800934918276527,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨27309630990797399,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16051 : CornerProof.Search := .done
def c16052 : Cut := ⟨16052,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16052 : AnnotatedLeaf := [⟨⟨4113550789979281,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨6017185386923048,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 4 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal)))⟩,⟨⟨12999100036564840,[4, 0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨48927757824460765,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t16052 : CornerProof.Search := .done
def c16055 : Cut := ⟨16055,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16055 : AnnotatedLeaf := [⟨⟨10977076697091279,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9804341226448711,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8125412181995394,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨43150763932392550,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16055 : CornerProof.Search := .done
def c16062 : Cut := ⟨16062,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-13938446066027803,-13598483966856393),(-9149062643003164,-9014517604135471),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f16062 : AnnotatedLeaf := [⟨⟨11885948991604970,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8855641021604176,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28615881255684168,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨22700122769034620,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t16062 : CornerProof.Search := .done
def c16091 : Cut := ⟨16091,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16091 : AnnotatedLeaf := [⟨⟨7316475969089663,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19452755996743751,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29252922844907911,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16035439227186609,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t16091 : CornerProof.Search := .done
def c16118 : Cut := ⟨16118,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16118 : AnnotatedLeaf := [⟨⟨21204850209629174,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨18844133615534058,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5403509259796129,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨26605100952968573,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t16118 : CornerProof.Search := .done
def c16126 : Cut := ⟨16126,[(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-9956332876209325,-9687242798473938),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f16126 : AnnotatedLeaf := [⟨⟨766906090274999,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13248790539411763,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35337000558076060,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22704896850165112,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t16126 : CornerProof.Search := .done
def c16131 : Cut := ⟨16131,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f16131 : AnnotatedLeaf := [⟨⟨8774242313420735,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11740804893143847,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨16828121976940544,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨34714424854422808,[6, 2, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩]
def t16131 : CornerProof.Search := .done
def c16135 : Cut := ⟨16135,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f16135 : AnnotatedLeaf := [⟨⟨766906090274999,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13248790539411763,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35337000558076060,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22704896850165112,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t16135 : CornerProof.Search := .done
def cuts : List Cut := [c15991,c15995,c15998,c16000,c16007,c16038,c16043,c16047,c16048,c16051,c16052,c16055,c16062,c16091,c16118,c16126,c16131,c16135]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15991,t15991,c15991.box),(f15995,t15995,c15995.box),(f15998,t15998,c15998.box),(f16000,t16000,c16000.box),(f16007,t16007,c16007.box),(f16038,t16038,c16038.box),(f16043,t16043,c16043.box),(f16047,t16047,c16047.box),(f16048,t16048,c16048.box),(f16051,t16051,c16051.box),(f16052,t16052,c16052.box),(f16055,t16055,c16055.box),(f16062,t16062,c16062.box),(f16091,t16091,c16091.box),(f16118,t16118,c16118.box),(f16126,t16126,c16126.box),(f16131,t16131,c16131.box),(f16135,t16135,c16135.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15991 : FifthStrict.CornerKernel.rawCheck f15991 t15991 c15991.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15991 : StrictCut c15991 := physical c15991 f15991 t15991 check15991
theorem check15995 : FifthStrict.CornerKernel.rawCheck f15995 t15995 c15995.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15995 : StrictCut c15995 := physical c15995 f15995 t15995 check15995
theorem check15998 : FifthStrict.CornerKernel.rawCheck f15998 t15998 c15998.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15998 : StrictCut c15998 := physical c15998 f15998 t15998 check15998
theorem check16000 : FifthStrict.CornerKernel.rawCheck f16000 t16000 c16000.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16000 : StrictCut c16000 := physical c16000 f16000 t16000 check16000
theorem check16007 : FifthStrict.CornerKernel.rawCheck f16007 t16007 c16007.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16007 : StrictCut c16007 := physical c16007 f16007 t16007 check16007
theorem check16038 : FifthStrict.CornerKernel.rawCheck f16038 t16038 c16038.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16038 : StrictCut c16038 := physical c16038 f16038 t16038 check16038
theorem check16043 : FifthStrict.CornerKernel.rawCheck f16043 t16043 c16043.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16043 : StrictCut c16043 := physical c16043 f16043 t16043 check16043
theorem check16047 : FifthStrict.CornerKernel.rawCheck f16047 t16047 c16047.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16047 : StrictCut c16047 := physical c16047 f16047 t16047 check16047
theorem check16048 : FifthStrict.CornerKernel.rawCheck f16048 t16048 c16048.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16048 : StrictCut c16048 := physical c16048 f16048 t16048 check16048
theorem check16051 : FifthStrict.CornerKernel.rawCheck f16051 t16051 c16051.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16051 : StrictCut c16051 := physical c16051 f16051 t16051 check16051
theorem check16052 : FifthStrict.CornerKernel.rawCheck f16052 t16052 c16052.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16052 : StrictCut c16052 := physical c16052 f16052 t16052 check16052
theorem check16055 : FifthStrict.CornerKernel.rawCheck f16055 t16055 c16055.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16055 : StrictCut c16055 := physical c16055 f16055 t16055 check16055
theorem check16062 : FifthStrict.CornerKernel.rawCheck f16062 t16062 c16062.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16062 : StrictCut c16062 := physical c16062 f16062 t16062 check16062
theorem check16091 : FifthStrict.CornerKernel.rawCheck f16091 t16091 c16091.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16091 : StrictCut c16091 := physical c16091 f16091 t16091 check16091
theorem check16118 : FifthStrict.CornerKernel.rawCheck f16118 t16118 c16118.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16118 : StrictCut c16118 := physical c16118 f16118 t16118 check16118
theorem check16126 : FifthStrict.CornerKernel.rawCheck f16126 t16126 c16126.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16126 : StrictCut c16126 := physical c16126 f16126 t16126 check16126
theorem check16131 : FifthStrict.CornerKernel.rawCheck f16131 t16131 c16131.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16131 : StrictCut c16131 := physical c16131 f16131 t16131 check16131
theorem check16135 : FifthStrict.CornerKernel.rawCheck f16135 t16135 c16135.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16135 : StrictCut c16135 := physical c16135 f16135 t16135 check16135
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15991
  · exact area15995
  · exact area15998
  · exact area16000
  · exact area16007
  · exact area16038
  · exact area16043
  · exact area16047
  · exact area16048
  · exact area16051
  · exact area16052
  · exact area16055
  · exact area16062
  · exact area16091
  · exact area16118
  · exact area16126
  · exact area16131
  · exact area16135
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0483
