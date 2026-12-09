import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0542
def c29116 : Cut := ⟨29116,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,14148475504056880),(-13598483966856393,-12238635570170754),(6458161865649291,7470117099039740),(-14958332363542032,-13598483966856393),(7534522176590839,8072702332061613),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f29116 : AnnotatedLeaf := [⟨⟨1701621636461594,[7, 0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24109420293312020,[7, 0, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨16890718336823698,[9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29355833771330622,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t29116 : CornerProof.Search := .done
def c29127 : Cut := ⟨29127,[(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,8610882487532388)]⟩
def f29127 : AnnotatedLeaf := [⟨⟨36401829311407937,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6159977381399586,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28558119383900207,[9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨937667961220205,[9, 10, 1, 11, 4, 7]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩]
def t29127 : CornerProof.Search := .done
def c29129 : Cut := ⟨29129,[(9432317002704587,14148475504056880),(120262041784483484,134410517288540364),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(5057149667649560,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]⟩
def f29129 : AnnotatedLeaf := [⟨⟨8047373511296530,[4, 7, 9, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10783264960697456,[4, 12, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27719555546409690,[2, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25507400019524259,[4, 7, 12, 2, 5, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t29129 : CornerProof.Search := .done
def c29145 : Cut := ⟨29145,[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-5484682505171334),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f29145 : AnnotatedLeaf := [⟨⟨39131676320722262,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8712690509133446,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3249856149241952,[0, 8, 10, 1, 11, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20963371058830273,[2, 10, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t29145 : CornerProof.Search := .done
def c29151 : Cut := ⟨29151,[(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-11301783264886261,-10763603109415486),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-1614540466412324,-1076360310941549)]⟩
def f29151 : AnnotatedLeaf := [⟨⟨1916002992813998,[0, 9, 2, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19753684630593518,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27334697134297518,[0, 8, 5, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨23053209280222900,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29151 : CornerProof.Search := .done
def c29160 : Cut := ⟨29160,[(66026219018932111,70742377520284405),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-16516222410529631,-16145404664123229),(-5180830042632201,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f29160 : AnnotatedLeaf := [⟨⟨2562531686784777,[0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨3065524317646980,[8, 2, 10, 1, 0, 9, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15517684877609796,[4, 9, 8, 5, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨50911853155886381,[0, 9, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29160 : CornerProof.Search := .done
def c29164 : Cut := ⟨29164,[(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16998104958570491,-16318180760227671),(-16505649399756446,-16145404664123229),(-5175654145652456,-2719696793371279),(-4305441243766195,-2278427976986023)]⟩
def f29164 : AnnotatedLeaf := [⟨⟨2562531686784777,[0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨3065524317646980,[8, 2, 10, 1, 0, 9, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15517684877609796,[4, 9, 8, 5, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨50911853155886381,[0, 9, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29164 : CornerProof.Search := .done
def c29165 : Cut := ⟨29165,[(73100456770960552,75458536021636699),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f29165 : AnnotatedLeaf := [⟨⟨8616763099165060,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18712173967243608,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9486631853112328,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨35242025118406938,[0, 9, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t29165 : CornerProof.Search := .done
def c29185 : Cut := ⟨29185,[(0,4716158501352293),(123799160660497704,125567720098504814),(5305678314021330,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]⟩
def f29185 : AnnotatedLeaf := [⟨⟨5391822532253003,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14380144210565532,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18748893743243975,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨33536733551865423,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t29185 : CornerProof.Search := .done
def c29207 : Cut := ⟨29207,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-13598483966856393,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f29207 : AnnotatedLeaf := [⟨⟨7916408762075002,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17887147896887546,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24271875075819251,[0, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21982162303146135,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t29207 : CornerProof.Search := .done
def c29224 : Cut := ⟨29224,[(0,1179039625338073),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(9687242798473936,10763603109415485),(2719696793371278,3399620991714097),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29224 : AnnotatedLeaf := [⟨⟨20240220191422272,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨28636504715558575,[0, 8, 3, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3197526552107466,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19983342578839621,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29224 : CornerProof.Search := .done
def c29242 : Cut := ⟨29242,[(9432317002704587,14148475504056880),(120262041784483484,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-10878787173485114,0),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f29242 : AnnotatedLeaf := [⟨⟨29274791892352857,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12490230316275309,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11923891566263988,[9, 8, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18368680263035780,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t29242 : CornerProof.Search := .done
def c29257 : Cut := ⟨29257,[(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-8159090380113836,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f29257 : AnnotatedLeaf := [⟨⟨24715045420053572,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17572309029158231,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12364693017094312,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17405546571621819,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t29257 : CornerProof.Search := .done
def c29270 : Cut := ⟨29270,[(0,2358079250676146),(119377762065479929,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29270 : AnnotatedLeaf := [⟨⟨4669882901906556,[0, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34539224884970118,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10377613852757179,[0, 9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22470872398294081,[0, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t29270 : CornerProof.Search := .done
def c29272 : Cut := ⟨29272,[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,14148475504056880),(-679924198342820,0),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29272 : AnnotatedLeaf := [⟨⟨18732922465755845,[0, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13796218003289404,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13426510087946374,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26101943480936312,[0, 9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29272 : CornerProof.Search := .done
def c29273 : Cut := ⟨29273,[(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29273 : AnnotatedLeaf := [⟨⟨18732922465755845,[0, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13796218003289404,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13426510087946374,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26101943480936312,[0, 9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29273 : CornerProof.Search := .done
def c29274 : Cut := ⟨29274,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(8610882487532388,9687242798473936),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29274 : AnnotatedLeaf := [⟨⟨3204575298013850,[7, 0, 9, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨32892415298565355,[0, 9, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13837762881189565,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22122840560159164,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29274 : CornerProof.Search := .done
def c29276 : Cut := ⟨29276,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29276 : AnnotatedLeaf := [⟨⟨9342549748958767,[0, 9, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40326706298598159,[0, 9, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18584728241396690,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3803609748974318,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29276 : CornerProof.Search := .done
def cuts : List Cut := [c29116,c29127,c29129,c29145,c29151,c29160,c29164,c29165,c29185,c29207,c29224,c29242,c29257,c29270,c29272,c29273,c29274,c29276]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29116,t29116,c29116.box),(f29127,t29127,c29127.box),(f29129,t29129,c29129.box),(f29145,t29145,c29145.box),(f29151,t29151,c29151.box),(f29160,t29160,c29160.box),(f29164,t29164,c29164.box),(f29165,t29165,c29165.box),(f29185,t29185,c29185.box),(f29207,t29207,c29207.box),(f29224,t29224,c29224.box),(f29242,t29242,c29242.box),(f29257,t29257,c29257.box),(f29270,t29270,c29270.box),(f29272,t29272,c29272.box),(f29273,t29273,c29273.box),(f29274,t29274,c29274.box),(f29276,t29276,c29276.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29116 : FifthStrict.CornerKernel.rawCheck f29116 t29116 c29116.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29116 : StrictCut c29116 := physical c29116 f29116 t29116 check29116
theorem check29127 : FifthStrict.CornerKernel.rawCheck f29127 t29127 c29127.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29127 : StrictCut c29127 := physical c29127 f29127 t29127 check29127
theorem check29129 : FifthStrict.CornerKernel.rawCheck f29129 t29129 c29129.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29129 : StrictCut c29129 := physical c29129 f29129 t29129 check29129
theorem check29145 : FifthStrict.CornerKernel.rawCheck f29145 t29145 c29145.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29145 : StrictCut c29145 := physical c29145 f29145 t29145 check29145
theorem check29151 : FifthStrict.CornerKernel.rawCheck f29151 t29151 c29151.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29151 : StrictCut c29151 := physical c29151 f29151 t29151 check29151
theorem check29160 : FifthStrict.CornerKernel.rawCheck f29160 t29160 c29160.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29160 : StrictCut c29160 := physical c29160 f29160 t29160 check29160
theorem check29164 : FifthStrict.CornerKernel.rawCheck f29164 t29164 c29164.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29164 : StrictCut c29164 := physical c29164 f29164 t29164 check29164
theorem check29165 : FifthStrict.CornerKernel.rawCheck f29165 t29165 c29165.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29165 : StrictCut c29165 := physical c29165 f29165 t29165 check29165
theorem check29185 : FifthStrict.CornerKernel.rawCheck f29185 t29185 c29185.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29185 : StrictCut c29185 := physical c29185 f29185 t29185 check29185
theorem check29207 : FifthStrict.CornerKernel.rawCheck f29207 t29207 c29207.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29207 : StrictCut c29207 := physical c29207 f29207 t29207 check29207
theorem check29224 : FifthStrict.CornerKernel.rawCheck f29224 t29224 c29224.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29224 : StrictCut c29224 := physical c29224 f29224 t29224 check29224
theorem check29242 : FifthStrict.CornerKernel.rawCheck f29242 t29242 c29242.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29242 : StrictCut c29242 := physical c29242 f29242 t29242 check29242
theorem check29257 : FifthStrict.CornerKernel.rawCheck f29257 t29257 c29257.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29257 : StrictCut c29257 := physical c29257 f29257 t29257 check29257
theorem check29270 : FifthStrict.CornerKernel.rawCheck f29270 t29270 c29270.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29270 : StrictCut c29270 := physical c29270 f29270 t29270 check29270
theorem check29272 : FifthStrict.CornerKernel.rawCheck f29272 t29272 c29272.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29272 : StrictCut c29272 := physical c29272 f29272 t29272 check29272
theorem check29273 : FifthStrict.CornerKernel.rawCheck f29273 t29273 c29273.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29273 : StrictCut c29273 := physical c29273 f29273 t29273 check29273
theorem check29274 : FifthStrict.CornerKernel.rawCheck f29274 t29274 c29274.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29274 : StrictCut c29274 := physical c29274 f29274 t29274 check29274
theorem check29276 : FifthStrict.CornerKernel.rawCheck f29276 t29276 c29276.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29276 : StrictCut c29276 := physical c29276 f29276 t29276 check29276
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29116
  · exact area29127
  · exact area29129
  · exact area29145
  · exact area29151
  · exact area29160
  · exact area29164
  · exact area29165
  · exact area29185
  · exact area29207
  · exact area29224
  · exact area29242
  · exact area29257
  · exact area29270
  · exact area29272
  · exact area29273
  · exact area29274
  · exact area29276
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0542
