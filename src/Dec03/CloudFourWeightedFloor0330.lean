import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0330
def c27114 : Cut := ⟨27114,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27114 : AnnotatedLeaf := [⟨⟨6879733738704278,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23321179533942553,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨41856680765281104,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27114 : CornerProof.Search := .done
def c27125 : Cut := ⟨27125,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6727251943384680,-6458161865649292),(-18697915454427540,-18357953355256130),(-7803612254326228,-7534522176590841),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]⟩
def f27125 : AnnotatedLeaf := [⟨⟨22864464884044892,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7507757320034173,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41685371833848869,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t27125 : CornerProof.Search := .done
def c27143 : Cut := ⟨27143,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f27143 : AnnotatedLeaf := [⟨⟨29413538069096947,[9, 6, 2, 1, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨41308894467833946,[9, 6, 2, 1, 8, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨1335161500997042,[9, 6, 2, 7, 10, 1, 8, 4, 0]⟩,(.rotate 1 .terminal)⟩]
def t27143 : CornerProof.Search := .done
def c27151 : Cut := ⟨27151,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f27151 : AnnotatedLeaf := [⟨⟨19030675325017263,[4, 0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨723302599737674,[4, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨52303616113172998,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27151 : CornerProof.Search := .done
def c27169 : Cut := ⟨27169,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f27169 : AnnotatedLeaf := [⟨⟨3710829687927774,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨35207283161144329,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33139481188855831,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27169 : CornerProof.Search := .done
def c27171 : Cut := ⟨27171,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f27171 : AnnotatedLeaf := [⟨⟨11420483379256968,[6, 2, 7, 1, 11, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨39437515299939752,[2, 7, 1, 3, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨21199595358731214,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27171 : CornerProof.Search := .done
def c27187 : Cut := ⟨27187,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27187 : AnnotatedLeaf := [⟨⟨17794600798042528,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨25031024815381320,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29231968424504087,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27187 : CornerProof.Search := .done
def c27189 : Cut := ⟨27189,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27189 : AnnotatedLeaf := [⟨⟨17794600798042528,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨25031024815381320,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29231968424504087,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27189 : CornerProof.Search := .done
def c27212 : Cut := ⟨27212,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f27212 : AnnotatedLeaf := [⟨⟨7640307480439724,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨40977327717879102,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23439958839609109,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t27212 : CornerProof.Search := .done
def c27220 : Cut := ⟨27220,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-2379734694199870),(-9687242798473938,-8610882487532389),(-6459279884256787,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f27220 : AnnotatedLeaf := [⟨⟨30934566081076925,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18106120692990456,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23016907263860553,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27220 : CornerProof.Search := .done
def c27223 : Cut := ⟨27223,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f27223 : AnnotatedLeaf := [⟨⟨945389365712322,[0, 9, 6, 2, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6264328817449038,[0, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨64847875854766574,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27223 : CornerProof.Search := .done
def c27225 : Cut := ⟨27225,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]⟩
def f27225 : AnnotatedLeaf := [⟨⟨13006687281878157,[0, 9, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨34823561087390800,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨24227345668658978,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,.terminal⟩]
def t27225 : CornerProof.Search := .done
def c27231 : Cut := ⟨27231,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-2379734694199870),(-9687242798473938,-8610882487532389),(-6459279884256787,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f27231 : AnnotatedLeaf := [⟨⟨30934566081076925,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18106120692990456,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23016907263860553,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27231 : CornerProof.Search := .done
def c27250 : Cut := ⟨27250,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-5439393586742557,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-604695079375304)]⟩
def f27250 : AnnotatedLeaf := [⟨⟨2732409698514607,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8249722043994137,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨61075462295419190,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27250 : CornerProof.Search := .done
def c27252 : Cut := ⟨27252,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27252 : AnnotatedLeaf := [⟨⟨20972353953712453,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1397122457015969,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨49688117627199513,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t27252 : CornerProof.Search := .done
def c27259 : Cut := ⟨27259,[(70742377520284405,71331897332953441),(342658391113877575,343100530973379353),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-7534522176590841,-6458161865649292),(-6799241983428197,-6119317785085377),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f27259 : AnnotatedLeaf := [⟨⟨4818550837707467,[12, 0, 6, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨23478658042484182,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨43760385157736285,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t27259 : CornerProof.Search := .done
def c27262 : Cut := ⟨27262,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-6799241983428197,-6119317785085377),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f27262 : AnnotatedLeaf := [⟨⟨33930923721427856,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11278639363208954,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26848030953291125,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27262 : CornerProof.Search := .done
def c27263 : Cut := ⟨27263,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-6799241983428197,-6119317785085377),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f27263 : AnnotatedLeaf := [⟨⟨33930923721427856,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11278639363208954,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26848030953291125,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t27263 : CornerProof.Search := .done
def cuts : List Cut := [c27114,c27125,c27143,c27151,c27169,c27171,c27187,c27189,c27212,c27220,c27223,c27225,c27231,c27250,c27252,c27259,c27262,c27263]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27114,t27114,c27114.box),(f27125,t27125,c27125.box),(f27143,t27143,c27143.box),(f27151,t27151,c27151.box),(f27169,t27169,c27169.box),(f27171,t27171,c27171.box),(f27187,t27187,c27187.box),(f27189,t27189,c27189.box),(f27212,t27212,c27212.box),(f27220,t27220,c27220.box),(f27223,t27223,c27223.box),(f27225,t27225,c27225.box),(f27231,t27231,c27231.box),(f27250,t27250,c27250.box),(f27252,t27252,c27252.box),(f27259,t27259,c27259.box),(f27262,t27262,c27262.box),(f27263,t27263,c27263.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27114 : FifthStrict.CornerKernel.rawCheck f27114 t27114 c27114.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27114 : StrictCut c27114 := physical c27114 f27114 t27114 check27114
theorem check27125 : FifthStrict.CornerKernel.rawCheck f27125 t27125 c27125.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27125 : StrictCut c27125 := physical c27125 f27125 t27125 check27125
theorem check27143 : FifthStrict.CornerKernel.rawCheck f27143 t27143 c27143.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27143 : StrictCut c27143 := physical c27143 f27143 t27143 check27143
theorem check27151 : FifthStrict.CornerKernel.rawCheck f27151 t27151 c27151.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27151 : StrictCut c27151 := physical c27151 f27151 t27151 check27151
theorem check27169 : FifthStrict.CornerKernel.rawCheck f27169 t27169 c27169.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27169 : StrictCut c27169 := physical c27169 f27169 t27169 check27169
theorem check27171 : FifthStrict.CornerKernel.rawCheck f27171 t27171 c27171.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27171 : StrictCut c27171 := physical c27171 f27171 t27171 check27171
theorem check27187 : FifthStrict.CornerKernel.rawCheck f27187 t27187 c27187.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27187 : StrictCut c27187 := physical c27187 f27187 t27187 check27187
theorem check27189 : FifthStrict.CornerKernel.rawCheck f27189 t27189 c27189.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27189 : StrictCut c27189 := physical c27189 f27189 t27189 check27189
theorem check27212 : FifthStrict.CornerKernel.rawCheck f27212 t27212 c27212.box = true := check_of_batch batchCheckOK 8 rfl
theorem area27212 : StrictCut c27212 := physical c27212 f27212 t27212 check27212
theorem check27220 : FifthStrict.CornerKernel.rawCheck f27220 t27220 c27220.box = true := check_of_batch batchCheckOK 9 rfl
theorem area27220 : StrictCut c27220 := physical c27220 f27220 t27220 check27220
theorem check27223 : FifthStrict.CornerKernel.rawCheck f27223 t27223 c27223.box = true := check_of_batch batchCheckOK 10 rfl
theorem area27223 : StrictCut c27223 := physical c27223 f27223 t27223 check27223
theorem check27225 : FifthStrict.CornerKernel.rawCheck f27225 t27225 c27225.box = true := check_of_batch batchCheckOK 11 rfl
theorem area27225 : StrictCut c27225 := physical c27225 f27225 t27225 check27225
theorem check27231 : FifthStrict.CornerKernel.rawCheck f27231 t27231 c27231.box = true := check_of_batch batchCheckOK 12 rfl
theorem area27231 : StrictCut c27231 := physical c27231 f27231 t27231 check27231
theorem check27250 : FifthStrict.CornerKernel.rawCheck f27250 t27250 c27250.box = true := check_of_batch batchCheckOK 13 rfl
theorem area27250 : StrictCut c27250 := physical c27250 f27250 t27250 check27250
theorem check27252 : FifthStrict.CornerKernel.rawCheck f27252 t27252 c27252.box = true := check_of_batch batchCheckOK 14 rfl
theorem area27252 : StrictCut c27252 := physical c27252 f27252 t27252 check27252
theorem check27259 : FifthStrict.CornerKernel.rawCheck f27259 t27259 c27259.box = true := check_of_batch batchCheckOK 15 rfl
theorem area27259 : StrictCut c27259 := physical c27259 f27259 t27259 check27259
theorem check27262 : FifthStrict.CornerKernel.rawCheck f27262 t27262 c27262.box = true := check_of_batch batchCheckOK 16 rfl
theorem area27262 : StrictCut c27262 := physical c27262 f27262 t27262 check27262
theorem check27263 : FifthStrict.CornerKernel.rawCheck f27263 t27263 c27263.box = true := check_of_batch batchCheckOK 17 rfl
theorem area27263 : StrictCut c27263 := physical c27263 f27263 t27263 check27263
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27114
  · exact area27125
  · exact area27143
  · exact area27151
  · exact area27169
  · exact area27171
  · exact area27187
  · exact area27189
  · exact area27212
  · exact area27220
  · exact area27223
  · exact area27225
  · exact area27231
  · exact area27250
  · exact area27252
  · exact area27259
  · exact area27262
  · exact area27263
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0330
