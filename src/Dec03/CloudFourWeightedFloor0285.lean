import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0285
def c16311 : Cut := ⟨16311,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16311 : AnnotatedLeaf := [⟨⟨16690140403326791,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53890844013256372,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1476609621344772,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16311 : CornerProof.Search := .done
def c16322 : Cut := ⟨16322,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(4419507289228326,4759469388399736),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f16322 : AnnotatedLeaf := [⟨⟨31050741729698109,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16418768910106569,[0, 9, 6, 2, 1, 3, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24588083398123257,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16322 : CornerProof.Search := .done
def c16335 : Cut := ⟨16335,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]⟩
def f16335 : AnnotatedLeaf := [⟨⟨22463640504447293,[4, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25474152094648559,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24119801438832083,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16335 : CornerProof.Search := .done
def c16349 : Cut := ⟨16349,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10066031555932815,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f16349 : AnnotatedLeaf := [⟨⟨38809459220634945,[0, 5, 10, 11, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3730172396125752,[0, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29517962421167238,[0, 9, 2, 10, 1, 3, 7]⟩,(.rotate 6 .terminal)⟩]
def t16349 : CornerProof.Search := .done
def c16350 : Cut := ⟨16350,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10066027953053113,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]⟩
def f16350 : AnnotatedLeaf := [⟨⟨14188353642792310,[5, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10216312578431620,[0, 5, 1, 11, 7, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨47652927816704005,[2, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t16350 : CornerProof.Search := .done
def c16365 : Cut := ⟨16365,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16365 : AnnotatedLeaf := [⟨⟨26801495249160739,[0, 2, 5, 10, 3, 7, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23266765530035188,[0, 9, 5, 3, 7, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21989333258732008,[0, 9, 5, 10, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t16365 : CornerProof.Search := .done
def c16367 : Cut := ⟨16367,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f16367 : AnnotatedLeaf := [⟨⟨1893884049655046,[0, 9, 5, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨39908378778806351,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30255331209466537,[0, 5, 10, 11, 4]⟩,.terminal⟩]
def t16367 : CornerProof.Search := .done
def c16370 : Cut := ⟨16370,[(64847179393594037,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-7265432098855454),(5439393586742556,8159090380113834),(-11570873342621648,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16370 : AnnotatedLeaf := [⟨⟨27785086379752444,[0, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23934882028745381,[0, 9, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20337625629430110,[0, 9, 5, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t16370 : CornerProof.Search := .done
def c16371 : Cut := ⟨16371,[(64847179393594037,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-7265432098855454),(5439393586742556,8159090380113834),(-11570873342621648,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16371 : AnnotatedLeaf := [⟨⟨27785086379752444,[0, 5, 10, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23934882028745381,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20337625629430110,[0, 9, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t16371 : CornerProof.Search := .done
def c16385 : Cut := ⟨16385,[(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12918559768513571,13258521867684981),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16385 : AnnotatedLeaf := [⟨⟨27879581311599915,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19095996884010934,[0, 9, 2, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨25082015842317085,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t16385 : CornerProof.Search := .done
def c16399 : Cut := ⟨16399,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(0,7074237752028440),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f16399 : AnnotatedLeaf := [⟨⟨13299428666582738,[2, 3, 1, 11, 6, 4, 7, 12, 9, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25821506061522208,[2, 5, 1, 11, 4, 7, 12, 9, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨32936659309822989,[0, 2, 5, 10, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t16399 : CornerProof.Search := .done
def c16406 : Cut := ⟨16406,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f16406 : AnnotatedLeaf := [⟨⟨15218751915912067,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨13328251186466499,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨43510590935549369,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t16406 : CornerProof.Search := .done
def c16413 : Cut := ⟨16413,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f16413 : AnnotatedLeaf := [⟨⟨10975371154920918,[7, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12389109732834064,[0, 2, 5, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨48693113150172952,[0, 8, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t16413 : CornerProof.Search := .done
def c16445 : Cut := ⟨16445,[(0,2358079250676146),(120262041784483484,127336279536511924),(0,14148475504056880),(-4079545190056918,-2719696793371279),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16445 : AnnotatedLeaf := [⟨⟨9205515516533830,[4, 0, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨50705489213761010,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨12146589307633094,[4, 7, 0, 2, 3, 1, 6]⟩,(.rotate 3 .terminal)⟩]
def t16445 : CornerProof.Search := .done
def c16460 : Cut := ⟨16460,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f16460 : AnnotatedLeaf := [⟨⟨49627182122801339,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10955630400573476,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11474781514553120,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩]
def t16460 : CornerProof.Search := .done
def c16461 : Cut := ⟨16461,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f16461 : AnnotatedLeaf := [⟨⟨49627182122801339,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10955630400573476,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11474781514553120,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩]
def t16461 : CornerProof.Search := .done
def c16464 : Cut := ⟨16464,[(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f16464 : AnnotatedLeaf := [⟨⟨32945494507600761,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3493128924532416,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35618970605794757,[0, 9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t16464 : CornerProof.Search := .done
def c16465 : Cut := ⟨16465,[(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f16465 : AnnotatedLeaf := [⟨⟨32945494507600761,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3493128924532416,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35618970605794757,[0, 9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t16465 : CornerProof.Search := .done
def cuts : List Cut := [c16311,c16322,c16335,c16349,c16350,c16365,c16367,c16370,c16371,c16385,c16399,c16406,c16413,c16445,c16460,c16461,c16464,c16465]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16311,t16311,c16311.box),(f16322,t16322,c16322.box),(f16335,t16335,c16335.box),(f16349,t16349,c16349.box),(f16350,t16350,c16350.box),(f16365,t16365,c16365.box),(f16367,t16367,c16367.box),(f16370,t16370,c16370.box),(f16371,t16371,c16371.box),(f16385,t16385,c16385.box),(f16399,t16399,c16399.box),(f16406,t16406,c16406.box),(f16413,t16413,c16413.box),(f16445,t16445,c16445.box),(f16460,t16460,c16460.box),(f16461,t16461,c16461.box),(f16464,t16464,c16464.box),(f16465,t16465,c16465.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16311 : FifthStrict.CornerKernel.rawCheck f16311 t16311 c16311.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16311 : StrictCut c16311 := physical c16311 f16311 t16311 check16311
theorem check16322 : FifthStrict.CornerKernel.rawCheck f16322 t16322 c16322.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16322 : StrictCut c16322 := physical c16322 f16322 t16322 check16322
theorem check16335 : FifthStrict.CornerKernel.rawCheck f16335 t16335 c16335.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16335 : StrictCut c16335 := physical c16335 f16335 t16335 check16335
theorem check16349 : FifthStrict.CornerKernel.rawCheck f16349 t16349 c16349.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16349 : StrictCut c16349 := physical c16349 f16349 t16349 check16349
theorem check16350 : FifthStrict.CornerKernel.rawCheck f16350 t16350 c16350.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16350 : StrictCut c16350 := physical c16350 f16350 t16350 check16350
theorem check16365 : FifthStrict.CornerKernel.rawCheck f16365 t16365 c16365.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16365 : StrictCut c16365 := physical c16365 f16365 t16365 check16365
theorem check16367 : FifthStrict.CornerKernel.rawCheck f16367 t16367 c16367.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16367 : StrictCut c16367 := physical c16367 f16367 t16367 check16367
theorem check16370 : FifthStrict.CornerKernel.rawCheck f16370 t16370 c16370.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16370 : StrictCut c16370 := physical c16370 f16370 t16370 check16370
theorem check16371 : FifthStrict.CornerKernel.rawCheck f16371 t16371 c16371.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16371 : StrictCut c16371 := physical c16371 f16371 t16371 check16371
theorem check16385 : FifthStrict.CornerKernel.rawCheck f16385 t16385 c16385.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16385 : StrictCut c16385 := physical c16385 f16385 t16385 check16385
theorem check16399 : FifthStrict.CornerKernel.rawCheck f16399 t16399 c16399.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16399 : StrictCut c16399 := physical c16399 f16399 t16399 check16399
theorem check16406 : FifthStrict.CornerKernel.rawCheck f16406 t16406 c16406.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16406 : StrictCut c16406 := physical c16406 f16406 t16406 check16406
theorem check16413 : FifthStrict.CornerKernel.rawCheck f16413 t16413 c16413.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16413 : StrictCut c16413 := physical c16413 f16413 t16413 check16413
theorem check16445 : FifthStrict.CornerKernel.rawCheck f16445 t16445 c16445.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16445 : StrictCut c16445 := physical c16445 f16445 t16445 check16445
theorem check16460 : FifthStrict.CornerKernel.rawCheck f16460 t16460 c16460.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16460 : StrictCut c16460 := physical c16460 f16460 t16460 check16460
theorem check16461 : FifthStrict.CornerKernel.rawCheck f16461 t16461 c16461.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16461 : StrictCut c16461 := physical c16461 f16461 t16461 check16461
theorem check16464 : FifthStrict.CornerKernel.rawCheck f16464 t16464 c16464.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16464 : StrictCut c16464 := physical c16464 f16464 t16464 check16464
theorem check16465 : FifthStrict.CornerKernel.rawCheck f16465 t16465 c16465.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16465 : StrictCut c16465 := physical c16465 f16465 t16465 check16465
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16311
  · exact area16322
  · exact area16335
  · exact area16349
  · exact area16350
  · exact area16365
  · exact area16367
  · exact area16370
  · exact area16371
  · exact area16385
  · exact area16399
  · exact area16406
  · exact area16413
  · exact area16445
  · exact area16460
  · exact area16461
  · exact area16464
  · exact area16465
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0285
