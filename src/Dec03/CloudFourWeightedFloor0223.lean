import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0223
def c6457 : Cut := ⟨6457,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6457 : AnnotatedLeaf := [⟨⟨16713462059809948,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨3606902965601910,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨51737229012516077,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t6457 : CornerProof.Search := .done
def c6458 : Cut := ⟨6458,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6458 : AnnotatedLeaf := [⟨⟨14504488380104450,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20648751657569027,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36904354000254458,[2, 7, 1, 8, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t6458 : CornerProof.Search := .done
def c6469 : Cut := ⟨6469,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6469 : AnnotatedLeaf := [⟨⟨42711222365443215,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4320744259127217,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25025627413357503,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6469 : CornerProof.Search := .done
def c6472 : Cut := ⟨6472,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f6472 : AnnotatedLeaf := [⟨⟨5822586288176250,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨53423780667875767,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12811227081875918,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6472 : CornerProof.Search := .done
def c6479 : Cut := ⟨6479,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6479 : AnnotatedLeaf := [⟨⟨9663841518349367,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨54063100718222989,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨8330651801355579,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t6479 : CornerProof.Search := .done
def c6486 : Cut := ⟨6486,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6486 : AnnotatedLeaf := [⟨⟨28616984933235062,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12213575980392215,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨31227033124300658,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t6486 : CornerProof.Search := .done
def c6497 : Cut := ⟨6497,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6497 : AnnotatedLeaf := [⟨⟨8765835939150918,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1808975635941660,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨61482782462835356,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6497 : CornerProof.Search := .done
def c6499 : Cut := ⟨6499,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6499 : AnnotatedLeaf := [⟨⟨24302688200066562,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨3578081873541778,[2, 7, 1, 5, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨44176823964319595,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6499 : CornerProof.Search := .done
def c6500 : Cut := ⟨6500,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6500 : AnnotatedLeaf := [⟨⟨41432212681348951,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14746041287990273,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨15879340068588711,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6500 : CornerProof.Search := .done
def c6507 : Cut := ⟨6507,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6507 : AnnotatedLeaf := [⟨⟨28880704010643035,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19697810543411847,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨23479079483873052,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t6507 : CornerProof.Search := .done
def c6508 : Cut := ⟨6508,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6508 : AnnotatedLeaf := [⟨⟨28880704010643035,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19697810543411847,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨23479079483873052,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t6508 : CornerProof.Search := .done
def c6522 : Cut := ⟨6522,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6522 : AnnotatedLeaf := [⟨⟨12047487777976791,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38843118115443596,[0, 9, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21166988144507547,[6, 2, 1, 8, 4, 12, 0]⟩,.terminal⟩]
def t6522 : CornerProof.Search := .done
def c6523 : Cut := ⟨6523,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6523 : AnnotatedLeaf := [⟨⟨27527378231340912,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5151758982778350,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨39378456823808673,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t6523 : CornerProof.Search := .done
def c6524 : Cut := ⟨6524,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6524 : AnnotatedLeaf := [⟨⟨16200045793567000,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20610355408297947,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35247192836062988,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6524 : CornerProof.Search := .done
def c6528 : Cut := ⟨6528,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6528 : AnnotatedLeaf := [⟨⟨27527378231340912,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5151758982778350,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨39378456823808673,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t6528 : CornerProof.Search := .done
def c6539 : Cut := ⟨6539,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f6539 : AnnotatedLeaf := [⟨⟨22864677021601740,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨39630519836188085,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9562397180138109,[7, 0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t6539 : CornerProof.Search := .done
def c6544 : Cut := ⟨6544,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6544 : AnnotatedLeaf := [⟨⟨14638417506687104,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨456671775629207,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨56962504755611623,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t6544 : CornerProof.Search := .done
def c6549 : Cut := ⟨6549,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f6549 : AnnotatedLeaf := [⟨⟨1277451869691306,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨21409600926134473,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨49370541242102155,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t6549 : CornerProof.Search := .done
def cuts : List Cut := [c6457,c6458,c6469,c6472,c6479,c6486,c6497,c6499,c6500,c6507,c6508,c6522,c6523,c6524,c6528,c6539,c6544,c6549]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6457,t6457,c6457.box),(f6458,t6458,c6458.box),(f6469,t6469,c6469.box),(f6472,t6472,c6472.box),(f6479,t6479,c6479.box),(f6486,t6486,c6486.box),(f6497,t6497,c6497.box),(f6499,t6499,c6499.box),(f6500,t6500,c6500.box),(f6507,t6507,c6507.box),(f6508,t6508,c6508.box),(f6522,t6522,c6522.box),(f6523,t6523,c6523.box),(f6524,t6524,c6524.box),(f6528,t6528,c6528.box),(f6539,t6539,c6539.box),(f6544,t6544,c6544.box),(f6549,t6549,c6549.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6457 : FifthStrict.CornerKernel.rawCheck f6457 t6457 c6457.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6457 : StrictCut c6457 := physical c6457 f6457 t6457 check6457
theorem check6458 : FifthStrict.CornerKernel.rawCheck f6458 t6458 c6458.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6458 : StrictCut c6458 := physical c6458 f6458 t6458 check6458
theorem check6469 : FifthStrict.CornerKernel.rawCheck f6469 t6469 c6469.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6469 : StrictCut c6469 := physical c6469 f6469 t6469 check6469
theorem check6472 : FifthStrict.CornerKernel.rawCheck f6472 t6472 c6472.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6472 : StrictCut c6472 := physical c6472 f6472 t6472 check6472
theorem check6479 : FifthStrict.CornerKernel.rawCheck f6479 t6479 c6479.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6479 : StrictCut c6479 := physical c6479 f6479 t6479 check6479
theorem check6486 : FifthStrict.CornerKernel.rawCheck f6486 t6486 c6486.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6486 : StrictCut c6486 := physical c6486 f6486 t6486 check6486
theorem check6497 : FifthStrict.CornerKernel.rawCheck f6497 t6497 c6497.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6497 : StrictCut c6497 := physical c6497 f6497 t6497 check6497
theorem check6499 : FifthStrict.CornerKernel.rawCheck f6499 t6499 c6499.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6499 : StrictCut c6499 := physical c6499 f6499 t6499 check6499
theorem check6500 : FifthStrict.CornerKernel.rawCheck f6500 t6500 c6500.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6500 : StrictCut c6500 := physical c6500 f6500 t6500 check6500
theorem check6507 : FifthStrict.CornerKernel.rawCheck f6507 t6507 c6507.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6507 : StrictCut c6507 := physical c6507 f6507 t6507 check6507
theorem check6508 : FifthStrict.CornerKernel.rawCheck f6508 t6508 c6508.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6508 : StrictCut c6508 := physical c6508 f6508 t6508 check6508
theorem check6522 : FifthStrict.CornerKernel.rawCheck f6522 t6522 c6522.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6522 : StrictCut c6522 := physical c6522 f6522 t6522 check6522
theorem check6523 : FifthStrict.CornerKernel.rawCheck f6523 t6523 c6523.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6523 : StrictCut c6523 := physical c6523 f6523 t6523 check6523
theorem check6524 : FifthStrict.CornerKernel.rawCheck f6524 t6524 c6524.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6524 : StrictCut c6524 := physical c6524 f6524 t6524 check6524
theorem check6528 : FifthStrict.CornerKernel.rawCheck f6528 t6528 c6528.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6528 : StrictCut c6528 := physical c6528 f6528 t6528 check6528
theorem check6539 : FifthStrict.CornerKernel.rawCheck f6539 t6539 c6539.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6539 : StrictCut c6539 := physical c6539 f6539 t6539 check6539
theorem check6544 : FifthStrict.CornerKernel.rawCheck f6544 t6544 c6544.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6544 : StrictCut c6544 := physical c6544 f6544 t6544 check6544
theorem check6549 : FifthStrict.CornerKernel.rawCheck f6549 t6549 c6549.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6549 : StrictCut c6549 := physical c6549 f6549 t6549 check6549
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6457
  · exact area6458
  · exact area6469
  · exact area6472
  · exact area6479
  · exact area6486
  · exact area6497
  · exact area6499
  · exact area6500
  · exact area6507
  · exact area6508
  · exact area6522
  · exact area6523
  · exact area6524
  · exact area6528
  · exact area6539
  · exact area6544
  · exact area6549
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0223
