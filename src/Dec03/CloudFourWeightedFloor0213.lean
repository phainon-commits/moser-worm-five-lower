import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0213
def c5238 : Cut := ⟨5238,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5238 : AnnotatedLeaf := [⟨⟨4302650092861135,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨42984765818662928,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24770178126403872,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5238 : CornerProof.Search := .done
def c5239 : Cut := ⟨5239,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5239 : AnnotatedLeaf := [⟨⟨21834579509306972,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42315101781320685,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7907912747300278,[0, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩]
def t5239 : CornerProof.Search := .done
def c5240 : Cut := ⟨5240,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5240 : AnnotatedLeaf := [⟨⟨11552675557535338,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨33606763084919154,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨26898155395473443,[2, 10, 1, 8, 5, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t5240 : CornerProof.Search := .done
def c5245 : Cut := ⟨5245,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5245 : AnnotatedLeaf := [⟨⟨18124839184376122,[0, 6, 2, 7, 1, 11, 5, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40215945746327277,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13716809107224535,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5245 : CornerProof.Search := .done
def c5246 : Cut := ⟨5246,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5246 : AnnotatedLeaf := [⟨⟨9409022158882815,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4618848110929193,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨58029723768115926,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩]
def t5246 : CornerProof.Search := .done
def c5255 : Cut := ⟨5255,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1009412320896850)]⟩
def f5255 : AnnotatedLeaf := [⟨⟨27244449033080528,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35365872666883899,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9447272337963508,[9, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t5255 : CornerProof.Search := .done
def c5257 : Cut := ⟨5257,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5257 : AnnotatedLeaf := [⟨⟨6612955550203048,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨26856511771812938,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨38588126715911949,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5257 : CornerProof.Search := .done
def c5276 : Cut := ⟨5276,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9259684020218308),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5276 : AnnotatedLeaf := [⟨⟨12376797179683209,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨17275396865846454,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42405399992398272,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5276 : CornerProof.Search := .done
def c5277 : Cut := ⟨5277,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9254939748226851),(-2719696793371279,0),(-2152720621883098,-582442973760452)]⟩
def f5277 : AnnotatedLeaf := [⟨⟨9749290295663303,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨55572379883610271,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6735923858654360,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t5277 : CornerProof.Search := .done
def c5280 : Cut := ⟨5280,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5280 : AnnotatedLeaf := [⟨⟨31455503214582394,[6, 2, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18238465489252998,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22363625334092542,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5280 : CornerProof.Search := .done
def c5281 : Cut := ⟨5281,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9095649951422549,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10059519711159607),(-4912138083103873,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5281 : AnnotatedLeaf := [⟨⟨26195169938777920,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨33421062522575287,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨12441361576574727,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5281 : CornerProof.Search := .done
def c5282 : Cut := ⟨5282,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9273385771724620),(-2719696793371279,-1359848396685640),(-4305441243766195,-2753472709712646)]⟩
def f5282 : AnnotatedLeaf := [⟨⟨26195169938777920,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨33421062522575287,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨12441361576574727,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5282 : CornerProof.Search := .done
def c5284 : Cut := ⟨5284,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5284 : AnnotatedLeaf := [⟨⟨31455503214582394,[6, 2, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18238465489252998,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22363625334092542,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5284 : CornerProof.Search := .done
def c5286 : Cut := ⟨5286,[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-15638256561884852,-15298294462713442),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4147374264332715,-2152720621883098)]⟩
def f5286 : AnnotatedLeaf := [⟨⟨17071067758119120,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨31711920090908766,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23274606188900049,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5286 : CornerProof.Search := .done
def c5287 : Cut := ⟨5287,[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-15298294462713442,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5287 : AnnotatedLeaf := [⟨⟨17071067758119120,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨31711920090908766,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23274606188900049,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5287 : CornerProof.Search := .done
def c5295 : Cut := ⟨5295,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9522594078401033),(-1359848396685640,0),(-3854376557759454,-2152720621883098)]⟩
def f5295 : AnnotatedLeaf := [⟨⟨35438356120049226,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨33863772236474696,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2755465681404013,[6, 2, 7, 10, 1, 11, 12, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t5295 : CornerProof.Search := .done
def c5298 : Cut := ⟨5298,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8761838103010264),(-2719696793371279,-1359848396685640),(-2152720621883098,-216992797533935)]⟩
def f5298 : AnnotatedLeaf := [⟨⟨5410183383674619,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨42205397871135321,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨24442012783117994,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5298 : CornerProof.Search := .done
def c5306 : Cut := ⟨5306,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5306 : AnnotatedLeaf := [⟨⟨8505268833377770,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14893784951107693,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨48658540253442471,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5306 : CornerProof.Search := .done
def cuts : List Cut := [c5238,c5239,c5240,c5245,c5246,c5255,c5257,c5276,c5277,c5280,c5281,c5282,c5284,c5286,c5287,c5295,c5298,c5306]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5238,t5238,c5238.box),(f5239,t5239,c5239.box),(f5240,t5240,c5240.box),(f5245,t5245,c5245.box),(f5246,t5246,c5246.box),(f5255,t5255,c5255.box),(f5257,t5257,c5257.box),(f5276,t5276,c5276.box),(f5277,t5277,c5277.box),(f5280,t5280,c5280.box),(f5281,t5281,c5281.box),(f5282,t5282,c5282.box),(f5284,t5284,c5284.box),(f5286,t5286,c5286.box),(f5287,t5287,c5287.box),(f5295,t5295,c5295.box),(f5298,t5298,c5298.box),(f5306,t5306,c5306.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5238 : FifthStrict.CornerKernel.rawCheck f5238 t5238 c5238.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5238 : StrictCut c5238 := physical c5238 f5238 t5238 check5238
theorem check5239 : FifthStrict.CornerKernel.rawCheck f5239 t5239 c5239.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5239 : StrictCut c5239 := physical c5239 f5239 t5239 check5239
theorem check5240 : FifthStrict.CornerKernel.rawCheck f5240 t5240 c5240.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5240 : StrictCut c5240 := physical c5240 f5240 t5240 check5240
theorem check5245 : FifthStrict.CornerKernel.rawCheck f5245 t5245 c5245.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5245 : StrictCut c5245 := physical c5245 f5245 t5245 check5245
theorem check5246 : FifthStrict.CornerKernel.rawCheck f5246 t5246 c5246.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5246 : StrictCut c5246 := physical c5246 f5246 t5246 check5246
theorem check5255 : FifthStrict.CornerKernel.rawCheck f5255 t5255 c5255.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5255 : StrictCut c5255 := physical c5255 f5255 t5255 check5255
theorem check5257 : FifthStrict.CornerKernel.rawCheck f5257 t5257 c5257.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5257 : StrictCut c5257 := physical c5257 f5257 t5257 check5257
theorem check5276 : FifthStrict.CornerKernel.rawCheck f5276 t5276 c5276.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5276 : StrictCut c5276 := physical c5276 f5276 t5276 check5276
theorem check5277 : FifthStrict.CornerKernel.rawCheck f5277 t5277 c5277.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5277 : StrictCut c5277 := physical c5277 f5277 t5277 check5277
theorem check5280 : FifthStrict.CornerKernel.rawCheck f5280 t5280 c5280.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5280 : StrictCut c5280 := physical c5280 f5280 t5280 check5280
theorem check5281 : FifthStrict.CornerKernel.rawCheck f5281 t5281 c5281.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5281 : StrictCut c5281 := physical c5281 f5281 t5281 check5281
theorem check5282 : FifthStrict.CornerKernel.rawCheck f5282 t5282 c5282.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5282 : StrictCut c5282 := physical c5282 f5282 t5282 check5282
theorem check5284 : FifthStrict.CornerKernel.rawCheck f5284 t5284 c5284.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5284 : StrictCut c5284 := physical c5284 f5284 t5284 check5284
theorem check5286 : FifthStrict.CornerKernel.rawCheck f5286 t5286 c5286.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5286 : StrictCut c5286 := physical c5286 f5286 t5286 check5286
theorem check5287 : FifthStrict.CornerKernel.rawCheck f5287 t5287 c5287.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5287 : StrictCut c5287 := physical c5287 f5287 t5287 check5287
theorem check5295 : FifthStrict.CornerKernel.rawCheck f5295 t5295 c5295.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5295 : StrictCut c5295 := physical c5295 f5295 t5295 check5295
theorem check5298 : FifthStrict.CornerKernel.rawCheck f5298 t5298 c5298.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5298 : StrictCut c5298 := physical c5298 f5298 t5298 check5298
theorem check5306 : FifthStrict.CornerKernel.rawCheck f5306 t5306 c5306.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5306 : StrictCut c5306 := physical c5306 f5306 t5306 check5306
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5238
  · exact area5239
  · exact area5240
  · exact area5245
  · exact area5246
  · exact area5255
  · exact area5257
  · exact area5276
  · exact area5277
  · exact area5280
  · exact area5281
  · exact area5282
  · exact area5284
  · exact area5286
  · exact area5287
  · exact area5295
  · exact area5298
  · exact area5306
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0213
