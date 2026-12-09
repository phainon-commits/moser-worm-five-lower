import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0244
def c9077 : Cut := ⟨9077,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9077 : AnnotatedLeaf := [⟨⟨31827536140254651,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨40093461559247315,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨136596338425968,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9077 : CornerProof.Search := .done
def c9078 : Cut := ⟨9078,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f9078 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9078 : CornerProof.Search := .done
def c9079 : Cut := ⟨9079,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-10898148148283180,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9079 : AnnotatedLeaf := [⟨⟨19593534629985275,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨48516937520896989,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨3947121887045670,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t9079 : CornerProof.Search := .done
def c9086 : Cut := ⟨9086,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9086 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t9086 : CornerProof.Search := .done
def c9087 : Cut := ⟨9087,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9087 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t9087 : CornerProof.Search := .done
def c9088 : Cut := ⟨9088,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9088 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t9088 : CornerProof.Search := .done
def c9090 : Cut := ⟨9090,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9090 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t9090 : CornerProof.Search := .done
def c9091 : Cut := ⟨9091,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9091 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t9091 : CornerProof.Search := .done
def c9092 : Cut := ⟨9092,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9092 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t9092 : CornerProof.Search := .done
def c9094 : Cut := ⟨9094,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9094 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t9094 : CornerProof.Search := .done
def c9095 : Cut := ⟨9095,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9095 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t9095 : CornerProof.Search := .done
def c9096 : Cut := ⟨9096,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9096 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t9096 : CornerProof.Search := .done
def c9097 : Cut := ⟨9097,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9097 : AnnotatedLeaf := [⟨⟨2461780542628164,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨13920409482786554,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨55675404012513216,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t9097 : CornerProof.Search := .done
def c9103 : Cut := ⟨9103,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-1614540466412324,-1479995427544631)]⟩
def f9103 : AnnotatedLeaf := [⟨⟨22767281527541879,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5297973496798907,[0, 8, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨43992339013587148,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t9103 : CornerProof.Search := .done
def c9104 : Cut := ⟨9104,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f9104 : AnnotatedLeaf := [⟨⟨22767281527541879,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5297973496798907,[0, 8, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨43992339013587148,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t9104 : CornerProof.Search := .done
def c9105 : Cut := ⟨9105,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f9105 : AnnotatedLeaf := [⟨⟨22767281527541879,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5297973496798907,[0, 8, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨43992339013587148,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t9105 : CornerProof.Search := .done
def c9106 : Cut := ⟨9106,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]⟩
def f9106 : AnnotatedLeaf := [⟨⟨47323134237104778,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23181649059163305,[0, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1552810741659852,[0, 9, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9106 : CornerProof.Search := .done
def c9110 : Cut := ⟨9110,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f9110 : AnnotatedLeaf := [⟨⟨22767281527541879,[0, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5297973496798907,[0, 8, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨43992339013587148,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t9110 : CornerProof.Search := .done
def cuts : List Cut := [c9077,c9078,c9079,c9086,c9087,c9088,c9090,c9091,c9092,c9094,c9095,c9096,c9097,c9103,c9104,c9105,c9106,c9110]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9077,t9077,c9077.box),(f9078,t9078,c9078.box),(f9079,t9079,c9079.box),(f9086,t9086,c9086.box),(f9087,t9087,c9087.box),(f9088,t9088,c9088.box),(f9090,t9090,c9090.box),(f9091,t9091,c9091.box),(f9092,t9092,c9092.box),(f9094,t9094,c9094.box),(f9095,t9095,c9095.box),(f9096,t9096,c9096.box),(f9097,t9097,c9097.box),(f9103,t9103,c9103.box),(f9104,t9104,c9104.box),(f9105,t9105,c9105.box),(f9106,t9106,c9106.box),(f9110,t9110,c9110.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9077 : FifthStrict.CornerKernel.rawCheck f9077 t9077 c9077.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9077 : StrictCut c9077 := physical c9077 f9077 t9077 check9077
theorem check9078 : FifthStrict.CornerKernel.rawCheck f9078 t9078 c9078.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9078 : StrictCut c9078 := physical c9078 f9078 t9078 check9078
theorem check9079 : FifthStrict.CornerKernel.rawCheck f9079 t9079 c9079.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9079 : StrictCut c9079 := physical c9079 f9079 t9079 check9079
theorem check9086 : FifthStrict.CornerKernel.rawCheck f9086 t9086 c9086.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9086 : StrictCut c9086 := physical c9086 f9086 t9086 check9086
theorem check9087 : FifthStrict.CornerKernel.rawCheck f9087 t9087 c9087.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9087 : StrictCut c9087 := physical c9087 f9087 t9087 check9087
theorem check9088 : FifthStrict.CornerKernel.rawCheck f9088 t9088 c9088.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9088 : StrictCut c9088 := physical c9088 f9088 t9088 check9088
theorem check9090 : FifthStrict.CornerKernel.rawCheck f9090 t9090 c9090.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9090 : StrictCut c9090 := physical c9090 f9090 t9090 check9090
theorem check9091 : FifthStrict.CornerKernel.rawCheck f9091 t9091 c9091.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9091 : StrictCut c9091 := physical c9091 f9091 t9091 check9091
theorem check9092 : FifthStrict.CornerKernel.rawCheck f9092 t9092 c9092.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9092 : StrictCut c9092 := physical c9092 f9092 t9092 check9092
theorem check9094 : FifthStrict.CornerKernel.rawCheck f9094 t9094 c9094.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9094 : StrictCut c9094 := physical c9094 f9094 t9094 check9094
theorem check9095 : FifthStrict.CornerKernel.rawCheck f9095 t9095 c9095.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9095 : StrictCut c9095 := physical c9095 f9095 t9095 check9095
theorem check9096 : FifthStrict.CornerKernel.rawCheck f9096 t9096 c9096.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9096 : StrictCut c9096 := physical c9096 f9096 t9096 check9096
theorem check9097 : FifthStrict.CornerKernel.rawCheck f9097 t9097 c9097.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9097 : StrictCut c9097 := physical c9097 f9097 t9097 check9097
theorem check9103 : FifthStrict.CornerKernel.rawCheck f9103 t9103 c9103.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9103 : StrictCut c9103 := physical c9103 f9103 t9103 check9103
theorem check9104 : FifthStrict.CornerKernel.rawCheck f9104 t9104 c9104.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9104 : StrictCut c9104 := physical c9104 f9104 t9104 check9104
theorem check9105 : FifthStrict.CornerKernel.rawCheck f9105 t9105 c9105.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9105 : StrictCut c9105 := physical c9105 f9105 t9105 check9105
theorem check9106 : FifthStrict.CornerKernel.rawCheck f9106 t9106 c9106.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9106 : StrictCut c9106 := physical c9106 f9106 t9106 check9106
theorem check9110 : FifthStrict.CornerKernel.rawCheck f9110 t9110 c9110.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9110 : StrictCut c9110 := physical c9110 f9110 t9110 check9110
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9077
  · exact area9078
  · exact area9079
  · exact area9086
  · exact area9087
  · exact area9088
  · exact area9090
  · exact area9091
  · exact area9092
  · exact area9094
  · exact area9095
  · exact area9096
  · exact area9097
  · exact area9103
  · exact area9104
  · exact area9105
  · exact area9106
  · exact area9110
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0244
