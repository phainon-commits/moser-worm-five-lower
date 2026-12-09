import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0236
def c8068 : Cut := ⟨8068,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8068 : AnnotatedLeaf := [⟨⟨38271516816952979,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨16658218872509770,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨17127858348465186,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t8068 : CornerProof.Search := .done
def c8077 : Cut := ⟨8077,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8077 : AnnotatedLeaf := [⟨⟨22840442683632498,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22400272457325946,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨26816878896969491,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t8077 : CornerProof.Search := .done
def c8085 : Cut := ⟨8085,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8085 : AnnotatedLeaf := [⟨⟨9680617246817337,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2967106182212533,[0, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨59409870608898064,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t8085 : CornerProof.Search := .done
def c8090 : Cut := ⟨8090,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-125468123890720)]⟩
def f8090 : AnnotatedLeaf := [⟨⟨3460163944354351,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38688130084945763,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29909300008627820,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8090 : CornerProof.Search := .done
def c8094 : Cut := ⟨8094,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-125474609074184)]⟩
def f8094 : AnnotatedLeaf := [⟨⟨3460163944354351,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨38688130084945763,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨29909300008627820,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8094 : CornerProof.Search := .done
def c8097 : Cut := ⟨8097,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8097 : AnnotatedLeaf := [⟨⟨6980844882600704,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨42403724725394484,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨22673024429932746,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t8097 : CornerProof.Search := .done
def c8098 : Cut := ⟨8098,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-30693652756395)]⟩
def f8098 : AnnotatedLeaf := [⟨⟨6980844882600704,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨42403724725394484,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22673024429932746,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8098 : CornerProof.Search := .done
def c8116 : Cut := ⟨8116,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8116 : AnnotatedLeaf := [⟨⟨6980844882600704,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨42403724725394484,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22673024429932746,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t8116 : CornerProof.Search := .done
def c8117 : Cut := ⟨8117,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8117 : AnnotatedLeaf := [⟨⟨6980844882600704,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨42403724725394484,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22673024429932746,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8117 : CornerProof.Search := .done
def c8147 : Cut := ⟨8147,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8147 : AnnotatedLeaf := [⟨⟨5487710359785098,[4, 7, 9, 8, 10, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨52471922712477720,[4, 7, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14097960965665117,[4, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩]
def t8147 : CornerProof.Search := .done
def c8149 : Cut := ⟨8149,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8149 : AnnotatedLeaf := [⟨⟨11702082139212099,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13048526056649185,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨47306985842066650,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8149 : CornerProof.Search := .done
def c8152 : Cut := ⟨8152,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8152 : AnnotatedLeaf := [⟨⟨4456037363907415,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39576492277157546,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28025064396862974,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t8152 : CornerProof.Search := .done
def c8153 : Cut := ⟨8153,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8153 : AnnotatedLeaf := [⟨⟨28883926714478787,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17048259584051077,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨26125407739398071,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t8153 : CornerProof.Search := .done
def c8154 : Cut := ⟨8154,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f8154 : AnnotatedLeaf := [⟨⟨19349747196758589,[0, 6, 2, 7, 10, 11, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨19919826095618370,[2, 7, 10, 11, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32788020745550975,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8154 : CornerProof.Search := .done
def c8158 : Cut := ⟨8158,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f8158 : AnnotatedLeaf := [⟨⟨19349747196758589,[0, 6, 2, 7, 10, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19919826095618370,[2, 7, 10, 11, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32788020745550975,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8158 : CornerProof.Search := .done
def c8160 : Cut := ⟨8160,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8160 : AnnotatedLeaf := [⟨⟨12091552437882865,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2824967966286702,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨57141073633758368,[0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t8160 : CornerProof.Search := .done
def c8161 : Cut := ⟨8161,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f8161 : AnnotatedLeaf := [⟨⟨19349747196758589,[0, 6, 2, 7, 10, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19919826095618370,[2, 7, 10, 11, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32788020745550975,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8161 : CornerProof.Search := .done
def c8172 : Cut := ⟨8172,[(66026219018932111,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9956332876209325,-9687242798473938),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8172 : AnnotatedLeaf := [⟨⟨12643976434139898,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30684494020020780,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28729123583767256,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t8172 : CornerProof.Search := .done
def cuts : List Cut := [c8068,c8077,c8085,c8090,c8094,c8097,c8098,c8116,c8117,c8147,c8149,c8152,c8153,c8154,c8158,c8160,c8161,c8172]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8068,t8068,c8068.box),(f8077,t8077,c8077.box),(f8085,t8085,c8085.box),(f8090,t8090,c8090.box),(f8094,t8094,c8094.box),(f8097,t8097,c8097.box),(f8098,t8098,c8098.box),(f8116,t8116,c8116.box),(f8117,t8117,c8117.box),(f8147,t8147,c8147.box),(f8149,t8149,c8149.box),(f8152,t8152,c8152.box),(f8153,t8153,c8153.box),(f8154,t8154,c8154.box),(f8158,t8158,c8158.box),(f8160,t8160,c8160.box),(f8161,t8161,c8161.box),(f8172,t8172,c8172.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8068 : FifthStrict.CornerKernel.rawCheck f8068 t8068 c8068.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8068 : StrictCut c8068 := physical c8068 f8068 t8068 check8068
theorem check8077 : FifthStrict.CornerKernel.rawCheck f8077 t8077 c8077.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8077 : StrictCut c8077 := physical c8077 f8077 t8077 check8077
theorem check8085 : FifthStrict.CornerKernel.rawCheck f8085 t8085 c8085.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8085 : StrictCut c8085 := physical c8085 f8085 t8085 check8085
theorem check8090 : FifthStrict.CornerKernel.rawCheck f8090 t8090 c8090.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8090 : StrictCut c8090 := physical c8090 f8090 t8090 check8090
theorem check8094 : FifthStrict.CornerKernel.rawCheck f8094 t8094 c8094.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8094 : StrictCut c8094 := physical c8094 f8094 t8094 check8094
theorem check8097 : FifthStrict.CornerKernel.rawCheck f8097 t8097 c8097.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8097 : StrictCut c8097 := physical c8097 f8097 t8097 check8097
theorem check8098 : FifthStrict.CornerKernel.rawCheck f8098 t8098 c8098.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8098 : StrictCut c8098 := physical c8098 f8098 t8098 check8098
theorem check8116 : FifthStrict.CornerKernel.rawCheck f8116 t8116 c8116.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8116 : StrictCut c8116 := physical c8116 f8116 t8116 check8116
theorem check8117 : FifthStrict.CornerKernel.rawCheck f8117 t8117 c8117.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8117 : StrictCut c8117 := physical c8117 f8117 t8117 check8117
theorem check8147 : FifthStrict.CornerKernel.rawCheck f8147 t8147 c8147.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8147 : StrictCut c8147 := physical c8147 f8147 t8147 check8147
theorem check8149 : FifthStrict.CornerKernel.rawCheck f8149 t8149 c8149.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8149 : StrictCut c8149 := physical c8149 f8149 t8149 check8149
theorem check8152 : FifthStrict.CornerKernel.rawCheck f8152 t8152 c8152.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8152 : StrictCut c8152 := physical c8152 f8152 t8152 check8152
theorem check8153 : FifthStrict.CornerKernel.rawCheck f8153 t8153 c8153.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8153 : StrictCut c8153 := physical c8153 f8153 t8153 check8153
theorem check8154 : FifthStrict.CornerKernel.rawCheck f8154 t8154 c8154.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8154 : StrictCut c8154 := physical c8154 f8154 t8154 check8154
theorem check8158 : FifthStrict.CornerKernel.rawCheck f8158 t8158 c8158.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8158 : StrictCut c8158 := physical c8158 f8158 t8158 check8158
theorem check8160 : FifthStrict.CornerKernel.rawCheck f8160 t8160 c8160.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8160 : StrictCut c8160 := physical c8160 f8160 t8160 check8160
theorem check8161 : FifthStrict.CornerKernel.rawCheck f8161 t8161 c8161.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8161 : StrictCut c8161 := physical c8161 f8161 t8161 check8161
theorem check8172 : FifthStrict.CornerKernel.rawCheck f8172 t8172 c8172.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8172 : StrictCut c8172 := physical c8172 f8172 t8172 check8172
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8068
  · exact area8077
  · exact area8085
  · exact area8090
  · exact area8094
  · exact area8097
  · exact area8098
  · exact area8116
  · exact area8117
  · exact area8147
  · exact area8149
  · exact area8152
  · exact area8153
  · exact area8154
  · exact area8158
  · exact area8160
  · exact area8161
  · exact area8172
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0236
