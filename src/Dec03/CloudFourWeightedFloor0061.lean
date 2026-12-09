import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0061
def c8953 : Cut := ⟨8953,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8953 : AnnotatedLeaf := [⟨⟨24046811971868256,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨48010782066059679,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8953 : CornerProof.Search := .done
def c8966 : Cut := ⟨8966,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f8966 : AnnotatedLeaf := [⟨⟨19696013571131729,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨52361580466796206,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t8966 : CornerProof.Search := .done
def c8984 : Cut := ⟨8984,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-297552467092398)]⟩
def f8984 : AnnotatedLeaf := [⟨⟨14465858952459063,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨57591735085468872,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t8984 : CornerProof.Search := .done
def c8985 : Cut := ⟨8985,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f8985 : AnnotatedLeaf := [⟨⟨26083868986393402,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨45973725051534533,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩]
def t8985 : CornerProof.Search := .done
def c8995 : Cut := ⟨8995,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8995 : AnnotatedLeaf := [⟨⟨2916918356195493,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨69140675681732442,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8995 : CornerProof.Search := .done
def c8998 : Cut := ⟨8998,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8998 : AnnotatedLeaf := [⟨⟨2916918356195493,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨69140675681732442,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8998 : CornerProof.Search := .done
def c8999 : Cut := ⟨8999,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8999 : AnnotatedLeaf := [⟨⟨2916918356195493,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨69140675681732442,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8999 : CornerProof.Search := .done
def c9005 : Cut := ⟨9005,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9005 : AnnotatedLeaf := [⟨⟨4474027767238082,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨67583566270689853,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9005 : CornerProof.Search := .done
def c9035 : Cut := ⟨9035,[(71331897332953441,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f9035 : AnnotatedLeaf := [⟨⟨13865199386580258,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨58192394651347677,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9035 : CornerProof.Search := .done
def c9041 : Cut := ⟨9041,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f9041 : AnnotatedLeaf := [⟨⟨47392841215633135,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24664752822294800,[6, 2, 7, 1, 3, 12, 0]⟩,.terminal⟩]
def t9041 : CornerProof.Search := .done
def c9056 : Cut := ⟨9056,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f9056 : AnnotatedLeaf := [⟨⟨29275142596663040,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨42782451441264895,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t9056 : CornerProof.Search := .done
def c9065 : Cut := ⟨9065,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f9065 : AnnotatedLeaf := [⟨⟨11892709146847233,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨60164884891080702,[0, 9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t9065 : CornerProof.Search := .done
def c9112 : Cut := ⟨9112,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]⟩
def f9112 : AnnotatedLeaf := [⟨⟨18582438683403729,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨53475155354524206,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t9112 : CornerProof.Search := .done
def c9117 : Cut := ⟨9117,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]⟩
def f9117 : AnnotatedLeaf := [⟨⟨20417813914148901,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51639780123779034,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t9117 : CornerProof.Search := .done
def c9120 : Cut := ⟨9120,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]⟩
def f9120 : AnnotatedLeaf := [⟨⟨20417813914148901,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51639780123779034,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t9120 : CornerProof.Search := .done
def c9125 : Cut := ⟨9125,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9125 : AnnotatedLeaf := [⟨⟨1526280506182184,[0, 8, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨70531313531745751,[0, 9, 8, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9125 : CornerProof.Search := .done
def c9126 : Cut := ⟨9126,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f9126 : AnnotatedLeaf := [⟨⟨1526280506182184,[0, 8, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨70531313531745751,[0, 9, 8, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9126 : CornerProof.Search := .done
def c9137 : Cut := ⟨9137,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f9137 : AnnotatedLeaf := [⟨⟨1526280506182184,[0, 8, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨70531313531745751,[0, 9, 8, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9137 : CornerProof.Search := .done
def cuts : List Cut := [c8953,c8966,c8984,c8985,c8995,c8998,c8999,c9005,c9035,c9041,c9056,c9065,c9112,c9117,c9120,c9125,c9126,c9137]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8953,t8953,c8953.box),(f8966,t8966,c8966.box),(f8984,t8984,c8984.box),(f8985,t8985,c8985.box),(f8995,t8995,c8995.box),(f8998,t8998,c8998.box),(f8999,t8999,c8999.box),(f9005,t9005,c9005.box),(f9035,t9035,c9035.box),(f9041,t9041,c9041.box),(f9056,t9056,c9056.box),(f9065,t9065,c9065.box),(f9112,t9112,c9112.box),(f9117,t9117,c9117.box),(f9120,t9120,c9120.box),(f9125,t9125,c9125.box),(f9126,t9126,c9126.box),(f9137,t9137,c9137.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8953 : FifthStrict.CornerKernel.rawCheck f8953 t8953 c8953.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8953 : StrictCut c8953 := physical c8953 f8953 t8953 check8953
theorem check8966 : FifthStrict.CornerKernel.rawCheck f8966 t8966 c8966.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8966 : StrictCut c8966 := physical c8966 f8966 t8966 check8966
theorem check8984 : FifthStrict.CornerKernel.rawCheck f8984 t8984 c8984.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8984 : StrictCut c8984 := physical c8984 f8984 t8984 check8984
theorem check8985 : FifthStrict.CornerKernel.rawCheck f8985 t8985 c8985.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8985 : StrictCut c8985 := physical c8985 f8985 t8985 check8985
theorem check8995 : FifthStrict.CornerKernel.rawCheck f8995 t8995 c8995.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8995 : StrictCut c8995 := physical c8995 f8995 t8995 check8995
theorem check8998 : FifthStrict.CornerKernel.rawCheck f8998 t8998 c8998.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8998 : StrictCut c8998 := physical c8998 f8998 t8998 check8998
theorem check8999 : FifthStrict.CornerKernel.rawCheck f8999 t8999 c8999.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8999 : StrictCut c8999 := physical c8999 f8999 t8999 check8999
theorem check9005 : FifthStrict.CornerKernel.rawCheck f9005 t9005 c9005.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9005 : StrictCut c9005 := physical c9005 f9005 t9005 check9005
theorem check9035 : FifthStrict.CornerKernel.rawCheck f9035 t9035 c9035.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9035 : StrictCut c9035 := physical c9035 f9035 t9035 check9035
theorem check9041 : FifthStrict.CornerKernel.rawCheck f9041 t9041 c9041.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9041 : StrictCut c9041 := physical c9041 f9041 t9041 check9041
theorem check9056 : FifthStrict.CornerKernel.rawCheck f9056 t9056 c9056.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9056 : StrictCut c9056 := physical c9056 f9056 t9056 check9056
theorem check9065 : FifthStrict.CornerKernel.rawCheck f9065 t9065 c9065.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9065 : StrictCut c9065 := physical c9065 f9065 t9065 check9065
theorem check9112 : FifthStrict.CornerKernel.rawCheck f9112 t9112 c9112.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9112 : StrictCut c9112 := physical c9112 f9112 t9112 check9112
theorem check9117 : FifthStrict.CornerKernel.rawCheck f9117 t9117 c9117.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9117 : StrictCut c9117 := physical c9117 f9117 t9117 check9117
theorem check9120 : FifthStrict.CornerKernel.rawCheck f9120 t9120 c9120.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9120 : StrictCut c9120 := physical c9120 f9120 t9120 check9120
theorem check9125 : FifthStrict.CornerKernel.rawCheck f9125 t9125 c9125.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9125 : StrictCut c9125 := physical c9125 f9125 t9125 check9125
theorem check9126 : FifthStrict.CornerKernel.rawCheck f9126 t9126 c9126.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9126 : StrictCut c9126 := physical c9126 f9126 t9126 check9126
theorem check9137 : FifthStrict.CornerKernel.rawCheck f9137 t9137 c9137.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9137 : StrictCut c9137 := physical c9137 f9137 t9137 check9137
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8953
  · exact area8966
  · exact area8984
  · exact area8985
  · exact area8995
  · exact area8998
  · exact area8999
  · exact area9005
  · exact area9035
  · exact area9041
  · exact area9056
  · exact area9065
  · exact area9112
  · exact area9117
  · exact area9120
  · exact area9125
  · exact area9126
  · exact area9137
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0061
