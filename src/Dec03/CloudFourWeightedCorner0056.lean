import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0056
def c19151 : Cut := ⟨19151,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,14148475504056880),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19151 : AnnotatedLeaf := [⟨⟨46309603583801418,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12083765606040750,[0, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13664224848085766,[0, 8, 10, 1, 4]⟩,.terminal⟩]
def t19151 : CornerProof.Search := (.branch (2,0) .done .done)
def c19169 : Cut := ⟨19169,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]⟩
def f19169 : AnnotatedLeaf := [⟨⟨22485872650130829,[12, 0, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9968403397870208,[12, 0, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨39603317989926897,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19169 : CornerProof.Search := (.branch (2,3) .done .done)
def c19187 : Cut := ⟨19187,[(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(2549715743785573,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19187 : AnnotatedLeaf := [⟨⟨17698739193986952,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3599533058998899,[0, 7, 8, 3, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨50759321784942083,[2, 10, 1, 4, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩]
def t19187 : CornerProof.Search := (.branch (0,3) .done .done)
def c19198 : Cut := ⟨19198,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f19198 : AnnotatedLeaf := [⟨⟨32680761032000907,[0, 9, 7, 8, 1, 3, 11, 6, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1939004787553224,[8, 1, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨37437828218373803,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t19198 : CornerProof.Search := (.branch (2,0) .done .done)
def c19346 : Cut := ⟨19346,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(11301783264886259,11839963420357033),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19346 : AnnotatedLeaf := [⟨⟨29404156674756367,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34152543875409049,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8500893487762518,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19346 : CornerProof.Search := (.branch (0,1) .done .done)
def c19488 : Cut := ⟨19488,[(14148475504056880,16506554754733027),(240524083568966969,254672559073023850),(8842797190035550,10611356628042660),(8159090380113834,10878787173485113),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f19488 : AnnotatedLeaf := [⟨⟨3366898644102658,[0, 9, 10, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36979893668486781,[0, 9, 2, 10, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨31710801725338496,[0, 7, 8, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t19488 : CornerProof.Search := (.branch (1,1) .done .done)
def c19538 : Cut := ⟨19538,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19538 : AnnotatedLeaf := [⟨⟨13384615284984949,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨8714190010238494,[0, 2, 10, 1, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49958788742704491,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t19538 : CornerProof.Search := (.branch (2,0) .done .done)
def c19905 : Cut := ⟨19905,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f19905 : AnnotatedLeaf := [⟨⟨15119161562756563,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16770075982063291,[0, 6, 2, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40168356493108081,[0, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19905 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c19151,c19169,c19187,c19198,c19346,c19488,c19538,c19905]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19151,t19151,c19151.box),(f19169,t19169,c19169.box),(f19187,t19187,c19187.box),(f19198,t19198,c19198.box),(f19346,t19346,c19346.box),(f19488,t19488,c19488.box),(f19538,t19538,c19538.box),(f19905,t19905,c19905.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19151 : FifthStrict.CornerKernel.rawCheck f19151 t19151 c19151.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19151 : StrictCut c19151 := physical c19151 f19151 t19151 check19151
theorem check19169 : FifthStrict.CornerKernel.rawCheck f19169 t19169 c19169.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19169 : StrictCut c19169 := physical c19169 f19169 t19169 check19169
theorem check19187 : FifthStrict.CornerKernel.rawCheck f19187 t19187 c19187.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19187 : StrictCut c19187 := physical c19187 f19187 t19187 check19187
theorem check19198 : FifthStrict.CornerKernel.rawCheck f19198 t19198 c19198.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19198 : StrictCut c19198 := physical c19198 f19198 t19198 check19198
theorem check19346 : FifthStrict.CornerKernel.rawCheck f19346 t19346 c19346.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19346 : StrictCut c19346 := physical c19346 f19346 t19346 check19346
theorem check19488 : FifthStrict.CornerKernel.rawCheck f19488 t19488 c19488.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19488 : StrictCut c19488 := physical c19488 f19488 t19488 check19488
theorem check19538 : FifthStrict.CornerKernel.rawCheck f19538 t19538 c19538.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19538 : StrictCut c19538 := physical c19538 f19538 t19538 check19538
theorem check19905 : FifthStrict.CornerKernel.rawCheck f19905 t19905 c19905.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19905 : StrictCut c19905 := physical c19905 f19905 t19905 check19905
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19151
  · exact area19169
  · exact area19187
  · exact area19198
  · exact area19346
  · exact area19488
  · exact area19538
  · exact area19905
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0056
