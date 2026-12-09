import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0014
def c16028 : Cut := ⟨16028,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4403121797668068),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16028 : AnnotatedLeaf := [⟨⟨29349520877574553,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42708073160353382,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t16028 : CornerProof.Search := (.branch (2,1) .done .done)
def c16366 : Cut := ⟨16366,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f16366 : AnnotatedLeaf := [⟨⟨35104685036737336,[0, 5, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36952909001190599,[0, 9, 5, 1, 7, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t16366 : CornerProof.Search := (.branch (2,1) .done .done)
def c16455 : Cut := ⟨16455,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f16455 : AnnotatedLeaf := [⟨⟨2229881622961167,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨69827712414966768,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t16455 : CornerProof.Search := (.branch (2,3) .done .done)
def c16723 : Cut := ⟨16723,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16723 : AnnotatedLeaf := [⟨⟨39068911234879789,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32988682803048146,[4, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16723 : CornerProof.Search := (.branch (2,3) .done .done)
def c16943 : Cut := ⟨16943,[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f16943 : AnnotatedLeaf := [⟨⟨32394577884153407,[4, 0, 2, 5, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨39663016153774528,[7, 0, 2, 5, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t16943 : CornerProof.Search := (.branch (2,0) .done .done)
def c16948 : Cut := ⟨16948,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f16948 : AnnotatedLeaf := [⟨⟨32394577884153407,[4, 0, 2, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39663016153774528,[7, 0, 2, 5, 10, 1, 6]⟩,.terminal⟩]
def t16948 : CornerProof.Search := (.branch (2,0) .done .done)
def c17204 : Cut := ⟨17204,[(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f17204 : AnnotatedLeaf := [⟨⟨54798872956666521,[4, 7, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17258721081261414,[4, 7, 8, 10, 1]⟩,.terminal⟩]
def t17204 : CornerProof.Search := (.branch (2,0) .done .done)
def c17364 : Cut := ⟨17364,[(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f17364 : AnnotatedLeaf := [⟨⟨35006964058525206,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨37050629979402729,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t17364 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c16028,c16366,c16455,c16723,c16943,c16948,c17204,c17364]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16028,t16028,c16028.box),(f16366,t16366,c16366.box),(f16455,t16455,c16455.box),(f16723,t16723,c16723.box),(f16943,t16943,c16943.box),(f16948,t16948,c16948.box),(f17204,t17204,c17204.box),(f17364,t17364,c17364.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16028 : FifthStrict.CornerKernel.rawCheck f16028 t16028 c16028.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16028 : StrictCut c16028 := physical c16028 f16028 t16028 check16028
theorem check16366 : FifthStrict.CornerKernel.rawCheck f16366 t16366 c16366.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16366 : StrictCut c16366 := physical c16366 f16366 t16366 check16366
theorem check16455 : FifthStrict.CornerKernel.rawCheck f16455 t16455 c16455.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16455 : StrictCut c16455 := physical c16455 f16455 t16455 check16455
theorem check16723 : FifthStrict.CornerKernel.rawCheck f16723 t16723 c16723.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16723 : StrictCut c16723 := physical c16723 f16723 t16723 check16723
theorem check16943 : FifthStrict.CornerKernel.rawCheck f16943 t16943 c16943.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16943 : StrictCut c16943 := physical c16943 f16943 t16943 check16943
theorem check16948 : FifthStrict.CornerKernel.rawCheck f16948 t16948 c16948.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16948 : StrictCut c16948 := physical c16948 f16948 t16948 check16948
theorem check17204 : FifthStrict.CornerKernel.rawCheck f17204 t17204 c17204.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17204 : StrictCut c17204 := physical c17204 f17204 t17204 check17204
theorem check17364 : FifthStrict.CornerKernel.rawCheck f17364 t17364 c17364.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17364 : StrictCut c17364 := physical c17364 f17364 t17364 check17364
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16028
  · exact area16366
  · exact area16455
  · exact area16723
  · exact area16943
  · exact area16948
  · exact area17204
  · exact area17364
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0014
