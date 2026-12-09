import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0455
def c16556 : Cut := ⟨16556,[(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f16556 : AnnotatedLeaf := [⟨⟨50007297316451267,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22050296721476668,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16556 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (2,0) .done .done) .done) .done)
def c16626 : Cut := ⟨16626,[(0,9432317002704587),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f16626 : AnnotatedLeaf := [⟨⟨5580785646282125,[0, 9, 7, 10, 1, 11, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨66476808391645810,[0, 7, 10, 1, 11, 5, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t16626 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done .done) .done))
def c16693 : Cut := ⟨16693,[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f16693 : AnnotatedLeaf := [⟨⟨29759528587650363,[2, 1, 9, 4, 11, 0, 6]⟩,.terminal⟩,⟨⟨42298065450277572,[4, 0, 6, 2, 12, 1, 9, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t16693 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) .done .done)))
def c16945 : Cut := ⟨16945,[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f16945 : AnnotatedLeaf := [⟨⟨32394577884153407,[4, 0, 2, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39663016153774528,[7, 0, 2, 5, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩]
def t16945 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def c16955 : Cut := ⟨16955,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f16955 : AnnotatedLeaf := [⟨⟨46792186621728319,[0, 8, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25265407416199616,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩]
def t16955 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c16988 : Cut := ⟨16988,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f16988 : AnnotatedLeaf := [⟨⟨1344633471733327,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨70712960566194608,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16988 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done))
def c17217 : Cut := ⟨17217,[(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f17217 : AnnotatedLeaf := [⟨⟨36054563157267268,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨36003030880660667,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t17217 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)
def c17512 : Cut := ⟨17512,[(63668139768255964,64847179393594037),(311266461089251372,312150740808254927),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f17512 : AnnotatedLeaf := [⟨⟨8254783945860113,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨63802810092067822,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t17512 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) .done .done)))
def cuts : List Cut := [c16556,c16626,c16693,c16945,c16955,c16988,c17217,c17512]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16556,t16556,c16556.box),(f16626,t16626,c16626.box),(f16693,t16693,c16693.box),(f16945,t16945,c16945.box),(f16955,t16955,c16955.box),(f16988,t16988,c16988.box),(f17217,t17217,c17217.box),(f17512,t17512,c17512.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16556 : FifthStrict.CornerKernel.rawCheck f16556 t16556 c16556.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16556 : StrictCut c16556 := physical c16556 f16556 t16556 check16556
theorem check16626 : FifthStrict.CornerKernel.rawCheck f16626 t16626 c16626.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16626 : StrictCut c16626 := physical c16626 f16626 t16626 check16626
theorem check16693 : FifthStrict.CornerKernel.rawCheck f16693 t16693 c16693.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16693 : StrictCut c16693 := physical c16693 f16693 t16693 check16693
theorem check16945 : FifthStrict.CornerKernel.rawCheck f16945 t16945 c16945.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16945 : StrictCut c16945 := physical c16945 f16945 t16945 check16945
theorem check16955 : FifthStrict.CornerKernel.rawCheck f16955 t16955 c16955.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16955 : StrictCut c16955 := physical c16955 f16955 t16955 check16955
theorem check16988 : FifthStrict.CornerKernel.rawCheck f16988 t16988 c16988.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16988 : StrictCut c16988 := physical c16988 f16988 t16988 check16988
theorem check17217 : FifthStrict.CornerKernel.rawCheck f17217 t17217 c17217.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17217 : StrictCut c17217 := physical c17217 f17217 t17217 check17217
theorem check17512 : FifthStrict.CornerKernel.rawCheck f17512 t17512 c17512.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17512 : StrictCut c17512 := physical c17512 f17512 t17512 check17512
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16556
  · exact area16626
  · exact area16693
  · exact area16945
  · exact area16955
  · exact area16988
  · exact area17217
  · exact area17512
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0455
