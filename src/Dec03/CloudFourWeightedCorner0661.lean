import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0661
def c31957 : Cut := ⟨31957,[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-148502054400884)]⟩
def f31957 : AnnotatedLeaf := [⟨⟨32443230018726311,[0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨39614364019201624,[0, 6, 2, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t31957 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))
def c32186 : Cut := ⟨32186,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-10878787173485114,-5439393586742557),(-15084860995073005,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]⟩
def f32186 : AnnotatedLeaf := [⟨⟨46441077203752042,[0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25616516834175893,[0, 2, 6, 10, 1]⟩,.terminal⟩]
def t32186 : CornerProof.Search := (.branch (1,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done)
def c32233 : Cut := ⟨32233,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-11900979629260531,-8610882487532389),(0,10722164228236154),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f32233 : AnnotatedLeaf := [⟨⟨2585012719375888,[0, 2, 12, 1, 3, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨69472581318552047,[0, 11, 5, 12, 1, 7, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩]
def t32233 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (2,0) .done .done) .done)))
def c32308 : Cut := ⟨32308,[(0,589519812669036),(121588461362988816,122030601222490594),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8879972565267775,9149062643003162),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32308 : AnnotatedLeaf := [⟨⟨42453788756464967,[4, 7, 12, 0, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29603805281462968,[4, 7, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.rotate 9 .terminal)⟩]
def t32308 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)
def c32533 : Cut := ⟨32533,[(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(3537118876014220,10611356628042660),(6799241983428195,8159090380113834),(2152720621883097,4305441243766194),(-679924198342820,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32533 : AnnotatedLeaf := [⟨⟨51664317391873611,[0, 9, 8, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20393276646054324,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t32533 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done .done) .done)))
def c32665 : Cut := ⟨32665,[(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(10878787173485113,11558711371827932),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f32665 : AnnotatedLeaf := [⟨⟨63091614681337994,[0, 9, 2, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8965979356589941,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t32665 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done)
def c32713 : Cut := ⟨32713,[(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f32713 : AnnotatedLeaf := [⟨⟨36244319841579529,[0, 9, 2, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35813274196348406,[0, 7, 2, 10, 1, 3, 5, 6, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32713 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))
def c32718 : Cut := ⟨32718,[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12434222398387826,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]⟩
def f32718 : AnnotatedLeaf := [⟨⟨48912786274032317,[0, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23144807763895618,[0, 7, 2, 8, 10, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32718 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))
def cuts : List Cut := [c31957,c32186,c32233,c32308,c32533,c32665,c32713,c32718]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31957,t31957,c31957.box),(f32186,t32186,c32186.box),(f32233,t32233,c32233.box),(f32308,t32308,c32308.box),(f32533,t32533,c32533.box),(f32665,t32665,c32665.box),(f32713,t32713,c32713.box),(f32718,t32718,c32718.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31957 : FifthStrict.CornerKernel.rawCheck f31957 t31957 c31957.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31957 : StrictCut c31957 := physical c31957 f31957 t31957 check31957
theorem check32186 : FifthStrict.CornerKernel.rawCheck f32186 t32186 c32186.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32186 : StrictCut c32186 := physical c32186 f32186 t32186 check32186
theorem check32233 : FifthStrict.CornerKernel.rawCheck f32233 t32233 c32233.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32233 : StrictCut c32233 := physical c32233 f32233 t32233 check32233
theorem check32308 : FifthStrict.CornerKernel.rawCheck f32308 t32308 c32308.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32308 : StrictCut c32308 := physical c32308 f32308 t32308 check32308
theorem check32533 : FifthStrict.CornerKernel.rawCheck f32533 t32533 c32533.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32533 : StrictCut c32533 := physical c32533 f32533 t32533 check32533
theorem check32665 : FifthStrict.CornerKernel.rawCheck f32665 t32665 c32665.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32665 : StrictCut c32665 := physical c32665 f32665 t32665 check32665
theorem check32713 : FifthStrict.CornerKernel.rawCheck f32713 t32713 c32713.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32713 : StrictCut c32713 := physical c32713 f32713 t32713 check32713
theorem check32718 : FifthStrict.CornerKernel.rawCheck f32718 t32718 c32718.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32718 : StrictCut c32718 := physical c32718 f32718 t32718 check32718
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31957
  · exact area32186
  · exact area32233
  · exact area32308
  · exact area32533
  · exact area32665
  · exact area32713
  · exact area32718
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0661
