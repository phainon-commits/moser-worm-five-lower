import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0449
def c7096 : Cut := ⟨7096,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7096 : AnnotatedLeaf := [⟨⟨50610900146816145,[8, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21446693891111790,[4, 9, 2, 6, 10, 1]⟩,.terminal⟩]
def t7096 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c7201 : Cut := ⟨7201,[(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7201 : AnnotatedLeaf := [⟨⟨66387739945210567,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5669854092717368,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t7201 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) .done .done)))
def c7879 : Cut := ⟨7879,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f7879 : AnnotatedLeaf := [⟨⟨1614912355655152,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨70442681682272783,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t7879 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c8148 : Cut := ⟨8148,[(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(0,3537118876014220),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f8148 : AnnotatedLeaf := [⟨⟨65364519948144169,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6693074089783766,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t8148 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c8362 : Cut := ⟨8362,[(61310060517579817,62489100142917890),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8362 : AnnotatedLeaf := [⟨⟨56911499868535786,[2, 7, 3, 4, 5, 12, 0, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15146094169392149,[2, 7, 10, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t8362 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)
def c8888 : Cut := ⟨8888,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8888 : AnnotatedLeaf := [⟨⟨7104406866956340,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨64953187170971595,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t8888 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)
def c8918 : Cut := ⟨8918,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8918 : AnnotatedLeaf := [⟨⟨50066109355610737,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21991484682317198,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩]
def t8918 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)
def c8927 : Cut := ⟨8927,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-216277265625138)]⟩
def f8927 : AnnotatedLeaf := [⟨⟨14817640883960495,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 7 .terminal)⟩,⟨⟨57239953153967440,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8927 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) .done .done)) .done)
def cuts : List Cut := [c7096,c7201,c7879,c8148,c8362,c8888,c8918,c8927]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7096,t7096,c7096.box),(f7201,t7201,c7201.box),(f7879,t7879,c7879.box),(f8148,t8148,c8148.box),(f8362,t8362,c8362.box),(f8888,t8888,c8888.box),(f8918,t8918,c8918.box),(f8927,t8927,c8927.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7096 : FifthStrict.CornerKernel.rawCheck f7096 t7096 c7096.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7096 : StrictCut c7096 := physical c7096 f7096 t7096 check7096
theorem check7201 : FifthStrict.CornerKernel.rawCheck f7201 t7201 c7201.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7201 : StrictCut c7201 := physical c7201 f7201 t7201 check7201
theorem check7879 : FifthStrict.CornerKernel.rawCheck f7879 t7879 c7879.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7879 : StrictCut c7879 := physical c7879 f7879 t7879 check7879
theorem check8148 : FifthStrict.CornerKernel.rawCheck f8148 t8148 c8148.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8148 : StrictCut c8148 := physical c8148 f8148 t8148 check8148
theorem check8362 : FifthStrict.CornerKernel.rawCheck f8362 t8362 c8362.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8362 : StrictCut c8362 := physical c8362 f8362 t8362 check8362
theorem check8888 : FifthStrict.CornerKernel.rawCheck f8888 t8888 c8888.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8888 : StrictCut c8888 := physical c8888 f8888 t8888 check8888
theorem check8918 : FifthStrict.CornerKernel.rawCheck f8918 t8918 c8918.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8918 : StrictCut c8918 := physical c8918 f8918 t8918 check8918
theorem check8927 : FifthStrict.CornerKernel.rawCheck f8927 t8927 c8927.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8927 : StrictCut c8927 := physical c8927 f8927 t8927 check8927
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7096
  · exact area7201
  · exact area7879
  · exact area8148
  · exact area8362
  · exact area8888
  · exact area8918
  · exact area8927
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0449
