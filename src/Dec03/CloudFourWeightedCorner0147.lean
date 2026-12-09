import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0147
def c7077 : Cut := ⟨7077,[(16506554754733027,18864634005409174),(91965090776369723,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f7077 : AnnotatedLeaf := [⟨⟨119787895810305,[9, 5, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7827144318983975,[9, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨37002320983092634,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21220815887829820,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨5887524952211201,[9, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t7077 : CornerProof.Search := (.branch (0,0) .done .done)
def c7204 : Cut := ⟨7204,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7204 : AnnotatedLeaf := [⟨⟨1313302828532333,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11745523933231867,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3113598403086914,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37466068632875109,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18419100240201710,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7204 : CornerProof.Search := (.branch (1,3) .done .done)
def c7207 : Cut := ⟨7207,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7207 : AnnotatedLeaf := [⟨⟨1313302828532333,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11745523933231867,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3113598403086914,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37466068632875109,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18419100240201710,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7207 : CornerProof.Search := (.branch (1,3) .done .done)
def c7219 : Cut := ⟨7219,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7219 : AnnotatedLeaf := [⟨⟨8590189411431951,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26562164210624912,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3173416870602493,[2, 10, 1, 11, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨21237661635041533,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12494161910227045,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t7219 : CornerProof.Search := (.branch (1,0) .done .done)
def c7878 : Cut := ⟨7878,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f7878 : AnnotatedLeaf := [⟨⟨14824912993583484,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20190875563179787,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨271687321383202,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19117070415596629,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17653047744184831,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7878 : CornerProof.Search := (.branch (1,0) .done .done)
def c7893 : Cut := ⟨7893,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7893 : AnnotatedLeaf := [⟨⟨29274394307823350,[9, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25000695871109046,[9, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5928191165737855,[5, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨9312857706072356,[5, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2541454987185326,[9, 2, 10, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t7893 : CornerProof.Search := (.branch (0,0) .done .done)
def c8336 : Cut := ⟨8336,[(56593902016227524,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-13598483966856393,-12238635570170754),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,4305441243766194)]⟩
def f8336 : AnnotatedLeaf := [⟨⟨28255023930189011,[4, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨776349382079414,[2, 7, 1, 3, 5, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28871375261532321,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨5171656241048387,[5, 0, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8983189223078800,[4, 0, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t8336 : CornerProof.Search := (.branch (0,3) .done .done)
def c8408 : Cut := ⟨8408,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-45136876905358)]⟩
def f8408 : AnnotatedLeaf := [⟨⟨3716923234650669,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28057320662546356,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15333110055724474,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13710886161739704,[2, 7, 1, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11239353923266731,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t8408 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c7077,c7204,c7207,c7219,c7878,c7893,c8336,c8408]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7077,t7077,c7077.box),(f7204,t7204,c7204.box),(f7207,t7207,c7207.box),(f7219,t7219,c7219.box),(f7878,t7878,c7878.box),(f7893,t7893,c7893.box),(f8336,t8336,c8336.box),(f8408,t8408,c8408.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7077 : FifthStrict.CornerKernel.rawCheck f7077 t7077 c7077.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7077 : StrictCut c7077 := physical c7077 f7077 t7077 check7077
theorem check7204 : FifthStrict.CornerKernel.rawCheck f7204 t7204 c7204.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7204 : StrictCut c7204 := physical c7204 f7204 t7204 check7204
theorem check7207 : FifthStrict.CornerKernel.rawCheck f7207 t7207 c7207.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7207 : StrictCut c7207 := physical c7207 f7207 t7207 check7207
theorem check7219 : FifthStrict.CornerKernel.rawCheck f7219 t7219 c7219.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7219 : StrictCut c7219 := physical c7219 f7219 t7219 check7219
theorem check7878 : FifthStrict.CornerKernel.rawCheck f7878 t7878 c7878.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7878 : StrictCut c7878 := physical c7878 f7878 t7878 check7878
theorem check7893 : FifthStrict.CornerKernel.rawCheck f7893 t7893 c7893.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7893 : StrictCut c7893 := physical c7893 f7893 t7893 check7893
theorem check8336 : FifthStrict.CornerKernel.rawCheck f8336 t8336 c8336.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8336 : StrictCut c8336 := physical c8336 f8336 t8336 check8336
theorem check8408 : FifthStrict.CornerKernel.rawCheck f8408 t8408 c8408.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8408 : StrictCut c8408 := physical c8408 f8408 t8408 check8408
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7077
  · exact area7204
  · exact area7207
  · exact area7219
  · exact area7878
  · exact area7893
  · exact area8336
  · exact area8408
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0147
