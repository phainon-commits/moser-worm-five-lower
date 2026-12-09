import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0945
def c32439 : Cut := ⟨32439,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-2719696793371279),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f32439 : AnnotatedLeaf := [⟨⟨6452065367300183,[9, 2, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨24089775399654423,[9, 8, 5, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18782567788929942,[9, 2, 3, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22733185482043386,[9, 2, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32439 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done))))
def c33094 : Cut := ⟨33094,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33094 : AnnotatedLeaf := [⟨⟨22753706957689044,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9633318065630089,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11498090344784539,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28172478669824262,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t33094 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))) .done)
def c33225 : Cut := ⟨33225,[(61310060517579817,62489100142917890),(310161111440496927,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-5112711476972357),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33225 : AnnotatedLeaf := [⟨⟨14304544193147106,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22444069351212575,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6612372682937831,[0, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28696607810630423,[7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t33225 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done) .done) .done))
def c33250 : Cut := ⟨33250,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-4305441243766195,0)]⟩
def f33250 : AnnotatedLeaf := [⟨⟨29390075438569776,[0, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨13018576758869151,[0, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2842222586682425,[0, 6, 2, 10, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26806719253806582,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.rotate 7 .terminal)⟩]
def t33250 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (0,3) .done .done)) (.branch (1,0) (.branch (1,3) .done .done) .done)) .done)
def c33261 : Cut := ⟨33261,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f33261 : AnnotatedLeaf := [⟨⟨32890530992481263,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10509048273376647,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20445947648819506,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8212067123250519,[2, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t33261 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (2,0) (.branch (1,3) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done) .done))
def c33267 : Cut := ⟨33267,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,9518938776799473),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33267 : AnnotatedLeaf := [⟨⟨34362987142048095,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1912183077554862,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2001972316103267,[2, 7, 1, 3, 5, 4, 12, 0, 9]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨33780451502221710,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t33267 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,0) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)) .done) .done)
def c33273 : Cut := ⟨33273,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f33273 : AnnotatedLeaf := [⟨⟨4662363115507946,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23234109965165921,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9068008226004035,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35093112731250033,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t33273 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done) .done))
def c33295 : Cut := ⟨33295,[(0,18864634005409174),(307729342213237151,309497901651244261),(183930181552739446,198078657056796327),(-27196967933712784,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-11041360634849724),(15069044353181679,16145404664123228),(0,5439393586742556),(12916323731298582,17221764975064777)]⟩
def f33295 : AnnotatedLeaf := [⟨⟨19555644008851559,[2, 12, 1, 10]⟩,.terminal⟩,⟨⟨10060028726003890,[2, 12, 1, 9, 8, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34711739772296173,[2, 0, 7, 12, 1, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7730181530776312,[2, 12, 1, 5]⟩,.terminal⟩]
def t33295 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done)))
def cuts : List Cut := [c32439,c33094,c33225,c33250,c33261,c33267,c33273,c33295]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32439,t32439,c32439.box),(f33094,t33094,c33094.box),(f33225,t33225,c33225.box),(f33250,t33250,c33250.box),(f33261,t33261,c33261.box),(f33267,t33267,c33267.box),(f33273,t33273,c33273.box),(f33295,t33295,c33295.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32439 : FifthStrict.CornerKernel.rawCheck f32439 t32439 c32439.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32439 : StrictCut c32439 := physical c32439 f32439 t32439 check32439
theorem check33094 : FifthStrict.CornerKernel.rawCheck f33094 t33094 c33094.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33094 : StrictCut c33094 := physical c33094 f33094 t33094 check33094
theorem check33225 : FifthStrict.CornerKernel.rawCheck f33225 t33225 c33225.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33225 : StrictCut c33225 := physical c33225 f33225 t33225 check33225
theorem check33250 : FifthStrict.CornerKernel.rawCheck f33250 t33250 c33250.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33250 : StrictCut c33250 := physical c33250 f33250 t33250 check33250
theorem check33261 : FifthStrict.CornerKernel.rawCheck f33261 t33261 c33261.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33261 : StrictCut c33261 := physical c33261 f33261 t33261 check33261
theorem check33267 : FifthStrict.CornerKernel.rawCheck f33267 t33267 c33267.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33267 : StrictCut c33267 := physical c33267 f33267 t33267 check33267
theorem check33273 : FifthStrict.CornerKernel.rawCheck f33273 t33273 c33273.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33273 : StrictCut c33273 := physical c33273 f33273 t33273 check33273
theorem check33295 : FifthStrict.CornerKernel.rawCheck f33295 t33295 c33295.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33295 : StrictCut c33295 := physical c33295 f33295 t33295 check33295
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32439
  · exact area33094
  · exact area33225
  · exact area33250
  · exact area33261
  · exact area33267
  · exact area33273
  · exact area33295
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0945
