import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0667
def c5302 : Cut := ⟨5302,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5302 : AnnotatedLeaf := [⟨⟨8505268833377770,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14893784951107693,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨48658540253442471,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5302 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done))
def c5458 : Cut := ⟨5458,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f5458 : AnnotatedLeaf := [⟨⟨14815728907760293,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13411515623203021,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨43830349506964620,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t5458 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done)
def c5471 : Cut := ⟨5471,[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(0,2152720621883097)]⟩
def f5471 : AnnotatedLeaf := [⟨⟨19902867793126934,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨35414570881625266,[0, 9, 2, 5, 3, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨16740155363175734,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5471 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,0) (.branch (0,1) .done .done) .done) .done))
def c5756 : Cut := ⟨5756,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5756 : AnnotatedLeaf := [⟨⟨4147986825939631,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4396241090070981,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨63513366121917323,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5756 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done))
def c6069 : Cut := ⟨6069,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f6069 : AnnotatedLeaf := [⟨⟨11374517767962579,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2819654439302345,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨57863421830663010,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6069 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)))
def c6230 : Cut := ⟨6230,[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6230 : AnnotatedLeaf := [⟨⟨5591865870459743,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨22942069183441484,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨43523658984026708,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t6230 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,0) (.branch (1,3) .done .done) .done) .done))
def c6245 : Cut := ⟨6245,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6245 : AnnotatedLeaf := [⟨⟨16840580790166715,[9, 0, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33688742975967361,[9, 0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21528270271793858,[9, 0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t6245 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))))
def c7172 : Cut := ⟨7172,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f7172 : AnnotatedLeaf := [⟨⟨19035732326966845,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5946510650172302,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47075351060788788,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t7172 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))))
def cuts : List Cut := [c5302,c5458,c5471,c5756,c6069,c6230,c6245,c7172]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5302,t5302,c5302.box),(f5458,t5458,c5458.box),(f5471,t5471,c5471.box),(f5756,t5756,c5756.box),(f6069,t6069,c6069.box),(f6230,t6230,c6230.box),(f6245,t6245,c6245.box),(f7172,t7172,c7172.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5302 : FifthStrict.CornerKernel.rawCheck f5302 t5302 c5302.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5302 : StrictCut c5302 := physical c5302 f5302 t5302 check5302
theorem check5458 : FifthStrict.CornerKernel.rawCheck f5458 t5458 c5458.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5458 : StrictCut c5458 := physical c5458 f5458 t5458 check5458
theorem check5471 : FifthStrict.CornerKernel.rawCheck f5471 t5471 c5471.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5471 : StrictCut c5471 := physical c5471 f5471 t5471 check5471
theorem check5756 : FifthStrict.CornerKernel.rawCheck f5756 t5756 c5756.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5756 : StrictCut c5756 := physical c5756 f5756 t5756 check5756
theorem check6069 : FifthStrict.CornerKernel.rawCheck f6069 t6069 c6069.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6069 : StrictCut c6069 := physical c6069 f6069 t6069 check6069
theorem check6230 : FifthStrict.CornerKernel.rawCheck f6230 t6230 c6230.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6230 : StrictCut c6230 := physical c6230 f6230 t6230 check6230
theorem check6245 : FifthStrict.CornerKernel.rawCheck f6245 t6245 c6245.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6245 : StrictCut c6245 := physical c6245 f6245 t6245 check6245
theorem check7172 : FifthStrict.CornerKernel.rawCheck f7172 t7172 c7172.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7172 : StrictCut c7172 := physical c7172 f7172 t7172 check7172
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5302
  · exact area5458
  · exact area5471
  · exact area5756
  · exact area6069
  · exact area6230
  · exact area6245
  · exact area7172
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0667
