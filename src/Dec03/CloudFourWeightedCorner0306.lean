import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0306
def c4206 : Cut := ⟨4206,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4206 : AnnotatedLeaf := [⟨⟨3266494100340266,[6, 2, 7, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨2875062621834652,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31877174527117153,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨34038862788635864,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4206 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c4212 : Cut := ⟨4212,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4212 : AnnotatedLeaf := [⟨⟨4364272454609950,[6, 2, 10, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨6880300262388904,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13161162983036856,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨47651858337892224,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t4212 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c4265 : Cut := ⟨4265,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4265 : AnnotatedLeaf := [⟨⟨1978504598876995,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨756457956079188,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39066258578670471,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30256372904301280,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4265 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c4349 : Cut := ⟨4349,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4349 : AnnotatedLeaf := [⟨⟨15134952537009458,[9, 2, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12049380574807599,[8, 9, 1, 11, 7]⟩,.terminal⟩,⟨⟨11980424844089177,[0, 2, 6, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32892836082021700,[0, 2, 6, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t4349 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c4354 : Cut := ⟨4354,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4354 : AnnotatedLeaf := [⟨⟨20056323663002739,[9, 0, 2, 10, 1, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1817800311501727,[9, 2, 10, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4734533551738137,[9, 0, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45448936511685331,[9, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4354 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c4355 : Cut := ⟨4355,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4355 : AnnotatedLeaf := [⟨⟨20056323663002739,[9, 0, 2, 10, 1, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1817800311501727,[9, 2, 10, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4734533551738137,[9, 0, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45448936511685331,[9, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4355 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c4361 : Cut := ⟨4361,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4361 : AnnotatedLeaf := [⟨⟨15134952537009458,[9, 2, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12049380574807599,[8, 9, 1, 11, 7]⟩,.terminal⟩,⟨⟨11980424844089177,[0, 2, 6, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32892836082021700,[0, 2, 6, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t4361 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c4598 : Cut := ⟨4598,[(70742377520284405,71067360526655314),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4598 : AnnotatedLeaf := [⟨⟨11356243014009595,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13302346697608551,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨11446262764711308,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨35952741561598480,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4598 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done .done) .done)
def cuts : List Cut := [c4206,c4212,c4265,c4349,c4354,c4355,c4361,c4598]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4206,t4206,c4206.box),(f4212,t4212,c4212.box),(f4265,t4265,c4265.box),(f4349,t4349,c4349.box),(f4354,t4354,c4354.box),(f4355,t4355,c4355.box),(f4361,t4361,c4361.box),(f4598,t4598,c4598.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4206 : FifthStrict.CornerKernel.rawCheck f4206 t4206 c4206.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4206 : StrictCut c4206 := physical c4206 f4206 t4206 check4206
theorem check4212 : FifthStrict.CornerKernel.rawCheck f4212 t4212 c4212.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4212 : StrictCut c4212 := physical c4212 f4212 t4212 check4212
theorem check4265 : FifthStrict.CornerKernel.rawCheck f4265 t4265 c4265.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4265 : StrictCut c4265 := physical c4265 f4265 t4265 check4265
theorem check4349 : FifthStrict.CornerKernel.rawCheck f4349 t4349 c4349.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4349 : StrictCut c4349 := physical c4349 f4349 t4349 check4349
theorem check4354 : FifthStrict.CornerKernel.rawCheck f4354 t4354 c4354.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4354 : StrictCut c4354 := physical c4354 f4354 t4354 check4354
theorem check4355 : FifthStrict.CornerKernel.rawCheck f4355 t4355 c4355.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4355 : StrictCut c4355 := physical c4355 f4355 t4355 check4355
theorem check4361 : FifthStrict.CornerKernel.rawCheck f4361 t4361 c4361.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4361 : StrictCut c4361 := physical c4361 f4361 t4361 check4361
theorem check4598 : FifthStrict.CornerKernel.rawCheck f4598 t4598 c4598.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4598 : StrictCut c4598 := physical c4598 f4598 t4598 check4598
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4206
  · exact area4212
  · exact area4265
  · exact area4349
  · exact area4354
  · exact area4355
  · exact area4361
  · exact area4598
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0306
