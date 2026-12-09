import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0239
def c17292 : Cut := ⟨17292,[(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-7773456511509325,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17292 : AnnotatedLeaf := [⟨⟨24746357471082001,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨47311236566845934,[2, 1, 6, 0, 7]⟩,.terminal⟩]
def t17292 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c17304 : Cut := ⟨17304,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12716585124657029),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f17304 : AnnotatedLeaf := [⟨⟨56227559089829300,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15830034948098635,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t17304 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c17349 : Cut := ⟨17349,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f17349 : AnnotatedLeaf := [⟨⟨31000640516909102,[0, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41056953521018833,[0, 9, 2, 8, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17349 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c17501 : Cut := ⟨17501,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17501 : AnnotatedLeaf := [⟨⟨24255399539288043,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47802194498639892,[0, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t17501 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c17547 : Cut := ⟨17547,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7565612866690385)]⟩
def f17547 : AnnotatedLeaf := [⟨⟨33268613729633757,[0, 6, 2, 7, 12, 1, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38788980308294178,[0, 2, 1, 9, 8, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t17547 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done .done) .done)
def c17554 : Cut := ⟨17554,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3822610688003774,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17554 : AnnotatedLeaf := [⟨⟨40991741974875261,[0, 6, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31065852063052674,[0, 6, 2, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t17554 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done .done))
def c17660 : Cut := ⟨17660,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f17660 : AnnotatedLeaf := [⟨⟨20200751436921531,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨51856842601006404,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩]
def t17660 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c17840 : Cut := ⟨17840,[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17150822112006616),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f17840 : AnnotatedLeaf := [⟨⟨39898266544197823,[8, 0, 9, 10, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨32159327493730112,[8, 0, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t17840 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c17292,c17304,c17349,c17501,c17547,c17554,c17660,c17840]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17292,t17292,c17292.box),(f17304,t17304,c17304.box),(f17349,t17349,c17349.box),(f17501,t17501,c17501.box),(f17547,t17547,c17547.box),(f17554,t17554,c17554.box),(f17660,t17660,c17660.box),(f17840,t17840,c17840.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17292 : FifthStrict.CornerKernel.rawCheck f17292 t17292 c17292.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17292 : StrictCut c17292 := physical c17292 f17292 t17292 check17292
theorem check17304 : FifthStrict.CornerKernel.rawCheck f17304 t17304 c17304.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17304 : StrictCut c17304 := physical c17304 f17304 t17304 check17304
theorem check17349 : FifthStrict.CornerKernel.rawCheck f17349 t17349 c17349.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17349 : StrictCut c17349 := physical c17349 f17349 t17349 check17349
theorem check17501 : FifthStrict.CornerKernel.rawCheck f17501 t17501 c17501.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17501 : StrictCut c17501 := physical c17501 f17501 t17501 check17501
theorem check17547 : FifthStrict.CornerKernel.rawCheck f17547 t17547 c17547.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17547 : StrictCut c17547 := physical c17547 f17547 t17547 check17547
theorem check17554 : FifthStrict.CornerKernel.rawCheck f17554 t17554 c17554.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17554 : StrictCut c17554 := physical c17554 f17554 t17554 check17554
theorem check17660 : FifthStrict.CornerKernel.rawCheck f17660 t17660 c17660.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17660 : StrictCut c17660 := physical c17660 f17660 t17660 check17660
theorem check17840 : FifthStrict.CornerKernel.rawCheck f17840 t17840 c17840.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17840 : StrictCut c17840 := physical c17840 f17840 t17840 check17840
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17292
  · exact area17304
  · exact area17349
  · exact area17501
  · exact area17547
  · exact area17554
  · exact area17660
  · exact area17840
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0239
