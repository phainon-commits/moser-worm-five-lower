import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0144
def c26192 : Cut := ⟨26192,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26192 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 3, 7]⟩,.terminal⟩]
def t26192 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (0,3) .done .done) .done) .done))
def c26193 : Cut := ⟨26193,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26193 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 3, 7]⟩,.terminal⟩]
def t26193 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (0,3) .done .done) .done) .done))
def c29341 : Cut := ⟨29341,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,10878787173485113),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29341 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t29341 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done)) .done)
def c31665 : Cut := ⟨31665,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(-8159090380113836,0),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]⟩
def f31665 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31665 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,0) .done .done))) .done)
def c31733 : Cut := ⟨31733,[(14148475504056880,16506554754733027),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f31733 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t31733 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,1) (.branch (2,3) .done .done) .done) .done) .done)
def c35279 : Cut := ⟨35279,[(0,4716158501352293),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f35279 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩]
def t35279 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c599 : Cut := ⟨599,[(11790396253380733,12969435878718806),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(0,2029750734777672),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-4079545190056918,-3739583090885509),(0,2152720621883097)]⟩
def f599 : AnnotatedLeaf := [⟨⟨58562960965238528,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13494633072689408,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩]
def t599 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done))
def c815 : Cut := ⟨815,[(14148475504056880,15327515129394953),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,679924198342819),(0,4305441243766194)]⟩
def f815 : AnnotatedLeaf := [⟨⟨53685047626798080,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18372546411129856,[0, 2, 1, 11, 4]⟩,.terminal⟩]
def t815 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (0,0) .done (.branch (2,3) .done .done)) .done) .done)
def cuts : List Cut := [c26192,c26193,c29341,c31665,c31733,c35279,c599,c815]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26192,t26192,c26192.box),(f26193,t26193,c26193.box),(f29341,t29341,c29341.box),(f31665,t31665,c31665.box),(f31733,t31733,c31733.box),(f35279,t35279,c35279.box),(f599,t599,c599.box),(f815,t815,c815.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26192 : FifthStrict.CornerKernel.rawCheck f26192 t26192 c26192.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26192 : StrictCut c26192 := physical c26192 f26192 t26192 check26192
theorem check26193 : FifthStrict.CornerKernel.rawCheck f26193 t26193 c26193.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26193 : StrictCut c26193 := physical c26193 f26193 t26193 check26193
theorem check29341 : FifthStrict.CornerKernel.rawCheck f29341 t29341 c29341.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29341 : StrictCut c29341 := physical c29341 f29341 t29341 check29341
theorem check31665 : FifthStrict.CornerKernel.rawCheck f31665 t31665 c31665.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31665 : StrictCut c31665 := physical c31665 f31665 t31665 check31665
theorem check31733 : FifthStrict.CornerKernel.rawCheck f31733 t31733 c31733.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31733 : StrictCut c31733 := physical c31733 f31733 t31733 check31733
theorem check35279 : FifthStrict.CornerKernel.rawCheck f35279 t35279 c35279.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35279 : StrictCut c35279 := physical c35279 f35279 t35279 check35279
theorem check599 : FifthStrict.CornerKernel.rawCheck f599 t599 c599.box = true := check_of_batch batchCheckOK 6 rfl
theorem area599 : StrictCut c599 := physical c599 f599 t599 check599
theorem check815 : FifthStrict.CornerKernel.rawCheck f815 t815 c815.box = true := check_of_batch batchCheckOK 7 rfl
theorem area815 : StrictCut c815 := physical c815 f815 t815 check815
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26192
  · exact area26193
  · exact area29341
  · exact area31665
  · exact area31733
  · exact area35279
  · exact area599
  · exact area815
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0144
