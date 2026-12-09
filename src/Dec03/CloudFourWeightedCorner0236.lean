import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0236
def c12769 : Cut := ⟨12769,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12769 : AnnotatedLeaf := [⟨⟨49396638390305413,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨22660955647622522,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t12769 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c13181 : Cut := ⟨13181,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(6458161865649291,7534522176590839),(-11558711371827934,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f13181 : AnnotatedLeaf := [⟨⟨49906297357422441,[7, 0, 9, 2, 3, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨22151296680505494,[0, 9, 2, 8, 5, 10, 1, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t13181 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done .done) .done)
def c13209 : Cut := ⟨13209,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13209 : AnnotatedLeaf := [⟨⟨35101634334378552,[0, 5, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨36955959703549383,[0, 9, 2, 1, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t13209 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
def c13471 : Cut := ⟨13471,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f13471 : AnnotatedLeaf := [⟨⟨1946207880826037,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨70111386157101898,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13471 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done .done))
def c15242 : Cut := ⟨15242,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(0,5439393586742556),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15242 : AnnotatedLeaf := [⟨⟨49704168888617025,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22353425149310910,[0, 6, 7, 1, 4]⟩,.terminal⟩]
def t15242 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c15244 : Cut := ⟨15244,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15244 : AnnotatedLeaf := [⟨⟨49704168888617025,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22353425149310910,[0, 6, 7, 1, 4]⟩,.terminal⟩]
def t15244 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c15382 : Cut := ⟨15382,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f15382 : AnnotatedLeaf := [⟨⟨22663130706098557,[0, 9, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨49394463331829378,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t15382 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c15656 : Cut := ⟨15656,[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9625601850230132),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f15656 : AnnotatedLeaf := [⟨⟨58420122445126195,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13637471592801740,[7, 0, 8, 10, 1, 4]⟩,.terminal⟩]
def t15656 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c12769,c13181,c13209,c13471,c15242,c15244,c15382,c15656]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12769,t12769,c12769.box),(f13181,t13181,c13181.box),(f13209,t13209,c13209.box),(f13471,t13471,c13471.box),(f15242,t15242,c15242.box),(f15244,t15244,c15244.box),(f15382,t15382,c15382.box),(f15656,t15656,c15656.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12769 : FifthStrict.CornerKernel.rawCheck f12769 t12769 c12769.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12769 : StrictCut c12769 := physical c12769 f12769 t12769 check12769
theorem check13181 : FifthStrict.CornerKernel.rawCheck f13181 t13181 c13181.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13181 : StrictCut c13181 := physical c13181 f13181 t13181 check13181
theorem check13209 : FifthStrict.CornerKernel.rawCheck f13209 t13209 c13209.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13209 : StrictCut c13209 := physical c13209 f13209 t13209 check13209
theorem check13471 : FifthStrict.CornerKernel.rawCheck f13471 t13471 c13471.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13471 : StrictCut c13471 := physical c13471 f13471 t13471 check13471
theorem check15242 : FifthStrict.CornerKernel.rawCheck f15242 t15242 c15242.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15242 : StrictCut c15242 := physical c15242 f15242 t15242 check15242
theorem check15244 : FifthStrict.CornerKernel.rawCheck f15244 t15244 c15244.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15244 : StrictCut c15244 := physical c15244 f15244 t15244 check15244
theorem check15382 : FifthStrict.CornerKernel.rawCheck f15382 t15382 c15382.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15382 : StrictCut c15382 := physical c15382 f15382 t15382 check15382
theorem check15656 : FifthStrict.CornerKernel.rawCheck f15656 t15656 c15656.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15656 : StrictCut c15656 := physical c15656 f15656 t15656 check15656
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12769
  · exact area13181
  · exact area13209
  · exact area13471
  · exact area15242
  · exact area15244
  · exact area15382
  · exact area15656
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0236
