import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0287
def c26991 : Cut := ⟨26991,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26991 : AnnotatedLeaf := [⟨⟨38693106886793181,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6185474096358778,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27179013054775976,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t26991 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c26993 : Cut := ⟨26993,[(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-12807080095281442,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26993 : AnnotatedLeaf := [⟨⟨20403757206934358,[6, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40885558336646534,[6, 7, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10768278494347042,[2, 10, 1, 8, 4, 0, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t26993 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c27035 : Cut := ⟨27035,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8026992597283655,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27035 : AnnotatedLeaf := [⟨⟨6563877568426212,[6, 2, 1, 11, 5, 4, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨23913031596072727,[6, 2, 1, 5, 4, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨41580684873428995,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27035 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done .done))
def c27234 : Cut := ⟨27234,[(9432317002704587,14148475504056880),(367860363105478894,396157314113592655),(0,7074237752028440),(-10878787173485114,0),(642664387401710,8610882487532388),(-16318180760227671,-5439393586742557),(8610882487532388,14743132899379715),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f27234 : AnnotatedLeaf := [⟨⟨35888292961044021,[9, 2, 10, 1, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3881722995039322,[9, 6, 10, 1, 4, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32287578081844591,[9, 0, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t27234 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c27237 : Cut := ⟨27237,[(56593902016227524,58951981266903670),(339563412097365133,360786125353450453),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]⟩
def f27237 : AnnotatedLeaf := [⟨⟨23855399980505755,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30940639383332818,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17261554674089362,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27237 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done .done) .done)
def c27366 : Cut := ⟨27366,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
def f27366 : AnnotatedLeaf := [⟨⟨13821160090947286,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨42876241389491880,[0, 6, 2, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15360192557488769,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t27366 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c27459 : Cut := ⟨27459,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1130615355796466),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]⟩
def f27459 : AnnotatedLeaf := [⟨⟨8945768138211025,[10, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32810788600154378,[2, 1, 9, 10, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30301037299562532,[0, 2, 7, 1, 9, 8, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27459 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c27596 : Cut := ⟨27596,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27596 : AnnotatedLeaf := [⟨⟨8708560087072907,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20046050123590375,[0, 2, 3, 7, 12]⟩,.terminal⟩,⟨⟨43302983827264652,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27596 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c26991,c26993,c27035,c27234,c27237,c27366,c27459,c27596]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26991,t26991,c26991.box),(f26993,t26993,c26993.box),(f27035,t27035,c27035.box),(f27234,t27234,c27234.box),(f27237,t27237,c27237.box),(f27366,t27366,c27366.box),(f27459,t27459,c27459.box),(f27596,t27596,c27596.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26991 : FifthStrict.CornerKernel.rawCheck f26991 t26991 c26991.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26991 : StrictCut c26991 := physical c26991 f26991 t26991 check26991
theorem check26993 : FifthStrict.CornerKernel.rawCheck f26993 t26993 c26993.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26993 : StrictCut c26993 := physical c26993 f26993 t26993 check26993
theorem check27035 : FifthStrict.CornerKernel.rawCheck f27035 t27035 c27035.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27035 : StrictCut c27035 := physical c27035 f27035 t27035 check27035
theorem check27234 : FifthStrict.CornerKernel.rawCheck f27234 t27234 c27234.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27234 : StrictCut c27234 := physical c27234 f27234 t27234 check27234
theorem check27237 : FifthStrict.CornerKernel.rawCheck f27237 t27237 c27237.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27237 : StrictCut c27237 := physical c27237 f27237 t27237 check27237
theorem check27366 : FifthStrict.CornerKernel.rawCheck f27366 t27366 c27366.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27366 : StrictCut c27366 := physical c27366 f27366 t27366 check27366
theorem check27459 : FifthStrict.CornerKernel.rawCheck f27459 t27459 c27459.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27459 : StrictCut c27459 := physical c27459 f27459 t27459 check27459
theorem check27596 : FifthStrict.CornerKernel.rawCheck f27596 t27596 c27596.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27596 : StrictCut c27596 := physical c27596 f27596 t27596 check27596
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26991
  · exact area26993
  · exact area27035
  · exact area27234
  · exact area27237
  · exact area27366
  · exact area27459
  · exact area27596
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0287
