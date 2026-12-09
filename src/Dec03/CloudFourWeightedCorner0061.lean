import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0061
def c25859 : Cut := ⟨25859,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f25859 : AnnotatedLeaf := [⟨⟨35927457524552035,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨8210222737073524,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27919913776302375,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t25859 : CornerProof.Search := (.branch (1,0) .done .done)
def c25912 : Cut := ⟨25912,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f25912 : AnnotatedLeaf := [⟨⟨2019695457817648,[4, 0, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨38957976407130578,[2, 10, 1, 8, 4, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31079922172979708,[4, 9, 6, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩]
def t25912 : CornerProof.Search := (.branch (0,0) .done .done)
def c25915 : Cut := ⟨25915,[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,538180155470774),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4043570256089497)]⟩
def f25915 : AnnotatedLeaf := [⟨⟨29913144857730496,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41823553439343671,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨320895740853767,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t25915 : CornerProof.Search := (.branch (1,0) .done .done)
def c25963 : Cut := ⟨25963,[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f25963 : AnnotatedLeaf := [⟨⟨44182052247170205,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6822811265833264,[0, 2, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21052730524924465,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t25963 : CornerProof.Search := (.branch (0,3) .done .done)
def c26013 : Cut := ⟨26013,[(68384298269608258,70742377520284405),(346637649849393573,348406209287400683),(0,7074237752028440),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26013 : AnnotatedLeaf := [⟨⟨6661887137400474,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨45682644194702919,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19713062705824542,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26013 : CornerProof.Search := (.branch (2,1) .done .done)
def c26083 : Cut := ⟨26083,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26083 : AnnotatedLeaf := [⟨⟨35832351732600323,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4682308369307268,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31542933936020343,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26083 : CornerProof.Search := (.branch (2,3) .done .done)
def c26239 : Cut := ⟨26239,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26239 : AnnotatedLeaf := [⟨⟨17045571979908650,[0, 8, 2, 5, 1, 3, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27167126434063479,[0, 2, 5, 1, 3, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27844895623955805,[0, 8, 2, 5, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t26239 : CornerProof.Search := (.branch (1,0) .done .done)
def c26270 : Cut := ⟨26270,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f26270 : AnnotatedLeaf := [⟨⟨21864031011422762,[11, 5, 1, 7]⟩,.terminal⟩,⟨⟨23128379929491664,[0, 8, 5, 1, 7, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨27065183097013509,[0, 8, 5, 12, 1, 7]⟩,.terminal⟩]
def t26270 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c25859,c25912,c25915,c25963,c26013,c26083,c26239,c26270]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25859,t25859,c25859.box),(f25912,t25912,c25912.box),(f25915,t25915,c25915.box),(f25963,t25963,c25963.box),(f26013,t26013,c26013.box),(f26083,t26083,c26083.box),(f26239,t26239,c26239.box),(f26270,t26270,c26270.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25859 : FifthStrict.CornerKernel.rawCheck f25859 t25859 c25859.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25859 : StrictCut c25859 := physical c25859 f25859 t25859 check25859
theorem check25912 : FifthStrict.CornerKernel.rawCheck f25912 t25912 c25912.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25912 : StrictCut c25912 := physical c25912 f25912 t25912 check25912
theorem check25915 : FifthStrict.CornerKernel.rawCheck f25915 t25915 c25915.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25915 : StrictCut c25915 := physical c25915 f25915 t25915 check25915
theorem check25963 : FifthStrict.CornerKernel.rawCheck f25963 t25963 c25963.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25963 : StrictCut c25963 := physical c25963 f25963 t25963 check25963
theorem check26013 : FifthStrict.CornerKernel.rawCheck f26013 t26013 c26013.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26013 : StrictCut c26013 := physical c26013 f26013 t26013 check26013
theorem check26083 : FifthStrict.CornerKernel.rawCheck f26083 t26083 c26083.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26083 : StrictCut c26083 := physical c26083 f26083 t26083 check26083
theorem check26239 : FifthStrict.CornerKernel.rawCheck f26239 t26239 c26239.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26239 : StrictCut c26239 := physical c26239 f26239 t26239 check26239
theorem check26270 : FifthStrict.CornerKernel.rawCheck f26270 t26270 c26270.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26270 : StrictCut c26270 := physical c26270 f26270 t26270 check26270
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25859
  · exact area25912
  · exact area25915
  · exact area25963
  · exact area26013
  · exact area26083
  · exact area26239
  · exact area26270
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0061
