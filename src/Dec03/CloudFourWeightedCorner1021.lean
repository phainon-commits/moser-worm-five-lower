import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1021
def c29690 : Cut := ⟨29690,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,14148475504056880),(0,5439393586742556),(-4843621399236970,-4305441243766195),(-5439393586742557,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29690 : AnnotatedLeaf := [⟨⟨22014473410701427,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22107676737962146,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21908824151695735,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6026619737568626,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29690 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,3) .done (.branch (1,1) (.branch (2,2) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done) .done)) .done) .done)
def c29755 : Cut := ⟨29755,[(56593902016227524,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29755 : AnnotatedLeaf := [⟨⟨4815828496986163,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28085701294591455,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11867606370754646,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27288457875595671,[0, 9, 2, 1, 5]⟩,.terminal⟩]
def t29755 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) .done .done)))))) .done))
def c30308 : Cut := ⟨30308,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4419507289228328,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30308 : AnnotatedLeaf := [⟨⟨6403851919311568,[0, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨36031722665371224,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17898484519883236,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11723534933361906,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30308 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) .done .done)))) .done)) .done))
def c31641 : Cut := ⟨31641,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-16131942864405063,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f31641 : AnnotatedLeaf := [⟨⟨9894788639151506,[6, 2, 10, 1, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21943359670988041,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11821681627937758,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28397764099850629,[6, 2, 7, 10, 1, 4, 0, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t31641 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (0,0) (.branch (2,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)) .done)))
def c31791 : Cut := ⟨31791,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(0,5439393586742556),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31791 : AnnotatedLeaf := [⟨⟨10051455015183427,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19668208903824887,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 3 6 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19963681067881939,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22374249051037681,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t31791 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) (.branch (0,0) (.branch (2,0) .done (.branch (1,2) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)) .done) .done)) .done)
def c31927 : Cut := ⟨31927,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31927 : AnnotatedLeaf := [⟨⟨21152278379318239,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨344526236184971,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15855258853006800,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34705530569417924,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t31927 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,2) (.branch (0,1) (.branch (1,1) .done .done) .done) .done))) .done)) .done)
def c33663 : Cut := ⟨33663,[(63668139768255964,66026219018932111),(343100530973379353,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33663 : AnnotatedLeaf := [⟨⟨10721301554720331,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12876944400272042,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24848505667871822,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23610842415063738,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33663 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (1,0) .done (.branch (1,2) (.branch (1,3) .done .done) .done))))) .done) .done)
def c2457 : Cut := ⟨2457,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f2457 : AnnotatedLeaf := [⟨⟨11475535020813974,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12051748831742630,[4, 9, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2896204968443726,[8, 10, 1, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16394875260441938,[8, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29239229956485665,[8, 5, 10, 1, 6, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t2457 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,3) (.branch (2,3) .done (.branch (2,0) (.branch (0,1) (.branch (2,1) (.branch (0,3) .done .done) .done) .done) .done)) .done) .done))
def cuts : List Cut := [c29690,c29755,c30308,c31641,c31791,c31927,c33663,c2457]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29690,t29690,c29690.box),(f29755,t29755,c29755.box),(f30308,t30308,c30308.box),(f31641,t31641,c31641.box),(f31791,t31791,c31791.box),(f31927,t31927,c31927.box),(f33663,t33663,c33663.box),(f2457,t2457,c2457.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29690 : FifthStrict.CornerKernel.rawCheck f29690 t29690 c29690.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29690 : StrictCut c29690 := physical c29690 f29690 t29690 check29690
theorem check29755 : FifthStrict.CornerKernel.rawCheck f29755 t29755 c29755.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29755 : StrictCut c29755 := physical c29755 f29755 t29755 check29755
theorem check30308 : FifthStrict.CornerKernel.rawCheck f30308 t30308 c30308.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30308 : StrictCut c30308 := physical c30308 f30308 t30308 check30308
theorem check31641 : FifthStrict.CornerKernel.rawCheck f31641 t31641 c31641.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31641 : StrictCut c31641 := physical c31641 f31641 t31641 check31641
theorem check31791 : FifthStrict.CornerKernel.rawCheck f31791 t31791 c31791.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31791 : StrictCut c31791 := physical c31791 f31791 t31791 check31791
theorem check31927 : FifthStrict.CornerKernel.rawCheck f31927 t31927 c31927.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31927 : StrictCut c31927 := physical c31927 f31927 t31927 check31927
theorem check33663 : FifthStrict.CornerKernel.rawCheck f33663 t33663 c33663.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33663 : StrictCut c33663 := physical c33663 f33663 t33663 check33663
theorem check2457 : FifthStrict.CornerKernel.rawCheck f2457 t2457 c2457.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2457 : StrictCut c2457 := physical c2457 f2457 t2457 check2457
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29690
  · exact area29755
  · exact area30308
  · exact area31641
  · exact area31791
  · exact area31927
  · exact area33663
  · exact area2457
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1021
